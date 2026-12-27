import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s38493 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7986798647) (lf 846770197963816974) (lf 57349)) (node (lf 15100813471) (lf 954875284275494988) (lf 16376119412) (lf 15100813471)) (node (lf 117111747322053) (lf 8855211861385427648542) (lf 117111747322053) (lf 117111747322053)) (node (lf 778271) (lf 9298113888429124780108) (lf 778271) (lf 778271))) (node (node (lf 13490004103) (lf 9408965512754617893054) (lf 936838893184614436) (lf 13490004103)) (node (lf 97318121808009) (lf 1080943082922541072) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928820162629) (lf 9297933724652820332584) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577798375) (lf 950340894765252622) (lf 16577798375) (lf 16577798375))) (node (node (lf 7600770206283894702214) (lf 3187075) (lf 6567833613938326896676) (lf 7600770206283894702214)) (node (lf 7449436199) (lf 9298077826646756917264) (lf 7449436199) (lf 7449436199)) (node (lf 114912858317001) (lf 9371864818334892130348) (lf 114912858317001) (lf 114912858317001)) (node (lf 110016824881924623630630988) (lf 14966734898) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14295408773) (lf 1008893184392323102) (lf 96768432144426) (lf 14295408773)) (node (lf 12685058197) (lf 1080962874132037660) (lf 12685058197) (lf 12685058197)) (node (lf 2023623) (lf 9298059833138968330294) (lf 2023623) (lf 2023623)) (node (lf 132507192107241) (lf 8560081958509419560968) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1335443) (lf 66528238960728) (lf 134149948997646) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 1144027568137027662) (lf 134156391448686) (lf 88255274414891845003001860)) (node (lf 15503794375) (lf 7822239229252087496734) (lf 15503794375) (lf 15503794375)) (node (lf 1013431976446263456) (lf 9371900865823608832078) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 13624254603) (lf 3195149) (lf 104465014456362) (lf 13624254603)) (node (lf 1053936882281627786) (lf 9371657637358869921808) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 121509793800333) (lf 9371846801737359360040) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129453998121) (lf 14966489108) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 360314359609671692) (lf 1008895936393117712) (lf 882809991575666724) (lf 360314359609671692)) (node (lf 26941055115281) (lf 9371954874934276915216) (lf 26941055115281) (lf 26941055115281)) (node (lf 132506252353737) (lf 9298239971626505338924) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104396091565) (lf 1098994320709419076) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671546503) (lf 1144006675268616232) (lf 97868346441776) (lf 10671546503)) (node (lf 12282388631) (lf 1008916274136809500) (lf 12282388631) (lf 12282388631)) (node (lf 16711950553) (lf 9150539923744552026166) (lf 16711950553) (lf 16711950553)) (node (lf 7852679219) (lf 855765302456254476) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 11074084997) (lf 16980599027) (lf 6494001592850987663380) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 1080987063388209187) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455614661) (lf 8265060166213724373022) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925283) (lf 9372026969911710318676) (lf 1925283) (lf 1925283))) (node (node (lf 81000833945388945089052676) (lf 3162419) (lf 1062947379332612146) (lf 81000833945388945089052676)) (node (lf 103915728511147) (lf 9371720687753653223440) (lf 103915728511147) (lf 103915728511147)) (node (lf 131405666967751) (lf 9298239969427482083368) (lf 131405666967751) (lf 131405666967751)) (node (lf 132506789159081) (lf 116011094540324) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114909770817677) (lf 100066497314844) (lf 7674611237864660615206) (lf 114909770817677)) (node (lf 131953274978448) (lf 1080950779503951900) (lf 131953274978448) (lf 131953274978448)) (node (lf 51133264076821) (lf 9150485879449511854132) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523735147) (lf 16376389748) (lf 8523735147) (lf 8523735147))) (node (node (lf 1777801) (lf 1008905279020367907) (lf 104466222563378) (lf 1777801)) (node (lf 16711590057) (lf 1135020364117164060) (lf 16711590057) (lf 16711590057)) (node (lf 1810587) (lf 8855355999663247949896) (lf 1810587) (lf 1810587)) (node (lf 68727329169461) (lf 8707601870102859120652) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 11208351879) (lf 1139548161054572732) (lf 12617678868) (lf 11208351879)) (node (lf 57727649128485) (lf 1135039060579942512) (lf 57727649128485) (lf 57727649128485)) (node (lf 7969930299079227113608) (lf 8855446048566051340318) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906709733) (lf 950349690455752712) (lf 15906709733) (lf 15906709733))) (node (node (lf 918828891447050372) (lf 3309923) (lf 1062977066146562152) (lf 918828891447050372)) (node (lf 130304812884133) (lf 9150404794865009737744) (lf 130304812884133) (lf 130304812884133)) (node (lf 62127843434569) (lf 8855256905078282829868) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846266603) (lf 1098994318696153126) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403111059) (lf 136352529055772) (lf 1062953976805031974) (lf 10403111059)) (node (lf 29140480991253) (lf 819749693805658140) (lf 29140480991253) (lf 29140480991253)) (node (lf 729111) (lf 9371900851529957670964) (lf 729111) (lf 729111)) (node (lf 1144045712696983758) (lf 10738532360) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1302559) (lf 1008913531129298998) (lf 130854635929710) (lf 1302559)) (node (lf 140200551833759) (lf 1144052852273938460) (lf 140200551833759) (lf 140200551833759)) (node (lf 6241820749) (lf 9298167929425630068808) (lf 6241820749) (lf 6241820749)) (node (lf 139104664461525) (lf 107761535320076) (lf 139104664461525) (lf 139104664461525))))) (node (node (node (node (lf 1106053) (lf 16712130743) (lf 96766553096206) (lf 1106053)) (node (lf 303139) (lf 1080976073842098252) (lf 130855037943876) (lf 303139)) (node (lf 125908377247941) (lf 6715425577628246376478) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826975) (lf 9298167931624653324364) (lf 1826975) (lf 1826975))) (node (node (lf 11342585993) (lf 3252619) (lf 11007164452) (lf 11342585993)) (node (lf 128104447385737) (lf 6198817656675055681552) (lf 128104447385737) (lf 128104447385737)) (node (lf 3984911095072614334532) (lf 8855247895680004816936) (lf 3984911095072614334532) (lf 3984911095072614334532)) (node (lf 16040911047) (lf 116011228577806) (lf 16040911047) (lf 16040911047))) (node (node (lf 927828394254614662) (lf 107212047613968) (lf 8707655926492527198244) (lf 927828394254614662)) (node (lf 60476361097254) (lf 8855364976076177129488) (lf 60476361097254) (lf 60476361097254)) (node (lf 123709085573321) (lf 9298086849239174463532) (lf 123709085573321) (lf 123709085573321)) (node (lf 110016824868412175078228012) (lf 116012436914256) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1237015) (lf 1080953531370700830) (lf 1071960076816597034) (lf 1237015)) (node (lf 103915996881045) (lf 900819985864507420) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 8855355989767643299894) (lf 1777753) (lf 1777753)) (node (lf 132507192074417) (lf 97865662087176) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 872488965) (lf 16712114393) (lf 103364831641620) (lf 872488965)) (node (lf 125905692598437) (lf 1080980466318344227) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503777927) (lf 9297978755151535980574) (lf 15503777927) (lf 15503777927)) (node (lf 106994141370981130044981282) (lf 9371954909019137376334) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624500363) (lf 3178773) (lf 1062942981286101034) (lf 13624500363)) (node (lf 26941055131685) (lf 8264898028930557345808) (lf 26941055131685) (lf 26941055131685)) (node (lf 8117504253868195217548) (lf 8265069178910537269288) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 108807456308923179341512744) (lf 12617777235) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 97316511015053) (lf 1116999919636250640) (lf 1098982773689843748) (lf 97316511015053)) (node (lf 3288670225) (lf 9298275985030361579536) (lf 3288670225) (lf 3288670225)) (node (lf 8855446076609906966728) (lf 9372080991117006307372) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 130307497500845) (lf 14161674320) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10134659209) (lf 1008900880973791267) (lf 1071960077219250224) (lf 10134659209)) (node (lf 12282290327) (lf 1144024264971190300) (lf 12282290327) (lf 12282290327)) (node (lf 2040025) (lf 9150593966940080570422) (lf 2040025) (lf 2040025)) (node (lf 16846315699) (lf 765699906978791436) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 13221601413) (lf 2072701) (lf 93468420816916) (lf 13221601413)) (node (lf 1035927981128999074) (lf 1117015863829921888) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 114912455614601) (lf 9371864810638310735902) (lf 114912455614601) (lf 114912455614601)) (node (lf 8929278100447367282850) (lf 9150666047623862812768) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81000834017453136398098436) (lf 3178821) (lf 127555966599272) (lf 81000834017453136398098436)) (node (lf 95119232770189) (lf 7600869285471334072336) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532684431) (lf 9372080988917983051816) (lf 131405532684431) (lf 131405532684431)) (node (lf 8855486620552901755048) (lf 1044951123033391140) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 114910844559497) (lf 112163272884252) (lf 846773498109362214) (lf 114910844559497)) (node (lf 63225610018867) (lf 774711497837576220) (lf 63225610018867) (lf 63225610018867)) (node (lf 3394597273064513765396) (lf 8265060178308352278580) (lf 3394597273064513765396) (lf 3394597273064513765396)) (node (lf 140203907735787) (lf 855762003652886536) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 237595) (lf 1116991674574110772) (lf 1044939579100823602) (lf 237595)) (node (lf 8254808107) (lf 1117009263874179100) (lf 8254808107) (lf 8254808107)) (node (lf 1728715) (lf 7822347338732888768584) (lf 1728715) (lf 1728715)) (node (lf 139104933028083) (lf 846770197829599244) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 7305658333200028598407) (lf 2089087) (lf 12751896596) (lf 7305658333200028598407)) (node (lf 468400752277372936) (lf 1144050657881211000) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 8560262142083443753096) (lf 9150666011339979096094) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443613413) (lf 950367282642059272) (lf 16443613413) (lf 16443613413))) (node (node (lf 43432789811215) (lf 3342697) (lf 15973220462) (lf 43432789811215)) (node (lf 8707709976289488486564) (lf 7600959357463881646096) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843434513) (lf 7527172396562072010796) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943819) (lf 14161362986) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 139651063988252) (lf 8560226090190170095654) (lf 1220629)) (node (lf 29140413874196) (lf 954857684640038940) (lf 29140413874196) (lf 29140413874196)) (node (lf 581655) (lf 9371954894725486215220) (lf 581655) (lf 581655)) (node (lf 62129856946225) (lf 8560027915313891016712) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 51679127060494) (lf 1144021519950659638) (lf 15570796648) (lf 51679127060494)) (node (lf 17047216286) (lf 8264898036627138740254) (lf 17047216286) (lf 17047216286)) (node (lf 6241755165) (lf 9298276015816687157320) (lf 6241755165) (lf 6241755165)) (node (lf 9298276040563618513108) (lf 130851279847436) (lf 9298276040563618513108) (lf 9298276040563618513108))))) (node (node (node (node (lf 1597573) (lf 17114783927) (lf 104466222268430) (lf 1597573)) (node (lf 1351843) (lf 1144026466477916236) (lf 129756331606096) (lf 1351843)) (node (lf 7822338331541218279556) (lf 7822230222052832739358) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332622934104) (lf 9372026965513663807564) (lf 53332622934104) (lf 53332622934104))) (node (node (lf 7379454313395251101828) (lf 3326211) (lf 104464746020902) (lf 7379454313395251101828)) (node (lf 15637749897) (lf 7379409277394614468624) (lf 15637749897) (lf 15637749897)) (node (lf 112713566560397) (lf 9297978760649094119464) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870068535266164902) (lf 116009215361044) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44531361898509) (lf 810737552788455440) (lf 855781796741529636) (lf 44531361898509)) (node (lf 401453) (lf 8265096187314162008080) (lf 401453) (lf 401453)) (node (lf 123709085573265) (lf 9150539918246993887276) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507057873069) (lf 134154580099188) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3691241495) (lf 1134996726899245086) (lf 114360618450986) (lf 3691241495)) (node (lf 9002857884217955877012) (lf 1008906378532012060) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288969) (lf 7822347328837284118582) (lf 6510288969) (lf 6510288969)) (node (lf 132507057660081) (lf 1098982771810795528) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1409392645) (lf 8523849851) (lf 10738630676) (lf 1409392645)) (node (lf 8412526040113757855906) (lf 1117009266760155220) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120437257) (lf 7822320294045380313118) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876163) (lf 9298276019115222040654) (lf 1876163) (lf 1876163))) (node (node (lf 42333143932939) (lf 3326229) (lf 104465417109552) (lf 42333143932939)) (node (lf 59926403964965) (lf 6715389541134645952528) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898083468) (lf 8855392010868080934952) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789404841) (lf 130856044986478) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 114908697059465) (lf 1144021517400522768) (lf 8781695104366632828964) (lf 114908697059465)) (node (lf 97318390276241) (lf 774706000279355420) (lf 97318390276241) (lf 97318390276241)) (node (lf 8855446076609906933904) (lf 8855256909476329340980) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8855504637150434525356) (lf 15570985064) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1237129) (lf 1116987276527599660) (lf 1098982774495150128) (lf 1237129)) (node (lf 9076653868811560468630) (lf 1080976068271767580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007691) (lf 9298239977124063477814) (lf 1007691) (lf 1007691)) (node (lf 66528306159701) (lf 882793497290637324) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 7231862348606289805445) (lf 68727262249052) (lf 9002803822876323872788) (lf 7231862348606289805445)) (node (lf 1384489) (lf 1135030259721961539) (lf 1384489) (lf 1384489)) (node (lf 128107668906181) (lf 9150512888952648220702) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258181) (lf 9372063005305799114848) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743109) (lf 3293509) (lf 1540256) (lf 95117487743109)) (node (lf 130303739125901) (lf 9150395787665754980368) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125265038) (lf 9150395803058917769260) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1925227) (lf 14161313828) (lf 1925227) (lf 1925227))) (node (node (lf 7674638247921714299016) (lf 116561319460892) (lf 8781442903887011250214) (lf 7674638247921714299016)) (node (lf 100617462112403) (lf 918826688060915740) (lf 100617462112403) (lf 100617462112403)) (node (lf 9003002018649834406084) (lf 7822347327737772490804) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203907735759) (lf 81372987424776) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 86871821664394) (lf 1144021519816441908) (lf 9002947954557074407474) (lf 86871821664394)) (node (lf 8187625498) (lf 1117015860944044060) (lf 8187625498) (lf 8187625498)) (node (lf 1663131) (lf 9371873840927309676616) (lf 1663131) (lf 1663131)) (node (lf 139104664576181) (lf 8707655913298387664908) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 9740061023700435124228) (lf 572024230805094494) (lf 129752305074196) (lf 9740061023700435124228)) (node (lf 128104447402149) (lf 774698303697944592) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893214411) (lf 9372062969021915398174) (lf 13893214411) (lf 13893214411)) (node (lf 16443547813) (lf 1098994316682887176) (lf 16443547813) (lf 16443547813))) (node (node (lf 5301854223) (lf 3309933) (lf 8560036937906308562980) (lf 5301854223)) (node (lf 8707709976289488437388) (lf 9150485859658302554128) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192781) (lf 9150485875051465343020) (lf 62128917192781) (lf 62128917192781)) (node (lf 9224444023324234301610) (lf 950373882396278832) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 29139004465157) (lf 878300893987373086) (lf 9003056034351061729318) (lf 29139004465157)) (node (lf 12685058227) (lf 1135001672419213340) (lf 12685058227) (lf 12685058227)) (node (lf 1827033) (lf 9298276004821570879540) (lf 1827033) (lf 1827033)) (node (lf 62129722695761) (lf 6567788562548890320904) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 105014032031887) (lf 954873085252239432) (lf 1098986073969557572) (lf 105014032031887)) (node (lf 1614019) (lf 9371702681051725103134) (lf 1614019) (lf 1614019)) (node (lf 16980386013) (lf 8265069198701746569292) (lf 16980386013) (lf 16980386013)) (node (lf 9298262528114529304756) (lf 792721504877281294) (lf 9298262528114529304756) (lf 9298262528114529304756))))) (node (node (node (node (lf 1597575) (lf 545000433883349080) (lf 8781587005880947834894) (lf 1597575)) (node (lf 29140078370853) (lf 1008919579315667022) (lf 130857453863016) (lf 29140078370853)) (node (lf 1630279) (lf 9297969747952281223198) (lf 1630279) (lf 1630279)) (node (lf 1013431976714764496) (lf 8265096221399022469198) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 2885804043) (lf 3227913) (lf 11141382182) (lf 2885804043)) (node (lf 352267) (lf 8264852992934283558928) (lf 352267) (lf 352267)) (node (lf 114912724033677) (lf 8265042157312772997160) (lf 114912724033677) (lf 114912724033677)) (node (lf 66527500754985) (lf 1044951121959649300) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 26939175837705) (lf 900827137522073616) (lf 104466222448676) (lf 26939175837705)) (node (lf 401425) (lf 9371900831738748370960) (lf 401425) (lf 401425)) (node (lf 114912724066449) (lf 9150593961442522431532) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104396091621) (lf 134154580115572) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1237127) (lf 810740302842593320) (lf 134151828045866) (lf 1237127)) (node (lf 64874877435926) (lf 1144014369366392860) (lf 64874877435926) (lf 64874877435926)) (node (lf 14564368585) (lf 9298086854736732602422) (lf 14564368585) (lf 14564368585)) (node (lf 8892402629997261095088) (lf 129751499767816) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 4630683653) (lf 1040507) (lf 855774099086278676) (lf 4630683653)) (node (lf 1368103) (lf 1135023662652096579) (lf 1368103) (lf 1368103)) (node (lf 3246987285079943315464) (lf 9298059819944828796958) (lf 3246987285079943315464) (lf 3246987285079943315464)) (node (lf 1892547) (lf 9298167936022699835476) (lf 1892547) (lf 1892547))) (node (node (lf 42334217707533) (lf 3260709) (lf 1071953479075741744) (lf 42334217707533)) (node (lf 59926672416781) (lf 8264916043329066860560) (lf 59926672416781) (lf 59926672416781)) (node (lf 3468348217263261270030) (lf 9150593959243499175976) (lf 3468348217263261270030) (lf 3468348217263261270030)) (node (lf 132506789388457) (lf 1826976) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 88520417976457) (lf 94568939094044) (lf 130852890460196) (lf 88520417976457)) (node (lf 97318323159184) (lf 918821190502694940) (lf 97318323159184) (lf 97318323159184)) (node (lf 1728707) (lf 7600959377255090946100) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 15839518828) (lf 1957999) (lf 1957999))) (node (node (lf 1777813) (lf 927840490224205876) (lf 127555160834096) (lf 1777813)) (node (lf 1499305) (lf 954876376337989660) (lf 1499305) (lf 1499305)) (node (lf 1827037) (lf 9372080996614564446262) (lf 1827037) (lf 1827037)) (node (lf 68727597867061) (lf 6272631652368769122316) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 2617368583) (lf 139104664527037) (lf 7674647256766074994708) (lf 2617368583)) (node (lf 26940786663433) (lf 1144037459110920259) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311039013001) (lf 8855392005370522796062) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315693605) (lf 9372081028500401651824) (lf 7315693605) (lf 7315693605))) (node (node (lf 774698310208405636) (lf 3293521) (lf 1062957274937262148) (lf 774698310208405636)) (node (lf 103915728511117) (lf 7600878292670588829712) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750412365) (lf 7527091331768779194412) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315742763) (lf 950367284655325222) (lf 7315742763) (lf 7315742763))) (node (node (lf 1543675923) (lf 123158389325852) (lf 104466222465062) (lf 1543675923)) (node (lf 8929043885775664726162) (lf 1080956277062172700) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002017000365523092) (lf 8265096207105371308084) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144046262788374758) (lf 103364831543304) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 50579481247764) (lf 954870335600754742) (lf 130853829984306) (lf 50579481247764)) (node (lf 138551150149804) (lf 1135039055815114780) (lf 138551150149804) (lf 138551150149804)) (node (lf 6510321749) (lf 9298113886230101524552) (lf 6510321749) (lf 6510321749)) (node (lf 139104933028021) (lf 1062952875548573708) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 9740205152083120300038) (lf 1148555360443678942) (lf 792723705108496420) (lf 9740205152083120300038)) (node (lf 11342766217) (lf 918813493921284112) (lf 11342766217) (lf 11342766217)) (node (lf 13893197963) (lf 7527046293573482151976) (lf 13893197963) (lf 13893197963)) (node (lf 7449944167) (lf 950357387305697292) (lf 7449944167) (lf 7449944167))) (node (node (lf 113809185431687) (lf 3277173) (lf 6494019616045590200356) (lf 113809185431687)) (node (lf 3288653839) (lf 7822338300747308433424) (lf 3288653839) (lf 3288653839)) (node (lf 53331750363153) (lf 8265060173910305767468) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727060930637) (lf 950367285460631602) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12147925139) (lf 918841536971112478) (lf 134151559610406) (lf 12147925139)) (node (lf 134702859460787) (lf 918833285130780700) (lf 134702859460787) (lf 134702859460787)) (node (lf 1728711) (lf 7822320307239519846454) (lf 1728711) (lf 1728711)) (node (lf 508967238281003056) (lf 91268592222216) (lf 508967238281003056) (lf 508967238281003056))) (node (node (lf 8191210140627843104910) (lf 1135017070347386952) (lf 1099005865178857576) (lf 8191210140627843104910)) (node (lf 46734412161093) (lf 7527046288075924013086) (lf 46734412161093) (lf 46734412161093)) (node (lf 1135030266232471756) (lf 9371873843126332932172) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 8121147447) (lf 90169483231246) (lf 8121147447) (lf 8121147447)))))) (node (node (node (node (node (lf 90117) (lf 16712130803) (lf 93468018163726) (lf 90117)) (node (lf 123705863954577) (lf 1008918473160097827) (lf 114362363281476) (lf 123705863954577)) (node (lf 125907840344261) (lf 9150359766565317345310) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843423) (lf 9371900864724097204300) (lf 1843423) (lf 1843423))) (node (node (lf 9731907717) (lf 3162371) (lf 1044925284241702948) (lf 9731907717)) (node (lf 128104984289445) (lf 1116971880478375952) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535388872717) (lf 7527082322370501181480) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257863) (lf 950349690858405902) (lf 15638257863) (lf 15638257863))) (node (node (lf 927820697673220230) (lf 3219847) (lf 846773497975144484) (lf 927820697673220230)) (node (lf 7449436175) (lf 9371864802941729341456) (lf 7449436175) (lf 7449436175)) (node (lf 123709085573325) (lf 8265069181109560524844) (lf 123709085573325) (lf 123709085573325)) (node (lf 110016824881924623630630956) (lf 14161526972) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14295670933) (lf 1008895937332641822) (lf 97867943788586) (lf 14295670933)) (node (lf 16443220149) (lf 1116991671687872540) (lf 16443220149) (lf 16443220149)) (node (lf 1630359) (lf 9371846809433940754486) (lf 1630359) (lf 1630359)) (node (lf 132507192107217) (lf 96766150443016) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1597587) (lf 16712130805) (lf 738678309751390228) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 1008922871206674467) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490512007) (lf 8264961087021922041886) (lf 13490512007) (lf 13490512007)) (node (lf 843877) (lf 8855446074954330406990) (lf 843877) (lf 843877))) (node (node (lf 11476787339) (lf 3244301) (lf 882798996190953514) (lf 11476787339)) (node (lf 1053936882281627786) (lf 6346436645261274316816) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130305886822541) (lf 7822338313941447966760) (lf 130305886822541) (lf 130305886822541)) (node (lf 66527500509225) (lf 116009483894820) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 360314359609655304) (lf 1008885487811190800) (lf 936853187104210980) (lf 360314359609655304)) (node (lf 62125695672361) (lf 9150666003643397701648) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085524113) (lf 9372026947921477763116) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507057627309) (lf 14161576004) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12282224791) (lf 810742501865848876) (lf 104466222546992) (lf 12282224791)) (node (lf 16577388723) (lf 1080973869248479260) (lf 16577388723) (lf 16577388723)) (node (lf 1843417) (lf 9298113876334496874550) (lf 1843417) (lf 1843417)) (node (lf 16577896691) (lf 81373255860236) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221568645) (lf 16980599019) (lf 7674593213570546450452) (lf 13221568645)) (node (lf 127005875314855) (lf 1080987063388209219) (lf 127005875314855) (lf 127005875314855)) (node (lf 128106595147973) (lf 8855355976573503766558) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990851) (lf 9298276022413756923988) (lf 1990851) (lf 1990851))) (node (node (lf 81000834017446539126980612) (lf 3309875) (lf 1098976176351641650) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 6715425569931664982032) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858267791) (lf 9372026945722454507560) (lf 114912858267791) (lf 114912858267791)) (node (lf 136904835670185) (lf 116011228758052) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 114910844559501) (lf 107214597963804) (lf 8560054953404329705510) (lf 114910844559501)) (node (lf 1080961228892078224) (lf 1116979577059786780) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 64327403610133) (lf 9298059832039456702516) (lf 64327403610133) (lf 64327403610133)) (node (lf 7449960527) (lf 720652915320127496) (lf 7449960527) (lf 7449960527))) (node (node (lf 972865490509791368) (lf 1008905283517022260) (lf 1071960077353467954) (lf 972865490509791368)) (node (lf 2039989) (lf 1144027563506122780) (lf 2039989) (lf 2039989)) (node (lf 1827019) (lf 9150503904843137646664) (lf 1827019) (lf 1827019)) (node (lf 112434528969722038816768052) (lf 90169349013516) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 13355835527) (lf 1139548160517701820) (lf 936853186030469140) (lf 13355835527)) (node (lf 57727112224777) (lf 1144046259834699888) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560226109437932765320) (lf 9150593953745941037086) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443580645) (lf 950350789967396872) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828891648401540) (lf 3211625) (lf 15570567272) (lf 918828891648401540)) (node (lf 130303739076749) (lf 9297978747454954586128) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523123217) (lf 9150404810258172526636) (lf 44535523123217) (lf 44535523123217)) (node (lf 15906726091) (lf 14161330214) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013723795) (lf 138549404860444) (lf 12752044070) (lf 12013723795)) (node (lf 64324987412517) (lf 900814488306286620) (lf 64324987412517) (lf 64324987412517)) (node (lf 679959) (lf 8855446060660679245876) (lf 679959) (lf 679959)) (node (lf 1974385) (lf 6125057697579801018376) (lf 1974385) (lf 1974385))) (node (node (lf 423355409148067854) (lf 1116992774085738550) (lf 1556668) (lf 423355409148067854)) (node (lf 12819284126) (lf 6346436652957855711262) (lf 12819284126) (lf 12819284126)) (node (lf 8389369941) (lf 9371954905720602493000) (lf 8389369941) (lf 8389369941)) (node (lf 139104664461493) (lf 114358605185036) (lf 139104664461493) (lf 139104664461493))))) (node (node (node (node (lf 1138821) (lf 17114783987) (lf 846774596010393614) (lf 1138821)) (node (lf 319523) (lf 1117004865827602499) (lf 134153572876356) (lf 319523)) (node (lf 117111747289221) (lf 7379508364282998194206) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843297) (lf 9371954907919625748556) (lf 1843297) (lf 1843297))) (node (node (lf 13490069641) (lf 3260675) (lf 765703206855852070) (lf 13490069641)) (node (lf 11879653513) (lf 6346391609265000529936) (lf 11879653513) (lf 11879653513)) (node (lf 3394561239868911419404) (lf 9297969753449839362088) (lf 3394561239868911419404) (lf 3394561239868911419404)) (node (lf 16040911015) (lf 950367283044712462) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187857) (lf 734173610343907344) (lf 9002803831672416895012) (lf 1187857)) (node (lf 60476361064462) (lf 9150512881256066826256) (lf 60476361064462) (lf 60476361064462)) (node (lf 132505178595529) (lf 9371873825534146887724) (lf 132505178595529) (lf 132505178595529)) (node (lf 110016824881924623227781164) (lf 127557510332520) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 2080563219) (lf 1080971123556745246) (lf 12617859114) (lf 2080563219)) (node (lf 134702859460773) (lf 918834384642424860) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510288981) (lf 9150503894947532996662) (lf 6510288981) (lf 6510288981)) (node (lf 132507191877809) (lf 12617580552) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1409359877) (lf 16712016089) (lf 104464343269396) (lf 1409359877)) (node (lf 99517145063557) (lf 1080980466318344259) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486430125394151096454) (lf 9371765731446508404766) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892581) (lf 9150666037728258162766) (lf 1892581) (lf 1892581))) (node (node (lf 7453250302387237781643) (lf 3227925) (lf 1098971778305130538) (lf 7453250302387237781643)) (node (lf 26941055131661) (lf 8855193839290336739344) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707800064226900869260) (lf 8855364989270316662824) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 108807751456828358694338600) (lf 12617777247) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 114908697059469) (lf 1135014318145765392) (lf 12752027684) (lf 114908697059469)) (node (lf 7583703081) (lf 9372062961325334003728) (lf 7583703081) (lf 7583703081)) (node (lf 8265082710607389065360) (lf 7527091336166825705524) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 139104127393965) (lf 14966980688) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1237141) (lf 1008900885470511148) (lf 12617908272) (lf 1237141)) (node (lf 16577388711) (lf 927853678659469340) (lf 16577388711) (lf 16577388711)) (node (lf 761931) (lf 9298167919530025418806) (lf 761931) (lf 761931)) (node (lf 9224480056519836713138) (lf 792721504743063564) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 11074183301) (lf 68727664967788) (lf 6567833605142233874452) (lf 11074183301)) (node (lf 1035920284480454790) (lf 1117015860944044099) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128106595147913) (lf 7822347315643144585246) (lf 128106595147913) (lf 128106595147913)) (node (lf 1876069) (lf 9298240000213807661152) (lf 1876069) (lf 1876069))) (node (node (lf 95117487743115) (lf 3195205) (lf 129754989854828) (lf 95117487743115)) (node (lf 130303739125925) (lf 7822230214356251344912) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125297862) (lf 6715425585324827770924) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9150634525732254580904) (lf 1062965521542905892) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 114910844690577) (lf 113260637044764) (lf 855780697364103206) (lf 114910844690577)) (node (lf 3691405331) (lf 810740295393411100) (lf 3691405331) (lf 3691405331)) (node (lf 4280059004650550607892) (lf 9150503893848021368884) (lf 4280059004650550607892) (lf 4280059004650550607892)) (node (lf 132507192090831) (lf 78074452492296) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 253979) (lf 1116999922052169780) (lf 1098982774629367858) (lf 253979)) (node (lf 3355787290) (lf 1135023662652096540) (lf 3355787290) (lf 3355787290)) (node (lf 2056403) (lf 8265069196502723313736) (lf 2056403) (lf 2056403)) (node (lf 136905641320661) (lf 8707628891700623392780) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 1122313) (lf 69827176611934) (lf 9002947938064399990804) (lf 1122313)) (node (lf 97318121824421) (lf 1144052856904466556) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663051) (lf 9298239963929923944478) (lf 1663051) (lf 1663051)) (node (lf 15906676933) (lf 1044951121154342920) (lf 15906676933) (lf 15906676933))) (node (node (lf 5301739535) (lf 3178861) (lf 16375873652) (lf 5301739535)) (node (lf 8707655931444491223180) (lf 7822320286348798918672) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395977) (lf 7600959372857044434988) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943787) (lf 14966669354) (lf 16040943787) (lf 16040943787))) (node (node (lf 29139004465171) (lf 756694358199435294) (lf 9002947947960004640806) (lf 29139004465171)) (node (lf 63775231590436) (lf 1008900880973791260) (lf 63775231590436) (lf 63775231590436)) (node (lf 974871) (lf 9150666023434607001652) (lf 974871) (lf 974871)) (node (lf 62129856913489) (lf 8781388844198808289288) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 105014166282395) (lf 918844280247222307) (lf 15839232108) (lf 105014166282395)) (node (lf 139650796011678) (lf 8855193846986918133790) (lf 139650796011678) (lf 139650796011678)) (node (lf 8389369885) (lf 9372062992111659581512) (lf 8389369885) (lf 8389369885)) (node (lf 9298276040563618513076) (lf 134149814779916) (lf 9298276040563618513076) (lf 9298276040563618513076))))) (node (node (node (node (lf 1138823) (lf 16577781943) (lf 12617629710) (lf 1138823)) (node (lf 1368227) (lf 1144026468625399884) (lf 130855843250256) (lf 1368227)) (node (lf 8412634141899923931268) (lf 8264952079822667284510) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332622934096) (lf 9298276018015710412876) (lf 53332622934096) (lf 53332622934096))) (node (node (lf 1138699) (lf 3350935) (lf 936839992696242214) (lf 1138699)) (node (lf 8560081976655523119240) (lf 7526983229984559317008) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130305886871693) (lf 7527172394363048755240) (lf 130305886871693) (lf 130305886871693)) (node (lf 1908841) (lf 950349691261059092) (lf 1908841) (lf 1908841))) (node (node (lf 26939175854089) (lf 878300893047848976) (lf 7674647265562168016932) (lf 26939175854089)) (node (lf 7583703085) (lf 8855391997673941401616) (lf 7583703085) (lf 7583703085)) (node (lf 132505178595473) (lf 9298113870836938735660) (lf 132505178595473) (lf 132505178595473)) (node (lf 139104127639757) (lf 1728700) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3691175943) (lf 1135014319085289502) (lf 127554758180906) (lf 3691175943)) (node (lf 1499191) (lf 1080963973643681820) (lf 1499191) (lf 1499191)) (node (lf 8120967257) (lf 8265069186607118663734) (lf 8120967257) (lf 8120967257)) (node (lf 132506789224625) (lf 12751798280) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 2483134469) (lf 8389615731) (lf 6125057704176870785044) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 1117009263874179139) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259970569) (lf 8265042151815214858270) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876131) (lf 9372062995410194464846) (lf 1876131) (lf 1876131))) (node (node (lf 15944059559941) (lf 3178789) (lf 936845490254381104) (lf 15944059559941)) (node (lf 59926403964941) (lf 7379472327789397770256) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 9150539916047970631720) (lf 1695823) (lf 1695823)) (node (lf 128108608430249) (lf 1310803) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 97317584773263) (lf 89620801110044) (lf 9003056033251550101540) (lf 97317584773263)) (node (lf 132503030833321) (lf 810734797835190300) (lf 132503030833321) (lf 132503030833321)) (node (lf 8855446076609772716176) (lf 9297978767246163886132) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9298240007368015970476) (lf 15571083368) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10805747849) (lf 1116999921515298860) (lf 12752126000) (lf 10805747849)) (node (lf 12282405033) (lf 1117004865827602460) (lf 12282405033) (lf 12282405033)) (node (lf 614427) (lf 9372026953419035902006) (lf 614427) (lf 614427)) (node (lf 68727329415253) (lf 1044923083876270092) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1105927) (lf 139105067245805) (lf 96766955749396) (lf 1105927)) (node (lf 26940786663461) (lf 1135030264486920288) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502109321) (lf 9298086841542593069086) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047258149) (lf 9372081019704308629600) (lf 7047258149) (lf 7047258149))) (node (node (lf 112709673787525) (lf 3342661) (lf 130854635700334) (lf 112709673787525)) (node (lf 103915728511141) (lf 9297969740255699828752) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781650092016033906830) (lf 9297969755648862617644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449976939) (lf 14966620196) (lf 7449976939) (lf 7449976939))) (node (node (lf 7674638256168252850316) (lf 123151745048604) (lf 96768163708966) (lf 7674638256168252850316)) (node (lf 133602945179827) (lf 927833887449874460) (lf 133602945179827) (lf 133602945179827)) (node (lf 8117540287063797563540) (lf 8265069185507607035956) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140203773485263) (lf 738678308946083848) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 51129237020685) (lf 900827140072210486) (lf 114361155321906) (lf 51129237020685)) (node (lf 67073565081626) (lf 1135030259721961500) (lf 67073565081626) (lf 67073565081626)) (node (lf 2056347) (lf 8265096218100487585864) (lf 2056347) (lf 2056347)) (node (lf 134706483601589) (lf 96766418878476) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 9740205138888510980100) (lf 140204578889919) (lf 130851816718356) (lf 9740205138888510980100)) (node (lf 11879653543) (lf 810727101253779472) (lf 11879653543) (lf 11879653543)) (node (lf 15772262603) (lf 9372080983420424912926) (lf 15772262603) (lf 15772262603)) (node (lf 15369543845) (lf 14161084424) (lf 15369543845) (lf 15369543845))) (node (node (lf 87420906365067) (lf 3342701) (lf 8781397866791225835556) (lf 87420906365067)) (node (lf 3288686631) (lf 9298059812248247402512) (lf 3288686631) (lf 3288686631)) (node (lf 53331750395921) (lf 9298059827641410191404) (lf 53331750395921) (lf 53331750395921)) (node (lf 1941613) (lf 14161412144) (lf 1941613) (lf 1941613))) (node (node (lf 46731190509573) (lf 819744752982736926) (lf 127554489745446) (lf 46731190509573)) (node (lf 12148170917) (lf 1144008871808172060) (lf 12148170917) (lf 12148170917)) (node (lf 1777863) (lf 9372062981116543303732) (lf 1777863) (lf 1777863)) (node (lf 62129722695729) (lf 855775197792616456) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 105014031999119) (lf 1008916280780783688) (lf 1062963874020294736) (lf 105014031999119)) (node (lf 1630403) (lf 6641602572536254922782) (lf 1630403) (lf 1630403)) (node (lf 14832804045) (lf 8855365009061525962828) (lf 14832804045) (lf 14832804045)) (node (lf 9298276040562678857908) (lf 103364831592462) (lf 9298276040562678857908) (lf 9298276040562678857908))))) (node (node (node (node (lf 1204363) (lf 66528373276776) (lf 114358739402766) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 1117005968225271886) (lf 134155988795496) (lf 88253503491431971867082756)) (node (lf 5302198343) (lf 9371756724247253647390) (lf 5302198343) (lf 5302198343)) (node (lf 8302034753247350751392) (lf 8855392031758801862734) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 9597722763) (lf 3293449) (lf 792727003643379754) (lf 9597722763)) (node (lf 876587) (lf 8855148803294062952464) (lf 876587) (lf 876587)) (node (lf 130306960662733) (lf 8855337967672552390696) (lf 130306960662733) (lf 130306960662733)) (node (lf 66527500738601) (lf 1062965520469164052) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 44531361882121) (lf 954852740864573456) (lf 1062952877159186468) (lf 44531361882121)) (node (lf 925745) (lf 8855446040869469945872) (lf 925745) (lf 925745)) (node (lf 132506252353741) (lf 9298167914032467279916) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057823949) (lf 1556563) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1499287) (lf 819747502097350696) (lf 855781797546836016) (lf 1499287)) (node (lf 64874877337622) (lf 918844280247222300) (lf 64874877337622) (lf 64874877337622)) (node (lf 16711885013) (lf 9371873831031705026614) (lf 16711885013) (lf 16711885013)) (node (lf 1085498367919390896) (lf 134149546344456) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 4630814725) (lf 1007731) (lf 7674584206371291693076) (lf 4630814725)) (node (lf 3691323431) (lf 1135023667417153620) (lf 3691323431) (lf 3691323431)) (node (lf 3837283095438648967176) (lf 9371846796239801221150) (lf 3837283095438648967176) (lf 3837283095438648967176)) (node (lf 1892515) (lf 9371954912317672259668) (lf 1892515) (lf 1892515))) (node (node (lf 42334217674757) (lf 3309861) (lf 11812470832) (lf 42334217674757)) (node (lf 59926403915789) (lf 8855211853688846254096) (lf 59926403915789) (lf 59926403915789)) (node (lf 4058707078566841499662) (lf 9298167911833444024360) (lf 4058707078566841499662) (lf 4058707078566841499662)) (node (lf 128108474212521) (lf 950350791846445092) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 97316510998665) (lf 107213926793244) (lf 134151425392676) (lf 97316510998665)) (node (lf 131953275011240) (lf 927828389891653660) (lf 131953275011240) (lf 131953275011240)) (node (lf 1990867) (lf 7822320306140008218676) (lf 1990867) (lf 1990867)) (node (lf 69826572574799) (lf 15973638254) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1319049) (lf 927848737702264884) (lf 129754184122416) (lf 1319049)) (node (lf 16711606441) (lf 1008919572671741980) (lf 16711606441) (lf 16711606441)) (node (lf 1810643) (lf 7600977402648716738632) (lf 1810643) (lf 1810643)) (node (lf 66528306044981) (lf 6493992581253686394892) (lf 66528306044981) (lf 66528306044981)))) (node (node (node (lf 9597689991) (lf 139104664395965) (lf 97866467393556) (lf 9597689991)) (node (lf 57727649128487) (lf 1144037463741677664) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035209) (lf 9150539910550412492830) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852564549) (lf 9372081032898448162936) (lf 7852564549) (lf 7852564549))) (node (node (lf 918813498284261508) (lf 3318163) (lf 13154648132) (lf 918813498284261508)) (node (lf 130304812916909) (lf 7822239221555506102288) (lf 130304812916909) (lf 130304812916909)) (node (lf 62127843434573) (lf 7600878308063751618604) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449960523) (lf 950373881725190182) (lf 7449960523) (lf 7449960523))) (node (node (lf 3422724115) (lf 131952334995484) (lf 936852087726800934) (lf 3422724115)) (node (lf 1089970077883973778) (lf 1116985074618007580) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 729171) (lf 8855392017465150701620) (lf 729171) (lf 729171)) (node (lf 1080995317913796814) (lf 104464343171080) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 50579481247756) (lf 1008906378532012067) (lf 134152364916786) (lf 50579481247756)) (node (lf 16912982196) (lf 1144046255204073500) (lf 16912982196) (lf 16912982196)) (node (lf 6510321741) (lf 9371900862525073948744) (lf 6510321741) (lf 6510321741)) (node (lf 136905641205973) (lf 12617613324) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 9740205152083120300036) (lf 1148555360443547838) (lf 801730904363253796) (lf 9740205152083120300036)) (node (lf 15637749927) (lf 927820693310242832) (lf 15637749927) (lf 15637749927)) (node (lf 8634004080183119200394) (lf 8264916056523206393896) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7047274535) (lf 1098994316951322636) (lf 7047274535) (lf 7047274535))) (node (node (lf 113810124972175) (lf 3309941) (lf 846770199440212004) (lf 113810124972175)) (node (lf 7449485351) (lf 8265060158517142978576) (lf 7449485351) (lf 7449485351)) (node (lf 62127843385361) (lf 8855355984270085161004) (lf 62127843385361) (lf 62127843385361)) (node (lf 68727060930605) (lf 1044951123972915250) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14295408787) (lf 927848736225869854) (lf 846773498377797674) (lf 14295408787)) (node (lf 99517816152213) (lf 927840484519739420) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023635) (lf 8265042165009354391606) (lf 2023635) (lf 2023635)) (node (lf 4169459615997977296944) (lf 855777396815904776) (lf 4169459615997977296944) (lf 4169459615997977296944))) (node (node (lf 8191210140627843072142) (lf 1144024269602144328) (lf 15570813032) (lf 8191210140627843072142)) (node (lf 97926681079912863791333380) (lf 7600833264370896437278) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 794719) (lf 8265096220299510841420) (lf 794719) (lf 794719)) (node (lf 8523800691) (lf 6494001589552452780046) (lf 8523800691) (lf 8523800691)))))) (node (node (node (node (node (lf 90119) (lf 17114800375) (lf 846773496498749454) (lf 90119)) (node (lf 15100813457) (lf 1008918473160097859) (lf 127556503011396) (lf 15100813457)) (node (lf 125908377215173) (lf 9297933719155262193694) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827023) (lf 8855446073854818779212) (lf 1827023) (lf 1827023))) (node (node (lf 92918464454789) (lf 3195139) (lf 1062939682751217700) (lf 92918464454789)) (node (lf 11342749833) (lf 1134986279256293392) (lf 11342749833) (lf 11342749833)) (node (lf 59928820162573) (lf 7822230227550390878248) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257831) (lf 950350790370050062) (lf 15638257831) (lf 15638257831))) (node (node (lf 927828394321764490) (lf 89619861569552) (lf 855780697229885476) (lf 927828394321764490)) (node (lf 7449403407) (lf 7822347307946563190800) (lf 7449403407) (lf 7449403407)) (node (lf 132505178595533) (lf 8855364991469339918380) (lf 132505178595533) (lf 132505178595533)) (node (lf 110016382146554406048989228) (lf 14966833340) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117110136283269) (lf 1008893184392585246) (lf 104466222497834) (lf 117110136283269)) (node (lf 12148056213) (lf 1135006070465789980) (lf 12148056213) (lf 12148056213)) (node (lf 2023575) (lf 7822338321638029361206) (lf 2023575) (lf 2023575)) (node (lf 132507192107185) (lf 855781794862481416) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 7158066364012550996100) (lf 16712130793) (lf 765699907515662356) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 1008922871206674499) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503843527) (lf 8855256897381701435422) (lf 15503843527) (lf 15503843527)) (node (lf 876645) (lf 9150593980134220103758) (lf 876645) (lf 876645))) (node (node (lf 13624270987) (lf 3293453) (lf 936842191719497770) (lf 13624270987)) (node (lf 128654337392778) (lf 6641584550441164013584) (lf 128654337392778) (lf 128654337392778)) (node (lf 130306960629901) (lf 8265060171711282511912) (lf 130306960629901) (lf 130306960629901)) (node (lf 108807751488355205487820872) (lf 116009618112550) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 79724190736521) (lf 1008913528579162128) (lf 1044939578161299492) (lf 79724190736521)) (node (lf 3288702993) (lf 9298239956233342550032) (lf 3288702993) (lf 3288702993)) (node (lf 132505178546321) (lf 9298276000423524368428) (lf 132505178546321) (lf 132505178546321)) (node (lf 139104127590605) (lf 14966882372) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12282159239) (lf 918841537910636588) (lf 936852088397889584) (lf 12282159239)) (node (lf 12819292327) (lf 1117002666804314140) (lf 12819292327) (lf 12819292327)) (node (lf 16711885001) (lf 9371900852629469298742) (lf 16711885001) (lf 16711885001)) (node (lf 16443662515) (lf 738678309214519308) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 10000375941) (lf 17114816755) (lf 8560036929110215540756) (lf 10000375941)) (node (lf 127005875298439) (lf 1080987068958376032) (lf 127005875298439) (lf 127005875298439)) (node (lf 110514274869385) (lf 9150503881753393463326) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990819) (lf 9372062998708729348180) (lf 1990819) (lf 1990819))) (node (node (lf 81000834017453136398098442) (lf 3326259) (lf 11946688562) (lf 81000834017453136398098442)) (node (lf 130304007577771) (lf 7379508356586416799760) (lf 130304007577771) (lf 130304007577771)) (node (lf 131405666967695) (lf 9298275998224501112872) (lf 131405666967695) (lf 131405666967695)) (node (lf 9150666052579048063176) (lf 950367284521107492) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 97317584773257) (lf 109964249595932) (lf 93469628776486) (lf 97317584773257)) (node (lf 1466419) (lf 1134993975837704220) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 9371846808334429126708) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523735119) (lf 76974940848136) (lf 8523735119) (lf 8523735119))) (node (node (lf 1269787) (lf 1008905279020490804) (lf 1098981675117740082) (lf 1269787)) (node (lf 2039977) (lf 1008922871206674460) (lf 2039977) (lf 2039977)) (node (lf 2056415) (lf 9298077857433082495048) (lf 2056415) (lf 2056415)) (node (lf 112434676543674628493180980) (lf 6494001588452941152268) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 11208417415) (lf 9335178535360133824700) (lf 1044939577087557652) (lf 11208417415)) (node (lf 57727649128457) (lf 1135043458626453624) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262138234951729288) (lf 9298167906335885885470) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241477) (lf 116011094310920) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3228009) (lf 1099008062188847212) (lf 1171471)) (node (lf 130304812884109) (lf 9371765723749927010320) (lf 130304812884109) (lf 130304812884109)) (node (lf 62128917192783) (lf 9297978762848117375020) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906726059) (lf 11140849702) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013756563) (lf 138551552344092) (lf 7674728331454972461094) (lf 12013756563)) (node (lf 64324987412501) (lf 918828887084204060) (lf 64324987412501) (lf 64324987412501)) (node (lf 778263) (lf 9150593965840568942644) (lf 778263) (lf 778263)) (node (lf 62129856946281) (lf 6493992579054663139336) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 51679127093270) (lf 1135014320695902262) (lf 13154877508) (lf 51679127093270)) (node (lf 17047216310) (lf 7379454321087469649950) (lf 17047216310) (lf 17047216310)) (node (lf 6241820701) (lf 9298239987019668127816) (lf 6241820701) (lf 6241820701)) (node (lf 139104664330421) (lf 127552744914956) (lf 139104664330421) (lf 139104664330421))))) (node (node (node (node (lf 1204357) (lf 16577880247) (lf 855781795265134606) (lf 1204357)) (node (lf 352291) (lf 1117004870861127756) (lf 8781695128555888640080) (lf 352291)) (node (lf 125908377182341) (lf 7527082316872943042590) (lf 125908377182341) (lf 125908377182341)) (node (lf 436900847076180048) (lf 9150666036628746534988) (lf 436900847076180048) (lf 436900847076180048))) (node (node (lf 110512261177481) (lf 3293443) (lf 792724804620124198) (lf 110512261177481)) (node (lf 15637815465) (lf 6641539514444890226704) (lf 15637815465) (lf 15637815465)) (node (lf 3984911095072614334476) (lf 8264961092519480180776) (lf 3984911095072614334476) (lf 3984911095072614334476)) (node (lf 16577781927) (lf 1071972719321268238) (lf 16577781927) (lf 16577781927))) (node (node (lf 9346855575561) (lf 878288798419763216) (lf 96768029491236) (lf 9346855575561)) (node (lf 1450033) (lf 9298086833846011674640) (lf 1450033) (lf 1450033)) (node (lf 114912858284177) (lf 8265096202707324796972) (lf 114912858284177) (lf 114912858284177)) (node (lf 139104396091627) (lf 129756533588076) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3691175955) (lf 1116982328389730334) (lf 12752076842) (lf 3691175955)) (node (lf 134702859460757) (lf 927841584031383580) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973385289) (lf 9298077847537477845046) (lf 5973385289) (lf 5973385289)) (node (lf 132507057856721) (lf 882809989696618504) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 2483101701) (lf 1121531563521933528) (lf 1062937482922655764) (lf 2483101701)) (node (lf 125906229502117) (lf 1080980471888609364) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 7527172388865490616350) (lf 1646665) (lf 1646665)) (node (lf 1925349) (lf 9298239990318203011150) (lf 1925349) (lf 1925349))) (node (node (lf 1155085) (lf 3277077) (lf 11409817642) (lf 1155085)) (node (lf 59926672416811) (lf 9150341744470226436112) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854109071898132620) (lf 9371873823335123632168) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803303) (lf 14161526944) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 88520417992841) (lf 1143993478645309456) (lf 9002947946860493013028) (lf 88520417992841)) (node (lf 62125695639569) (lf 9372080975723843518480) (lf 62125695639569) (lf 62125695639569)) (node (lf 8855378520966094717072) (lf 7600878312461798129716) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9298240007368016167116) (lf 1071984268823871592) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10805764233) (lf 1008900880973979692) (lf 1044939578966605872) (lf 10805764233)) (node (lf 105015642841255) (lf 954875276826345500) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007709) (lf 9371954895824997842998) (lf 1007709) (lf 1007709)) (node (lf 2007157) (lf 103364831576076) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13221666949) (lf 68727664967772) (lf 855780696156143636) (lf 13221666949)) (node (lf 8486322021408760414342) (lf 1117015865977405536) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107132035269) (lf 8265069173412979130398) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315726437) (lf 9372026976508780085344) (lf 7315726437) (lf 7315726437))) (node (node (lf 112709673787531) (lf 3227973) (lf 130854501482606) (lf 112709673787531)) (node (lf 103915460059277) (lf 8264952072126085890064) (lf 103915460059277) (lf 103915460059277)) (node (lf 8191291231262545068174) (lf 7822230229749414133804) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9150666052579047833768) (lf 1071972720797663268) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 6493974569610265067656) (lf 113262784528412) (lf 7674638259462424887334) (lf 6493974569610265067656)) (node (lf 7717969971) (lf 819747494782369820) (lf 7717969971) (lf 7717969971)) (node (lf 4280059003001081724948) (lf 9298077846437966217268) (lf 4280059003001081724948) (lf 4280059003001081724948)) (node (lf 140203907735783) (lf 6124985639985762959368) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671579283) (lf 1135006073083625524) (lf 12752142386) (lf 10671579283)) (node (lf 8187691050) (lf 1144030862041055260) (lf 8187691050) (lf 8187691050)) (node (lf 1728667) (lf 8855365006862502707272) (lf 1728667) (lf 1728667)) (node (lf 136905641320629) (lf 93467883945996) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 22541129293831) (lf 69827176546398) (lf 114359142055956) (lf 22541129293831)) (node (lf 11342766245) (lf 711647907975233552) (lf 11342766245) (lf 11342766245)) (node (lf 5302231115) (lf 9372026940224896368670) (lf 5302231115) (lf 5302231115)) (node (lf 15906676901) (lf 1062965519663857672) (lf 15906676901) (lf 15906676901))) (node (node (lf 2080497675) (lf 3195245) (lf 6494001601647080685604) (lf 2080497675)) (node (lf 8707709976289488486540) (lf 8265042144118633463824) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418185) (lf 8265042159511796252716) (lf 62127843418185) (lf 62127843418185)) (node (lf 16846250155) (lf 116011094638640) (lf 16846250155) (lf 16846250155))) (node (node (lf 46731190509587) (lf 774708756708950046) (lf 114360350015526) (lf 46731190509587)) (node (lf 63775231590420) (lf 1080958476085461020) (lf 63775231590420) (lf 63775231590420)) (node (lf 4353854988144442130454) (lf 9298239976024551850036) (lf 4353854988144442130454) (lf 4353854988144442130454)) (node (lf 62129856913457) (lf 90169080578056) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 105014166282391) (lf 918844288233209928) (lf 15973449838) (lf 105014166282391)) (node (lf 565315) (lf 9150341752166807830558) (lf 565315) (lf 565315)) (node (lf 15101305045) (lf 9372081006510169096264) (lf 15101305045) (lf 15101305045)) (node (lf 9298276040563618382004) (lf 81373390077966) (lf 9298276040563618382004) (lf 9298276040563618382004))))) (node (node (node (node (lf 1204359) (lf 9372063017957968363702) (lf 12751847438) (lf 1204359)) (node (lf 1400995) (lf 954876383787122766) (lf 134154378182736) (lf 1400995)) (node (lf 8412670170696942895236) (lf 8855247890182446678046) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 53332622901328) (lf 9372062994310682837068) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 1006739467) (lf 3178761) (lf 1044926383753330726) (lf 1006739467)) (node (lf 1400875) (lf 7600770206279531741200) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 7600959370658021179432) (lf 121510062301381) (lf 121510062301381)) (node (lf 66528037642343) (lf 116011094409236) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 44531361898505) (lf 819744752043212816) (lf 8560090981101837107236) (lf 44531361898505)) (node (lf 401449) (lf 9150539902853831098384) (lf 401449) (lf 401449)) (node (lf 123709085556937) (lf 9371900847131911159852) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104127639725) (lf 1827004) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1237139) (lf 1144003926154002462) (lf 129753781469226) (lf 1237139)) (node (lf 30239925518358) (lf 1116992771199516700) (lf 30239925518358) (lf 30239925518358)) (node (lf 8120901705) (lf 8855364996966898057270) (lf 8120901705) (lf 8120901705)) (node (lf 1085498367919587536) (lf 114358336749576) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 4630618117) (lf 8389615723) (lf 6493992585651732906004) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 1117009268907638868) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874249) (lf 8855337962174994251806) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925351) (lf 8855446078252865290324) (lf 1925351) (lf 1925351))) (node (node (lf 24740957921293) (lf 3195173) (lf 1044931881311469616) (lf 24740957921293)) (node (lf 26941055082509) (lf 7600833256674315042832) (lf 26941055082509) (lf 26941055082509)) (node (lf 61028331806735) (lf 9298113868637915480104) (lf 61028331806735) (lf 61028331806735)) (node (lf 136905372803301) (lf 1728672) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 114909770817679) (lf 107212987154460) (lf 127554355527716) (lf 114909770817679)) (node (lf 132503030833297) (lf 819741997224149020) (lf 132503030833297) (lf 132503030833297)) (node (lf 696403) (lf 9371765743541136310324) (lf 696403) (lf 696403)) (node (lf 9298226494919463764140) (lf 1099008065611399276) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1319061) (lf 1135001675037114412) (lf 107763951239216) (lf 1319061)) (node (lf 1499317) (lf 1135019264605519900) (lf 1499317) (lf 1499317)) (node (lf 1007643) (lf 9298276005921082507318) (lf 1007643) (lf 1007643)) (node (lf 68727597867109) (lf 1062937482385784844) (lf 68727597867109) (lf 68727597867109)))) (node (node (node (lf 1006706695) (lf 139105067245757) (lf 846774596413046804) (lf 1006706695)) (node (lf 22542605918217) (lf 1144037459110920227) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 9371873817837565493278) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852630117) (lf 9298276037806919712880) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552868493) (lf 3342667) (lf 134153170583668) (lf 112711552868493)) (node (lf 97318390243469) (lf 9371756716550672252944) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 9371756731943835041836) (lf 1712209) (lf 1712209)) (node (lf 8255283307) (lf 116011094556710) (lf 8255283307) (lf 8255283307))) (node (node (lf 7674638256168252850312) (lf 123156241842204) (lf 8560090982201348735014) (lf 7674638256168252850312)) (node (lf 819754100241744018) (lf 954855485616750620) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 9003002018649834406036) (lf 9298086853637220974644) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140203773452495) (lf 765699906710355976) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 15944663597068) (lf 918841538581725238) (lf 127555295051826) (lf 15944663597068)) (node (lf 139100905971885) (lf 1144037459110920220) (lf 139100905971885) (lf 139100905971885)) (node (lf 9224371956932425629850) (lf 8855392028460266979400) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139104933028069) (lf 855781795130916876) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 79791760605864921497911300) (lf 140204578824383) (lf 134150351650836) (lf 79791760605864921497911300)) (node (lf 97318121824393) (lf 819734300642738192) (lf 97318121824393) (lf 97318121824393)) (node (lf 13758980235) (lf 6715389554328785485864) (lf 13758980235) (lf 13758980235)) (node (lf 9003074085041038983332) (lf 14966390792) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 113809185431691) (lf 3162479) (lf 9002758795676143108132) (lf 113809185431691)) (node (lf 3288686607) (lf 9371846788543219826704) (lf 3288686607) (lf 3288686607)) (node (lf 62127843418129) (lf 9371846803936382615596) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727060930667) (lf 14966718512) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 46732801187861) (lf 900827138461597726) (lf 129753513033766) (lf 46732801187861)) (node (lf 16443154611) (lf 819754091852234780) (lf 16443154611) (lf 16443154611)) (node (lf 2023641) (lf 9372080995515052818484) (lf 2023641) (lf 2023641)) (node (lf 62129722499121) (lf 8560036922513145774088) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 8191075032088930599054) (lf 1080973874818842696) (lf 1098992671039324240) (lf 8191075032088930599054)) (node (lf 1663171) (lf 6715389548831227346974) (lf 1663171) (lf 1663171)) (node (lf 16980353237) (lf 9150512914241415659596) (lf 16980353237) (lf 16980353237)) (node (lf 2023543) (lf 10738581518) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1335435) (lf 66528373276760) (lf 129751902421006) (lf 1335435)) (node (lf 88255274414894044227608610) (lf 1117005970372755534) (lf 130857722298476) (lf 88255274414894044227608610)) (node (lf 6912794631) (lf 7379517371482252951582) (lf 6912794631) (lf 6912794631)) (node (lf 1013431976714764448) (lf 9150539936938691559502) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 10403029131) (lf 3326217) (lf 801734202898137130) (lf 10403029131)) (node (lf 94569476931722) (lf 9150296708473952649232) (lf 94569476931722) (lf 94569476931722)) (node (lf 130306155323533) (lf 9150485872852442087464) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528037642313) (lf 1071972719723921428) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 44533509398541) (lf 954870333050617872) (lf 1098981674178215972) (lf 44533509398541)) (node (lf 7583703057) (lf 9150593946049359642640) (lf 7583703057) (lf 7583703057)) (node (lf 123709085556881) (lf 9371954890327439704108) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057823917) (lf 1728702) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671546515) (lf 918826693899681832) (lf 8560090987698906873904) (lf 10671546515)) (node (lf 12819292339) (lf 927851479636181020) (lf 12819292339) (lf 12819292339)) (node (lf 1777877) (lf 8265096208204882935862) (lf 1777877) (lf 1777877)) (node (lf 1085498367650955440) (lf 720654015100207116) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 9463472261) (lf 1007723) (lf 8560027921910960783380) (lf 9463472261)) (node (lf 3691307015) (lf 1144030864524427348) (lf 3691307015) (lf 3691307015)) (node (lf 3837319128084159971336) (lf 7600977379558972555294) (lf 3837319128084159971336) (lf 3837319128084159971336)) (node (lf 1990891) (lf 9150666041026793046100) (lf 1990891) (lf 1990891))) (node (node (lf 42334217805837) (lf 3326245) (lf 103366039699506) (lf 42334217805837)) (node (lf 486415151055323148) (lf 9150359758868735950864) (lf 486415151055323148) (lf 486415151055323148)) (node (lf 4058707078566841466894) (lf 9371954888128416448552) (lf 4058707078566841466894) (lf 4058707078566841466894)) (node (lf 136905372803273) (lf 950356289404665892) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 114908697043081) (lf 98966985670684) (lf 6494019617145101828134) (lf 114908697043081)) (node (lf 1080961228892078224) (lf 954849988058529820) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1728659) (lf 8265042163909842763828) (lf 1728659) (lf 1728659)) (node (lf 8523751535) (lf 15973736558) (lf 8523751535) (lf 8523751535))) (node (node (lf 14563942537) (lf 954862087988478004) (lf 130853695766576) (lf 14563942537)) (node (lf 2039991) (lf 1080977167783411740) (lf 2039991) (lf 2039991)) (node (lf 1810635) (lf 7822338331533634011208) (lf 1810635) (lf 1810635)) (node (lf 66528305913909) (lf 846766899294666764) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 11208302727) (lf 1139548161054703836) (lf 104466222317588) (lf 11208302727)) (node (lf 57727112241161) (lf 1117024659922944112) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906121) (lf 9298113863140357341214) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852564517) (lf 950337595827666952) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046280383705464964) (lf 3162467) (lf 1044949473497514064) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 8264961079325340647440) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523155985) (lf 7822239236948668891180) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449960491) (lf 1044951123167608870) (lf 7449960491) (lf 7449960491))) (node (node (lf 10403094675) (lf 131954482479132) (lf 1071960076548161574) (lf 10403094675)) (node (lf 1089971177395601554) (lf 1144006672784883740) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 729159) (lf 9150539922645040398388) (lf 729159) (lf 729159)) (node (lf 1144046262788374734) (lf 1044923083607834632) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 414347110381682700) (lf 1008906383028650038) (lf 114361961513040) (lf 414347110381682700)) (node (lf 16912982188) (lf 1135043453861691420) (lf 16912982188) (lf 16912982188)) (node (lf 8389402717) (lf 8855446071655795523656) (lf 8389402717) (lf 8389402717)) (node (lf 136905641205941) (lf 1098982772079230988) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 9731907719) (lf 1148555359906676926) (lf 103365100175396) (lf 9731907719)) (node (lf 128104447402121) (lf 954842291477118992) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679437) (lf 8855211866882985787432) (lf 1679437) (lf 1679437)) (node (lf 7449927719) (lf 14161117196) (lf 7449927719) (lf 7449927719))) (node (node (lf 113810124955787) (lf 3342709) (lf 8707628904894762926116) (lf 113810124955787)) (node (lf 7449485327) (lf 8855355968876922372112) (lf 7449485327) (lf 7449485327)) (node (lf 62128917192721) (lf 9150503889449974857772) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722466349) (lf 1062965522482430002) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117110136283283) (lf 954852741804097566) (lf 855780697632538666) (lf 117110136283283)) (node (lf 134702322573477) (lf 954862082686615580) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728663) (lf 8855337975369133785142) (lf 1728663) (lf 1728663)) (node (lf 508967238280806448) (lf 93467615510536) (lf 508967238280806448) (lf 508967238280806448))) (node (node (lf 8191210140077751713934) (lf 927853686511222860) (lf 15839248492) (lf 8191210140077751713934)) (node (lf 97926681115941660810297348) (lf 7822194193255813709854) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778319) (lf 8855392030659290234956) (lf 778319) (lf 778319)) (node (lf 8523800679) (lf 846767998940528654) (lf 8523800679) (lf 8523800679)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16712130791) (lf 855780695753490446) (lf 77978150488493595035746308)) (node (lf 123156108132496) (lf 1008918479804039244) (lf 129755526299716) (lf 123156108132496)) (node (lf 117111478853765) (lf 9371720695450234617886) (lf 117111478853765) (lf 117111478853765)) (node (lf 2089183) (lf 9150593979034708475980) (lf 2089183) (lf 2089183))) (node (node (lf 13490004101) (lf 3227907) (lf 1098968479770247204) (lf 13490004101)) (node (lf 15637749925) (lf 1143993478645252112) (lf 15637749925) (lf 15637749925)) (node (lf 59928551661581) (lf 8264952085320225423400) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577847527) (lf 116011094360078) (lf 16577847527) (lf 16577847527))) (node (node (lf 927828394321764486) (lf 79169333723152) (lf 8560081973902582349860) (lf 927828394321764486)) (node (lf 26391097950222) (lf 8265069165716397735952) (lf 26391097950222) (lf 26391097950222)) (node (lf 114912858316945) (lf 9150512896649229615148) (lf 114912858316945) (lf 114912858316945)) (node (lf 110016824881924623630434348) (lf 116011631607876) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 954862087049461892) (lf 1008913529518686238) (lf 1062952877561839658) (lf 954862087049461892)) (node (lf 16443154597) (lf 1144013269854748700) (lf 16443154597) (lf 16443154597)) (node (lf 9076798002143725928598) (lf 8265060179407863906358) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 132507192074449) (lf 8560090965708674318344) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1089541) (lf 16712114409) (lf 801728704534691860) (lf 1089541)) (node (lf 95119098552453) (lf 1008922877850550356) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893165191) (lf 9150404802561591132190) (lf 13893165191) (lf 13893165191)) (node (lf 876647) (lf 9298167932724164952142) (lf 876647) (lf 876647))) (node (node (lf 11476885643) (lf 3326221) (lf 1044928582776586282) (lf 11476885643)) (node (lf 1417261) (lf 7822176171160722800656) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 9150503887250951602216) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 108807751488355205487820840) (lf 116010423418930) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 88520417992845) (lf 1116982327450206224) (lf 1062953976670814244) (lf 88520417992845)) (node (lf 7583703085) (lf 9372026932528314974224) (lf 7583703085) (lf 7583703085)) (node (lf 132506252353681) (lf 9372062976718496792620) (lf 132506252353681) (lf 132506252353681)) (node (lf 139104127590573) (lf 13959323728) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10805764245) (lf 954857689941966892) (lf 1062952877964492848) (lf 10805764245)) (node (lf 16577454263) (lf 1135017065582231580) (lf 16577454263) (lf 16577454263)) (node (lf 1777865) (lf 8855446061760190873654) (lf 1777865) (lf 1777865)) (node (lf 16577880243) (lf 747685508469276684) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11074117765) (lf 17114816747) (lf 91269397528596) (lf 11074117765)) (node (lf 819747502366670982) (lf 1117015860944044067) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128107132035271) (lf 9298077834343338311710) (lf 128107132035271) (lf 128107132035271)) (node (lf 1597603) (lf 9372081013107238862932) (lf 1597603) (lf 1597603))) (node (node (lf 81000834017453136196747268) (lf 3350935) (lf 12752224416) (lf 81000834017453136196747268)) (node (lf 103915460059301) (lf 7527082309176361648144) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405532717199) (lf 9372062974519473537064) (lf 131405532717199) (lf 131405532717199)) (node (lf 9150666052579048063144) (lf 950373881590972452) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 114909770817673) (lf 112161125400604) (lf 6567833615037838524454) (lf 114909770817673)) (node (lf 3691421747) (lf 1144001175226662940) (lf 3691421747) (lf 3691421747)) (node (lf 4280059004650550607940) (lf 7822338320538517733428) (lf 4280059004650550607940) (lf 4280059004650550607940)) (node (lf 110621361578709332567834702) (lf 720654014831771656) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 2080612379) (lf 1008913530995081268) (lf 12617924658) (lf 2080612379)) (node (lf 136351657132200) (lf 1080980466318344220) (lf 136351657132200) (lf 136351657132200)) (node (lf 1826971) (lf 9371864833728054919240) (lf 1826971) (lf 1826971)) (node (lf 112434676557187076642734132) (lf 6494019602851450667020) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 13356032135) (lf 1139544861982818492) (lf 1098982772616101908) (lf 13356032135)) (node (lf 216195324652584968) (lf 1144050655733727352) (lf 216195324652584968) (lf 216195324652584968)) (node (lf 8560262142083443769480) (lf 9371954882630858309662) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241445) (lf 116011228528648) (lf 15638241445) (lf 15638241445))) (node (node (lf 2080514063) (lf 3309929) (lf 15839002732) (lf 2080514063)) (node (lf 6936768500368374268044) (lf 7527172381168909221904) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750412305) (lf 9371765739143089799212) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846282987) (lf 14966636582) (lf 16846282987) (lf 16846282987))) (node (node (lf 7748434236364146507923) (lf 139648916504604) (lf 107763280150566) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 927836086473162780) (lf 64324987297813) (lf 64324987297813)) (node (lf 974919) (lf 9298167918430513791028) (lf 974919) (lf 974919)) (node (lf 62129856946257) (lf 855774098280972296) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 51679127093262) (lf 1144014371850010678) (lf 13960183888) (lf 51679127093262)) (node (lf 139650796011678) (lf 7822176178857304195102) (lf 139650796011678) (lf 139650796011678)) (node (lf 8389369933) (lf 9372026963314640552008) (lf 8389369933) (lf 8389369933)) (node (lf 134705544077493) (lf 129751768203276) (lf 134705544077493) (lf 134705544077493))))) (node (node (node (node (lf 1335429) (lf 17114783975) (lf 97866064740366) (lf 1335429)) (node (lf 417827) (lf 1135019269370642508) (lf 127557308317776) (lf 417827)) (node (lf 8412670172896167502018) (lf 7600869293167915466782) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 436900847076180048) (lf 9298239989218691383372) (lf 436900847076180048) (lf 436900847076180048))) (node (node (lf 13490266249) (lf 3318163) (lf 103365234393126) (lf 13490266249)) (node (lf 128104984289417) (lf 6715326490739862650896) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912724082885) (lf 9150404808059149271080) (lf 114912724082885) (lf 114912724082885)) (node (lf 15503777959) (lf 14161133582) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175854093) (lf 756694357259911184) (lf 846774597486788644) (lf 26939175854093)) (node (lf 3288703017) (lf 9371873810140984098832) (lf 3288703017) (lf 3288703017)) (node (lf 132506252353743) (lf 8855392013067104190508) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057873101) (lf 130856045215854) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 2080563207) (lf 1116999920575774750) (lf 107763548586026) (lf 2080563207)) (node (lf 134702322458773) (lf 954863182198259740) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901717) (lf 9371864823832450269238) (lf 8120901717) (lf 8120901717)) (node (lf 132507057856689) (lf 1062953974791766024) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 4630585349) (lf 2056315) (lf 1098966279941685268) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 1117009263874179107) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729796874309) (lf 7600959365160463040542) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990885) (lf 9372026966613175435342) (lf 1990885) (lf 1990885))) (node (node (lf 15944059559947) (lf 3293461) (lf 103365905481776) (lf 15944059559947)) (node (lf 24741897609229) (lf 9297915697060171284496) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 8265096200508301541416) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789404873) (lf 14966833312) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 97316511015049) (lf 1144003925214478352) (lf 114360215797796) (lf 97316511015049)) (node (lf 7583703057) (lf 756691601501437980) (lf 7583703057) (lf 7583703057)) (node (lf 8855446076609906966672) (lf 8264961099116549947444) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9298240007368016167084) (lf 1099005866588143720) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1319063) (lf 1008913530458210348) (lf 1062953977476120624) (lf 1319063)) (node (lf 105015642742935) (lf 1008918473160097820) (lf 105015642742935) (lf 105015642742935)) (node (lf 761883) (lf 9150666024534118629430) (lf 761883) (lf 761883)) (node (lf 68727597867123) (lf 104464343203852) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 13221798021) (lf 68727664902236) (lf 8560081965106489327636) (lf 13221798021)) (node (lf 1035927981061849222) (lf 1135030259721961507) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455598217) (lf 8855364983772758523934) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852597349) (lf 9298276029010826690656) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835723) (lf 3260741) (lf 134153036365940) (lf 112711552835723)) (node (lf 130304812884139) (lf 8855247882485865283600) (lf 130304812884139) (lf 130304812884139)) (node (lf 8781650092566125297806) (lf 8264952087519248678956) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9150666052578913616040) (lf 1098994318561935396) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7674566190327676371080) (lf 116559171977244) (lf 8560081975002093977638) (lf 7674566190327676371080)) (node (lf 92487031301390908245950482) (lf 900812289282998300) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470204565) (lf 9371864822732938641460) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192058063) (lf 855765302187819016) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671579275) (lf 1135014320561684532) (lf 107764085456946) (lf 10671579275)) (node (lf 8187691034) (lf 1080987063388209180) (lf 8187691034) (lf 8187691034)) (node (lf 2056395) (lf 9298086864632337252424) (lf 2056395) (lf 2056395)) (node (lf 139104664576213) (lf 846773496364531724) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 40134926016521) (lf 69826908110942) (lf 127553281785876) (lf 40134926016521)) (node (lf 92919941079177) (lf 756683904920027152) (lf 92919941079177) (lf 92919941079177)) (node (lf 99740291179273090748661770) (lf 9298275992726942973982) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443547845) (lf 1071972718918615048) (lf 16443547845) (lf 16443547845))) (node (node (lf 2080497671) (lf 3244397) (lf 6567788577942053109796) (lf 2080497671)) (node (lf 8707709974640019669132) (lf 8855337954478412857360) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388905489) (lf 8855337969871575646252) (lf 44535388905489) (lf 44535388905489)) (node (lf 15772246187) (lf 116011228856368) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801122323) (lf 810737553727979550) (lf 8781695105466144456742) (lf 46732801122323)) (node (lf 63775231475732) (lf 1116987273641295900) (lf 63775231475732) (lf 63775231475732)) (node (lf 1777875) (lf 9372026952319524274228) (lf 1777875) (lf 1777875)) (node (lf 62129856716849) (lf 6494001586253917896712) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 105014166282383) (lf 927851487487967304) (lf 16376103028) (lf 105014166282383)) (node (lf 614467) (lf 9297915704756752678942) (lf 614467) (lf 614467)) (node (lf 15101305037) (lf 7822347340931912024140) (lf 15101305037) (lf 15101305037)) (node (lf 9150688575524852891828) (lf 765699907113009166) (lf 9150688575524852891828) (lf 9150688575524852891828))))) (node (node (node (node (lf 1335431) (lf 2039929) (lf 107761669537806) (lf 1335431)) (node (lf 1466531) (lf 1008919577168183374) (lf 129757942218856) (lf 1466531)) (node (lf 8412670172895966150788) (lf 9150395795362336374814) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709622460577) (lf 9372081008709192351820) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 2885787659) (lf 3211529) (lf 1062940782262845478) (lf 2885787659)) (node (lf 368683) (lf 7822131135164449013776) (lf 368683) (lf 368683)) (node (lf 130306155323589) (lf 7822320299542938452008) (lf 130306155323589) (lf 130306155323589)) (node (lf 66527500755017) (lf 950367283447365652) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 44533509398543) (lf 878301992559493136) (lf 97867541135396) (lf 44533509398543)) (node (lf 3288670225) (lf 9298113855443775946768) (lf 3288670225) (lf 3288670225)) (node (lf 132505178579145) (lf 8855446056262632734764) (lf 132505178579145) (lf 132505178579145)) (node (lf 130307900154029) (lf 130856045232238) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1302679) (lf 1144021518340046878) (lf 130853293113386) (lf 1302679)) (node (lf 64874877435942) (lf 1135007169977434140) (lf 64874877435942) (lf 64874877435942)) (node (lf 15101272277) (lf 9150512902146787754038) (lf 15101272277) (lf 15101272277)) (node (lf 1085498367919587504) (lf 8781695088973470040072) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 2483200005) (lf 1024123) (lf 846766899831537684) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 1135023662652096547) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 3837319128084159971396) (lf 9150485867354883948574) (lf 3837319128084159971396) (lf 3837319128084159971396)) (node (lf 1990887) (lf 9150593983432754987092) (lf 1990887) (lf 1990887))) (node (node (lf 42333143965709) (lf 3227941) (lf 1062946279820984368) (lf 42333143965709)) (node (lf 59926672416805) (lf 7822194185559232315408) (lf 59926672416805) (lf 59926672416805)) (node (lf 4058707078566841499718) (lf 8855446054063609479208) (lf 4058707078566841499718) (lf 4058707078566841499718)) (node (lf 132506789388489) (lf 1310815) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 114910844559503) (lf 92369915805724) (lf 129753378816036) (lf 114910844559503)) (node (lf 132503030800529) (lf 900806791724777500) (lf 132503030800529) (lf 132503030800529)) (node (lf 1745107) (lf 7527172400960118521908) (lf 1745107) (lf 1745107)) (node (lf 9298240007367613317292) (lf 15839420524) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1220745) (lf 900818892459933748) (lf 114361021104176) (lf 1220745)) (node (lf 16711606453) (lf 1144026463994478620) (lf 16711606453) (lf 16711606453)) (node (lf 4501428942933141831706) (lf 9372062982216054931510) (lf 4501428942933141831706) (lf 4501428942933141831706)) (node (lf 68727597867093) (lf 10738565132) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 2617319431) (lf 139105067180221) (lf 855781795667787796) (lf 2617319431)) (node (lf 57727112241189) (lf 1144037461594194016) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668971721) (lf 8265096195010743402526) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693637) (lf 9372063014101892137072) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552835717) (lf 3244369) (lf 1556640) (lf 112711552835717)) (node (lf 130304007577765) (lf 7527091316375616405520) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523156041) (lf 7379517379178834346028) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315742795) (lf 116011228774438) (lf 7315742795) (lf 7315742795))) (node (node (lf 7674638256168252833928) (lf 123151745310748) (lf 97867675353126) (lf 7674638256168252833928)) (node (lf 1089971177462849698) (lf 1008898681950502940) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 9002984002601856041108) (lf 9371873829932193398836) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9372026984762366017742) (lf 792721504474628104) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 414347110381682700) (lf 927848737836482614) (lf 129754318340146) (lf 414347110381682700)) (node (lf 12685050028) (lf 1117024657037197340) (lf 12685050028) (lf 12685050028)) (node (lf 1810525) (lf 9150539933640156676168) (lf 1810525) (lf 1810525)) (node (lf 139104933028053) (lf 97865930522636) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 9740205152082650513412) (lf 140204310388927) (lf 765702107344224292) (lf 9740205152082650513412)) (node (lf 128104984289447) (lf 900799095143366672) (lf 128104984289447) (lf 128104984289447)) (node (lf 15772278987) (lf 7379472340983537303592) (lf 15772278987) (lf 15772278987)) (node (lf 1892455) (lf 950340894631034892) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365063) (lf 3285391) (lf 91270471270436) (lf 87420906365063)) (node (lf 7449485355) (lf 7600977371862391160848) (lf 7449485355) (lf 7449485355)) (node (lf 62128917192777) (lf 7822338316140471222316) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727060930661) (lf 116011094655026) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10182981059645083369476) (lf 918823944785068062) (lf 130853024677926) (lf 10182981059645083369476)) (node (lf 103915996995749) (lf 900818886352863260) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777815) (lf 7527172402059630149686) (lf 1777815) (lf 1777815)) (node (lf 62129454063665) (lf 8781397851398063046664) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 8191210140627843104918) (lf 1117002671837872200) (lf 13960200272) (lf 8191210140627843104918)) (node (lf 1613893) (lf 7379472335485979164702) (lf 1613893) (lf 1613893)) (node (lf 16980353229) (lf 9298086866831360507980) (lf 16980353229) (lf 16980353229)) (node (lf 8523817079) (lf 855774098683625486) (lf 8523817079) (lf 8523817079))))) (node (node (node (node (lf 1597579) (lf 66528373178456) (lf 130851414065166) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 1135020368882270286) (lf 134156257230956) (lf 88255274378863047984037892)) (node (lf 13893181639) (lf 7527091324072197799966) (lf 13893181639) (lf 13893181639)) (node (lf 1013431976714698912) (lf 9298113889528636407886) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 11476770955) (lf 3178765) (lf 103365502828586) (lf 11476770955)) (node (lf 128654404575394) (lf 9297870661063897497616) (lf 128654404575394) (lf 128654404575394)) (node (lf 130306960629957) (lf 9298059825442386935848) (lf 130306960629957) (lf 130306960629957)) (node (lf 66528037642281) (lf 14161182740) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 44533509398537) (lf 1008885487810928656) (lf 12617809956) (lf 44533509398537)) (node (lf 3288703017) (lf 9298167898639304491024) (lf 3288703017) (lf 3288703017)) (node (lf 132505178579089) (lf 9150666019036560490540) (lf 132505178579089) (lf 132505178579089)) (node (lf 139104396091597) (lf 1827006) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12282159251) (lf 1008913530189774888) (lf 9002812845468741419056) (lf 12282159251)) (node (lf 12282388647) (lf 954873077803057180) (lf 12282388647) (lf 12282388647)) (node (lf 15101272265) (lf 8855392018564662329398) (lf 15101272265) (lf 15101272265)) (node (lf 1085497268139327664) (lf 78074720927756) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 10000343173) (lf 17114833147) (lf 90169885884436) (lf 10000343173)) (node (lf 6912663591) (lf 1144030866671910996) (lf 6912663591) (lf 6912663591)) (node (lf 3837319128084159954952) (lf 7822338308443889827870) (lf 3837319128084159954952) (lf 3837319128084159954952)) (node (lf 1925315) (lf 9298239993616737894484) (lf 1925315) (lf 1925315))) (node (node (lf 80999653353768227677749252) (lf 3162407) (lf 104465551327282) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 9297933711458680799248) (lf 97318390292645) (lf 97318390292645)) (node (lf 4058707078016750108686) (lf 9150666016837537234984) (lf 4058707078016750108686) (lf 4058707078016750108686)) (node (lf 136905372803241) (lf 950357388916310052) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 97317584773261) (lf 107214463729692) (lf 855777398829170726) (lf 97317584773261)) (node (lf 131953275011216) (lf 1008893184392282140) (lf 131953275011216) (lf 131953275011216)) (node (lf 1744981) (lf 8855337974269622157364) (lf 1744981) (lf 1744981)) (node (lf 7584211023) (lf 16376291444) (lf 7584211023) (lf 7584211023))) (node (node (lf 1777825) (lf 954870335466537012) (lf 134152230699056) (lf 1777825)) (node (lf 1482921) (lf 1117005965339246620) (lf 1482921) (lf 1482921)) (node (lf 2056413) (lf 8265060189303468556360) (lf 2056413) (lf 2056413)) (node (lf 68727329300565) (lf 855774098549407756) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 13355786375) (lf 1139548161054703804) (lf 1098981673104474132) (lf 13355786375)) (node (lf 26940786647049) (lf 1117024662070427760) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769540) (lf 9371900839435329765406) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6778560549) (lf 950340894362599432) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828891648401546) (lf 3228003) (lf 13959954512) (lf 918828891648401546)) (node (lf 103915460010125) (lf 8855256889685120040976) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412361) (lf 8264961094718503436332) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040960235) (lf 1062965521677123622) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013707411) (lf 136350381572124) (lf 12617826342) (lf 12013707411)) (node (lf 1482805) (lf 810742494416699420) (lf 1482805) (lf 1482805)) (node (lf 974937) (lf 9298113875234985246772) (lf 974937) (lf 974937)) (node (lf 1144046262788341966) (lf 1062937482117349384) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 50579481198604) (lf 1008906378532118582) (lf 129755124301932) (lf 50579481198604)) (node (lf 138551150149804) (lf 1144050653250650140) (lf 138551150149804) (lf 138551150149804)) (node (lf 6510321693) (lf 9150593976835685220424) (lf 6510321693) (lf 6510321693)) (node (lf 136905641074869) (lf 12751831052) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 92918464454791) (lf 1148553160883421374) (lf 104464611803172) (lf 92918464454791)) (node (lf 11879653541) (lf 1008885487810871312) (lf 11879653541) (lf 11879653541)) (node (lf 59928551710733) (lf 9150359772062875484200) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040927463) (lf 14966423564) (lf 16040927463) (lf 16040927463))) (node (node (lf 711647915559436422) (lf 3252619) (lf 93469494558756) (lf 711647915559436422)) (node (lf 2886000655) (lf 9150503874056812068880) (lf 2886000655) (lf 2886000655)) (node (lf 101553901283135817486237712) (lf 9298077842039919706156) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 68726792233005) (lf 14161428530) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12147925125) (lf 954870333990141982) (lf 8707655929791062081578) (lf 12147925125)) (node (lf 12685058213) (lf 1008905279020367900) (lf 12685058213) (lf 12685058213)) (node (lf 1827015) (lf 9150485880549023481910) (lf 1827015) (lf 1827015)) (node (lf 508967238012370992) (lf 855780695350837256) (lf 508967238012370992) (lf 508967238012370992))) (node (node (lf 10805829777) (lf 954875282128011340) (lf 15973466222) (lf 10805829777)) (node (lf 97926681115943859833552900) (lf 8264916051025648255006) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1040479) (lf 9150539935839179931724) (lf 1040479) (lf 1040479)) (node (lf 8523800631) (lf 6494019603950962294798) (lf 8523800631) (lf 8523800631)))))))
set_option maxRecDepth 524288 in
private def p38493 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c649ab53a198ea31fc9cfc5fb273b164c9cdc5df0c214e660c18554a72f16549cac69d103d18362c884f70c194e4e07d925ca7231a1436444d18a2613429c7c5ef0a3618629c6c6b50c924e2e386884310b94e263338230a70f164427c860ea70b17d42aa534da69a07929c1c5ff0e7a07942b5886ea5cf14dc97353818bde147430d537f8df2487a9bec807100619229bdc83126694de641c9334a6ef07942d78610a6eb0d1c925537386c642229b8c75109954dbe262875aa6db211c4228648a6d714ec42287aaa3530c0c8d4536981f613329b3c5370be615529b2c5370aa94d8e2008550a6c30644995535f815a05329aac5370aa131d65a4935518ea2f8a9aec6df0f024bf263ad23b18e94d6e0af8354a6ab0f0c9aa81ff07ae43429acc1c903b14d5e1ee90d0a6ab0ce4551831923564d4e1e183d6a6a317c4430531f8d6a4c7a964c67f0cc24b229a7c60101ce07a29a6c5610c214d2e0ba81b520c11f761a391c68f9b1f343ee8648a687201430387c90faa20fc9a153498a6a152a9a3c83710994d161a391c0a68721e49a0c7490e9a192299fc5ff0c214cf60d181f698eb0ef463a533b8bd64c52999c60326654ce60e780f303e94cde2fb871f10c54cd62ff87ff10d54cce2cd85ed0c394cc639e886ca65f0d1c1e753238c064c8a996c41f08cd4cae30081cb03c94c9e29a9326a6530f743ec83d6a64f162c2a5532582ea0762991c5a126314c8633f8878a63f201430386ad0c92211c3a48878a63b1eb4426531b8f921f5432453198be2187298bc607100a21ea98ac83110991cde3018736a627073c0fb421f8076087a988c5f30802154a987c09f250d4c36347868d0b0d4c2e3758758a5cb204443d52c784261a3c96352638426498c1d585870d1e4b92931c21304920f1c4039262a613190431a805d04954c1e02280e0a60b027c06c53038cde153c3f953018cc21b1a97fc66524e21b2a97ec6610e614bee09480d885471b9404f82d105454be605385d481c719a443040df81be002c07152f78b4a161a97ac6e5053d4bce3c786610d0a09dc36352f18cde1faa977c6df05dd4bb6342827725592f962b9857517c94bae33f8758a5d307bc1f148b9915a23dc45c52e78bda1552972c06704954b8e05182a0a5c30fb424383fe91a3236c46852df917e22ca96ec493094a175296dc6d90e114b663408648a5af0b0c15152cf8eca4b3a96ac42300494b4e04b80c6a5a30fb42a283fca59f1b4c38152cd812a043c05f52cb8b32161a964c7810d914b1e033824ca4c71a3c2c348fd809a498a449c89311f9239647f88e4a58b1b7c39748a192062282961c63d0eb1220e4418006910b221400352c18cda1cba95fc76d0d4d4af637685d4a57723fc477441787e2128c20b52b987da196c2a283fe91f708440258389046d22ae45588ff1145230648088c0911f173c2564867911e23ea42fc85f0b7e219a95bc3f1082d4ad60338586a56719fc36452b18cfe1b1a47cc3ed07fe1f14467c8cf11ee23e2957c211008e0b7c11752ad80c2092a955c2470492004c31a82a4a50b084494248f3912623ca45fc901117d4aa6108804f0ce608d2953c8eb0e094a961f9806309921a2421552a3842219c43d28237001a0d62258c26b04224a8c119862b0c5a12c2951c0090016092c31a82a0a5431b94150529f87e2013c3398412a53b0fc40278673082922be0bb888f911e22ba94dc5f3094d12c61258013054112ae25885bd09554a663849297818e4a5647888a591b62292949c8a3252323fc466528f8422013c3398232a51b23bc45bc8ff116d4a2e32c803704454a2637780a90545237e3d2835a9113222446f8628a50f1bac150528586aa0d5c006862f046d1cde2f685970c351cce399862d0e6d041e335885c820b0414009810695d32ba4943928509da135c5844ae9a5124a1457784db15d14a269448dc109ba3732944c4f509d236ea943c4fb09de138c6f9528595ee2bf42708ae6a50731fc3508cf09ef702a42ea4f499efe3dec17a8f48a503028c37282a4a4ff1a2c36f8760a4fb1fdc40f4be58c06185c43c85cf09951b3e3678be5186e1a7c61a527b8c06167c291861a97d7302c60b869d18291b3e3678bed0d3a2faa367c6a10d4631a2366c6cf0c561b3293cc6030a6e165c2c34f6984b6094c7b452778c06168430e52758c06140c23884cca4b7181492d5273813e0b0c06c527188a2110c2c3526f8dd61d6a936c8770eb949ae37682a0a4d349843ab5267a48607f4932c1cf004911a62108423049d118e234857308c5498e1f8854f0cde105a930c6e90dce175292fc46d091549662cf86030a1249642de86188acb15ac2b2886aa4bb181420f84710a02133292dc41f09a1496620f86030a12133292bc5ed0be2317292ac6030a2a17bc30c52538b4e14dc20085f30aa6060c6678d531ace1cac280925188e2129a3afc6eb05491d763af86350eb9493e40883e8a49b18040e581e6a49707241e752498dde1752923c0a70545491636c8702a48706740e681fca483198c362523f8e261c94324523d865e13d405b8120a47718040e3922aa4731c543938648a46f0d1c1cc52358b0215d4919c08f08c948c61a3836ca45f070c04483c6a45b17ec2c585d90c2148ae0c881e4a453027405085d4a44f057c1ac52258412087a911c04501b5) (ReplayFast.packedGroup 6 0x2b062d385890b464e9c4d84ab3907e4e7c9ce8cf093672b041948d01158126c6a258cec84d309a455989b1136607248b58bff107e181c778942c936720fc2fd939f285e0724a2449b184d22acc41f86071546065c9fc92e5136234644d589af19be07243fc823b072e0d1c66793991a1a17949ac81db02d202b49e78ab9067202dca0a8cf8936309a455981970c0e177c9cf89b3136207249ac81db02d202b49e78abd067202dc67e94158bee1c7c28b879b0f3e12b425587490e9a1adc2e493b125fd4f3e0cb81ff0116070a559cab322d717c49d54ab39566342e68c8d2719d720e49d3855f03092ace9cf944d1a3909a6a228d0b0c0e09a467685f1263218649fc81c9040a143c5fb8ab319d645a6300941484d3342c3038aa304d217c498c861927f2081428793fd0c02071ca0b81c70c0245a4408922b19b64fb45585169907e181c43d88790f060f8c8b2c86320870ed41eb42699a1620fc3039445039209a45ff8ef110f220449b08cde9de318043a894311a0509a65518d190d4620fc9728cdf1de215ec2c0880f062a08ec134806f1572509c82191691a06135c67c5043907e4b94551860703fe410c18a91649de320fc9728cdf032e26ac3038aa310f21d343a882491a060c5411d944f28a207fc77884e3157145a641f9432a2cb337c0cb89af13562a8c124823b22ca07d40e681cf279d459609b81312292070c8adc38107ad410e66f89ab1546092411d916922b61b2c332866307ae0e042ab916522d6410c2a28d0ca89f511c681883f25ca337c4d789ab0c0e2a8c43c874d049208eca2794511de2135c67c94558e3e4cdc42e83d728a71f443f19340a8a31e1c3c5914e9de33bc43c49168a89f16ec2e0858703ea018c2154d0ba88a342c6788cf5289b17fca264d0b95460724a2586030be218649fc85270a1e4ff430094170c02342ca26c8392785342e56093ed1a15512e68c8d1d0d46165493e54478c064c629cec5fb273a0724a2588110bf6338ca23922b1805511e2ef85fb270e511ca138abca897181c43c8751288d512660194311a0d511e2c885df0bf64e7430784df1a0d5116a21939f19e1510e2c893a6a29b20e4a204ef19de245349638586a88317fc998543f8bbe072499fd33f287b1584435543b8b52181c41f8805268621e4416878107860f5c42f543990724dd2a1bc1cd24c950d60ff81970c1203ec0fd83bd07c94e8e3018203274550ce2fb871f266e21741c183d6a86303c40f3542f8c0e1d44a16c87910fa20441f153698c12107c2869368a8571fe440f53cfa76a070c03493cf078d50a62ce9398a5cb18241f092e4a84f18243a880fb10f21604268542590720612a11c0d30049152629a8548a84302dc0ed45518aa24d8c20287309a0333d4680806f0245079630081e50ad6207aa0fcaa31a3e0cac941833b216933be55193fb0d9a506c6778abb0d4601bca0ec1bb1f01506e34f91b8a8331a7c3518ceea82f2af4683941581d2079a21ec41b0879504e102927aa823166c9c2540f82ea4d22a06c36503b1502e461888d800e236c446540981ce2af29ccc7e527314a1e10a9286a80f198432445558a6e17d42aa4d01958202dc6805405956202dc66c54038386066c1e35371883e4dc2a00c58303854ffe0da9052a7fb300c3018aa30b46187430c820515160ca49fe8c0106861a7c8dc86cd24aa2fe406f80b71fa54ff69d5850f17ee4fb45fd4f7780c6040a7b5cf971ed6095c7bb53fb86560ca455d52a1842a4a829fcc5f1277b180c10093bca7ef1cf43bf53f5900a4d0c9f9c82d26d64c7a9edc5b50b5a07629ecccdf13564f649ed53858a6e4e129f8c5610abe0e6a2a5c5350b1e05d43de85e50a954d8e29b9362a7df02dc26e8120a62314dc98853ed8d461654037841b09c610f2201c40309554fae2fb871f10b94fa640386ad10594f9e8d8910506c6466a8a8c587105a1af42154ffba27a3fec1819150a7cb17dc42e53e3867642ea9f0c4050aa14f6e5518ab906520ce49ed53858fae4e129efcf7f2296095488253dd8c2648b49c384d509fa139c2798d1119e2347c6838cfd0bea100438f9250a7b708ec8a553998a6e17d49cc53d980c2091a9ebc23b07354f56285925aa3e718040f24c778a6e4e6263ac7650ed647ca5f1c7f7169320c40c24aa39692072463a8c77040208145f18aa327a7180407381e690d717fc0f241858bfe21aa0bec18502fa009263fc7b9276531ee23885d498f305ec0124c7598ea31fc63c8c7aa7a31f3c32453cf82fe00929e6c5fb106221aa9e5c1750bca1ef49a453c9906e4f1e3dc884ca737181c9cd53c582d207629e1c7f710d54f0630193bca77f131408253bd8b4618729ddc16926b14cf62e085b926794ee63db9346a76f180c9d153b5810601f401253b38bba21329d8c80b101e19222aac59d0aa94eae30185210b3e18629d0c71f0a3e12b29cdc83f10f532063f285f510c131e69cf8b4898ef2d249d08be318ee4eac2c48601273531de5a48c8118f6180c98c861d18ee17bc5518c79275f037c9d6c0b71f6d4ea6300922a99032d243008c75273a31fa63ec7f9246d31de640860318ea31fc30e86210bde149c2918c790e6631f43668c770df21a7490b53a196924e849d493ab8b4631ea9d4c589274f177c9d2c5fb0c214e8e293861ea7432d2430493a118f6)) (q (ReplayFast.packedGroup 6 0x193496748f5842a4bd2476c21525ad23a632b92e091c309647b448dd84124a2a0f3c60103cd18562fd8614869f083c1a743fb87da0fea1fec3ed07f90ffe1f683fe843b082410e42238412088a25cc5fd0971151e29a85468a9b14d42a646138bf6184a0f1c60103c507a630081e890db17fc43648718bfe21c225fc5fd097d12f62fe84bc896f17f425b44bb8bfa12ea110c2090441086e104821a910f23fc443489991fe2262442c9031109232e48188ca916b240c45a48c7920623b2237c8c708dd236e46388e891a7231c46948d991b6236244dc8db113522b647b88ac8c53240431448839202220a46ac90111e918a646e862891232384314446f91aa11ba003c891000d222e4458006910f221c003424184160902306c5fb0c19183e2fd860ea85b0dd43d2816307420d629b1c5990be64d8aa0fc19703ed21be2ff886ea70b17d49c253218c0e4c829c0c60327014f3e2d393cea6271824989535b842e4d6a98cc60726314ae601c92b8a5c7085497152ad84264ab2987c215261d4a0610a928091bf085c46f52a386fa4a8a234c21308d1505e345926ea4d70854935475f842a1d7a11bc211046d08d61088234881f0fc4207441587e210523d5c53b0f55491e10a924682cf14f40b34231842208c2119c211046508be108822e849b084c126424f8426093a14ec2150539187e301861e8c3b180c30e461b8c06186a30cc6030c31092e109824a8493084c12442478426091a2acc5370ab1154e29b85528aaf14dc2ab447b87ea11ea208c3f10821505604e922288270fc420944cd8c0a1332310c6030c4110ae1f9842a854b0854152429f842a0a7a150c2150541133e30284ce8997181426544d38c0a134a440c607110121e6303887890fb181c43e435b842e0d6a1aec21706b90d6610b835886ab085c1aa4357842e0d5a913c217244d07ee30481fa83eb18240fa41f78c1207da0fcc60903f121ee303887a90ff181c43f522b8b3e48aa98bc83f262d4dae405936a8547085415152ed84264bb2944c215251112c615f84b0a4ab167c92a52438c12490aa07c195038507f630481fca81310842c353fd89e21be490853e1883e143423353dd8df2439a9ecc47109594f0e2d2939d8d7a20b29ccd32900494e3e1f0933ca71318dc36353858a6e1f849f05321901e4c829a9c7e10f9e4d0299cc83f25c91c3638693b0a663181420f8586a653182499c52bb88d602b42564d238f82348a915c6030bde145430d51498c0616942908620a08717ac9a34f498e0a233695d88cc9de317ac9ac4cef8f8233ba691c5eb1099345e301938e9a2b199c3644d0b8476457a683c6f923d533c607980f7004933be2f5940e99c31fe440e4c078fee1ee440e46118c0e207c3bf87f50e7221e2134c269154618442c485a90b4616749d38d191a2e343434f93cb2856333c1da8cde958313dc3bf49a784224e22308c2690c220cec5519353134e0cac8d549a7954609a44d3861126a6181c19d8315215e0cec7768aa3077a06bc67083c324c608ec8a44611839209a44d386110c0e2a8c6038ac10be24c64100820527fa18040f3932b0ac25024676c69f03c92b06551832b1a321a7c68c8cf517fe33b41a18ac107c2410c8d14ced83fe2b041f083b519cf0f5c8634c0784d2269c30886071546347c68b85f126320804102861927fa4fec1a18abb09aa33bc92a850919f6341405b80e902412b0668c8cdf078e50ac9cc858f1a1918462ef85fb273e347c9ee8abd26b21834308816919e215849e7932b180526c60b49364934f2a8c4d38ac10b52168c2d389b09583269c67381c919da34749fc8c070c022b02676caa304d2269c6738ced288e4fe410293fb06860ef41f38ef099db20e42ff93311a2d339e0e489a704d22a8c6738ced1a4e348c68e869f288e08046038cf5a3e615840f24ced8bfe20e4a268ced1a3e180c2f881850ad647cc601886d04021cec30d85091a0d339e55186cd1362342c6938d2319ea1a7c2ca942b103e339c2b5932b180e080482190c89a171b3441c944d030a15ac8f98c030402507a676c5ff2786346266ac6a3103d269e4d385a919d64e7c6934ab38b164e9a421c843108219224d9c507094d269e2ef860b273e342c6759359245a05a4559426984d216a41348aa31366335435e916b100a20b43eb87d926521eb441f9317077a0f8c68a883f100a181c43c85df19da0fcca1d89a71346162ca074cd5954609a466a89b29a2b26ac4d7943a99ab20fc402860710f24c5c9a98cd519da340e1de83e299db065c2c385bb10c61e1418a8eec99ab20fc402860710f21d443a683f30856005ca1d49b3936645ac13483c3077a335468e8ccf2872337a66ac3c30bbe33ac66a935902d205d4559d3851a2926ce5518ab319da347430185f10c321354293851b136533b61348ab319da2a8c1f483bd1a06180c2f886190a4e0c5419c8ef1a6a6468a681cbff19be1ffc67ec19127ad33b61348ab303924fe467693f910722a8c1e8829519fa2ae403783bd06722a8c18a83e527b242c40dd8f4899fb50d46818d1d0e8a0ef468e85ff19be1ffc4384ac1877a48ac6734ab3a88633ac67a426984d2169c551826915822acc67e4d018bfa50c267ec83f0aea15c443c87510e72168c67689ab135e340c2fe841b19fa33e426b846d096d33f641f85f728a9) (q (ReplayFast.packedGroup 6 0xa5c89f5485a4525212083c5f50fc2041c9aa507586c641d2aebc2972159575694486eb248f491c2ea55d38dd60a7a876c25d21d9574611d9090ab9f2e0c1a38b94ab9b0a0411755cb9aca0d1c6d455c98036061aae3c66d046101160228186ab8b003c00893b0a95b1a2ca5641dfaa9a48920eac1d50b5e077aae1c297231557062fa87190fc22172adfc87d10fe203c9b655bd8bb6183aaddc5db09e2183aadcc0492b6f026c06d55b58f5a4d8aad9c79f098a1e5aad8c04b0ab156be025804f0aa556b631c863f0eb556ae316875a8e1b218c3868860ab53145c38f879eab4f177430755a58b6212daad1c6690fd5568691c88628f4f0d5c3d487a710f5567e3f5866f0aa5567629286c108cd566e986824ea00f03ac80341a1a48606840fe92670ba2109c26641a18b060684266847900494c462cc9310ab3316642335597808a01242a948718e8a21c2a22d5832b2d1c3641f870d28894af615092892579565e67881f9ab0607ec0fc81a124c956569d8887e810b021403f8024aa5b011ca9655938136040aac8d44f0525563e3178356ab1b1aa4ac5c8db117956262e784a6ab0f028c3af40f9884e03e426655858c7a1fbaaa4c08d2a914f363ff93ccab0707340ce81f6ab031f04945557fa9ca0feaa2fc1cd28bd55f62fb872b10c555ee39584aeaaf31aa403a95779136239aabac1cd0ba955ce262852eaae31364ab7c46d097555b6174956b85e2027c15255698e42218aab3c5e9284151a60d09468aab717bcaad55658ff21fdc5cc55638e7e38827f8c5ef1fe155862cf85230c41557e6b7869d1a895576379884eaab7147430f55598df220dc427520b87f21edc905555787f2436aaaac19118f9554e31e8730aaa317749e4554fa42a474c1b1912eaa9b22dc451554b8dfe213aaa4c6c10a4a118aaa3c72105e15506aa095492a8e45eaaa4c2a9056a3f22aa3c2af1f9d5506881954121f5551615482b7230d550e15891a6aa830aac7de553f809654f63388236a7ef1a749fb553b868e42faa9cc5ad274954de22b84470b0d54d634186810b0d54ce1a38adcaa6347bca97d1c706c6447aa92d525219d54b633682e3046d0fae304860707d554ae2ec9348aa53002c1505525aa4a42f2a93c50f0c3d54961b1907c9fe3146c30f4f9d839217ac0ed4f479f3a3d1c08c8ff0aa47107c2858466aa4313f4309551f8bbe52eaa8ec19125c1546e46288f30e0954660e481daa4a31c7c928551783224d3aa8ac5f70e3e129aa89c7b7103954462d286bd08bd543e073924caa1b028c012550b9062348a314c62911914b0637292c0aa1316f430c55078a0a133aa82c3f50ba9540e07584bcaa03176430754ff8ea2132aa7ec67f26d953ee9b68878a9f3072c99f54f78cda53d60238236a9e71fdc40e54f18d661aec32454ef8cd253b636f8648a9d7224446883faa9d34a4c1fd54e78df22d92a72c8d31179538e8da854520a553863aa87530c91537e9b2935510ba0604a6ec66b0825536e43c8739097903f60e780fd03e95366236841b0e7612daa6bc1c723e55356215858690d7064443554d381d251baa68c5e124bd528e02d8102a85f528c0f14fe587f21a747f0942f1fc9533e2f685a3036a4d92a66c6370fd5532e337840ea99320fc2fa859d26ca4d4c43c85850e1a070c148828b0f2d531e23a84aea98b1c7c38c8412a987026c06c54c18d064902a5fc41f099552f61e28268a977071c0ec470d8e321c32a5cc46d0b6d52de2ba8585038552d62e884aca96719bc20a54b1883650eaa57c4150cd612b2a56c061049d52ae351942aa95311ac07584b8a4a3141492852a78c524a9a36bc6d70b6d529e41f94a5900a21e286ec6090b0215e444081eb0ba9001e14d846f000d424e33992b6a103437484982572101528e2b484b8a943107c297549f8dbe1cc29c6c597271952762cf85210c41526e1fb87ad26a952661f081f6a92f03a492654958092104aa49c3f702d2154aa48c5cf095d090e12188130d21523e40883e1110121ae0e5886aa91b210c2ea548b8ad62072a44c043007a12aaa43c5f10c31122e2d9848aa90b011406c4353901a0d4c3d554838b6a0612a40c7ad26c951fe324947d88ee1d2c26548c78da619343548705118e238aa3dc0a3250d51e63fb8184a8ef1d1443749b18f5a26c2263d261098e11eaa3ad3e910862182a39c475095151c63fb93cca8df106c25c546d808610420d2c09b01c1067e0d2819ea8d7168430c5469833a0092a33d3db1099519633784128fe71cfc25e47ed8fe618bc3f654638b421882a30c5b30971517e0ce8166a8bb1a2c127545b907e21f2a2cc88d1121515e3328412a8ab027c07054518bda165c30c48a9910622a2a27c04f0ce608daa25c751289320fc43c5445a6a621e2a1dc46d096d122624485b1109d50d60268412a84f509c061543388e21332a18c73d10dd50be332840ea84f221c451541b9176229406453fb883e117a9c6c5ed0c3900fe01f80430aa54e1e02f8586a6ef10249aa53718e7e1df20cfc19f00494d3626d86f909114c9e356938c8aa314dc2a852f5a84e50ba970c5fb26ed4b5e2fd934c91f3196c47c52678c12499a967c32b28354aae3ff93d6a51717649934f698a164dc218fc31f27f5134630284d0920717ec9c3421f8cbe087a480c21325e923fe10a92aa91ef) (ReplayFast.packedGroup 6 0x32c0688024a81f16740bd940eaddf135c2758bbaaddb4c043309670a0cb4724832836523f15bae2138528add315d42c28811245d5b9e31686350d955b960ca8166adc706640344d3f87f21a8c9024d399a7e1cec69c56e19f2647ec131912aa80315cca0056bd81165af4b5656df88ce118433292b6adbb016c01e8090adb7169c0e1808f078d2c1e27a84f109b62c1ab6cc5350bc216dab6bc94f12a2009203dc9431282009203cc73b0efd000603c800100f5206e40d855f10415b563dc9314932326444c98024ada716542f083f90f7a151ab68c81110160d62b67c5e12d9b1edc98a56cb8b3e142430d56c98a22186c2b98577099a17440fa421d84c20872b17c2bb2c5d4e562f39558a04f16449ca4cad8dca409a655ccad195537366dd8dccac371394b0d56c78ffe50c2aa1c2a92a8511be1f7846ead7f181cb5f55ed8cfe57b2aefc5ef2bbd5876032961cabf7027cafd55cd80825732b62c0a3053952660d194989ed3181c7b4421f8412087a480c2c512015b0e16288f491d300d447456938b2e5a4aa9fc38f2a7d51ae2f8946aa70b16649c256c1a4f2514426192a50d1214843ad4cef8b1e33baad2c73b2b4a21b2965c80f10164db49a0887c898f14dc96540a58baa0294263405f80be1114215534d88da179c9a656bf8a720fcc2d488050b0d43ce1f883f30c7218c42cc90f2ad771f6442f49bfad7626fc3db89cead7b18e431886cb1ec61b1ab5dc7bd0f7228eab5cc51f09515ade2cb85ed26a95ad61f883f50bde147425356b387e20fcc31c86310b3e148c879c45f08c202343634f818f6e486a7b5cf811ed6097413190f2ad6317bc30e56af87e2190c318859d0aa64d540c187eaabd71764b06516f8bba44c62c9860ea1e30a041194f978ba6218a7c0cf9722de09548984f75abd629127b1c52529fd23867b18f8111c243c412f8f74ad5b0fc41f985a708c95aae0c296a98ad647caa8ac51f2a295a9e303853907e65a6e408969aad4b1414a8a49fd89aa5444a8a89ef93fa136427589ee93fb27f426f89ecaa2b0fc41fa9514a9ff0fc41f9808b0b4e11828a7c51307ea0fcca7f51078e420f5442f4f819ec63e048838255229d54461f883f32a215a8e28f80d8ad430a0cb42569f8b36154ab4ec5a90a720fcc404969b8336161a813c2c50e61408e813836320455a6650989fb07f228fa476c09f11d903d607a847909995a5eb0c872d0dc221e29fdc50b27f55a563498796ad2717b42a943cd816a02dc5fc43cb879a16d41e548518cfe1b9c324484b909616b442856918b464c62b47c0f101ce2ad220bc0490cd6105ab46c31115455a2e303860907d23c7ab44c00f01c1579602395e4ad0f027c14e56858cce5a0e0238232ad0304cc082567f8d0a0922b3ec685074a0922b3dc2bb1e7159e633382892cef0104119566784fa599ab3ac8bb113601c2b39c89b117559c631a8730acdf0efc134566d88b60242b35d653044559a63d0815b069d599e342805d049959963458248acc7018412356618da61c12b2fc05d0495597602e8246acb70174342824aacb317142dc9568995b18143038cacacaf03c46544cab8c0a181c6618745195532b639f8cacacab01540384eafaca23aba656c73d1959594eaa680beaca3180c3048206ac9f229405f564d8bba4cfab25c055021a01c2b24c2752c8f0174b22c68b0495590e02b8240ac8310d4354558d8c0a181c3ae421d8ca61db433c958d043958fe3b6963d8cf21aa238bc7170c9158ee30286070dd658ea2d5c6130c2a16ac2ae84b8aa03162ca80563b8d161d82b1cc68b25590e5e019821a872b0e5c2b58394ac6f00d41fd9293018158d60169224ac67019c03084ccac631b9416292e2ac5f1964b14962da51a1c12b15c6790ca65634b14536f8dbe1a2c3c1936eac5300cc9125627889e4a7a313c68b07e2085494388430016029c05495f30ba9188e31186270e095896469889cac47168c9c0c205270158863a2886cac3f28044ff8024ac3b161443c887b0d160ebc12755b7807a0494adb4dcd9b9a370426f8df29b7713c46dd561b89b613846df4dbb89ca13dc6dd4dcd89b213ac6e656198dbe1cb2b0bc1310a6558562cd85f50fae4d52b09c74f084a132a38dc5f308e2141438d8409094d52362fb948cac23115433280430829583e3308669105958362c8960b89be183ab04c5912b4d581e2c88614ac0b167404181810385580e7e791030576469aab5d56b053d5806021866508aa104aaffc6e50cda0b2c39855fd8d3e1a7464c55fb8592011c07055f992ba1a744a255f78596571aafac6a3154557ce2fa85f7256d57c6335866f10bd375664b869f1ba93dbe5d1869f169d3d965ac869d169d3d8e7b2826104b609947b14f659eca098c12b8f6ea1db57c48d54f65a1da3d92af8d11f056a3f6aaf7c671070e1fbaa0cc00d01b54a0e3a8852b0f3d42567ae909504aa420a68fcaa328324a0c68f4f87a22e3dc67c3826304ae3dc27c3d15504aa3e1aaedd5ef2bb63f241588fbcabb70accaed55ef9fb2446c1579186abdb1e0498055eb949a1a744f955e98cda571411955e7808257963368232abc75784af189f509e227b2af1c4f709d62822af0ca4513e6138450c5405a80a2d82091c0b702452a9611d8aa4abbf140c30c55dd8ce208c2aedc2bb21f55766023822ea27f)))) (q (q (ReplayFast.packedGroup 6 0xcc485d581f907e4faac0ec5bf10f5606e391833505e16066a078024b02f1ee4670581589c25c1aa19c5072865604e2928466b023016c01255138b1e544ac07c7b72f695efe3db8ce0a9571654a5555398a3e055aa3ccbcb174e0fe45da4c91aa7251e20acd7c5077e5dcc0e597bf02b233d49d48c910d3e1a8c6d8949d1b0152bea5784a8b01b0c6418d8b24b0171eb4349881ab013147439b58078bd202f40ed57bfaf7e5dcc0ac8dab247605645e957bfaee6164c9d3936102b22e5a457c3e921ad22ae45580c286bb147c2554159af8a0d7c1ae81c72fb605642f581db006248ecbdf934711861edc457435daee65fb41ae8b912df22f14be2835d2fda5dcc1df859d0a6e5a2c5ab8b912e8e601611d9098affb4a5438257f782b65fda34bc69728b15fe62048558af7f071c41b97db02b217ac9a387af069e0f3a0acc159265540a61f190d69eb311c428384ac8cdf194c111435dafea0d742d186210a360d742d197c5076a1884287852703964d8433797be86bb5fd4bfc85a32f8a0ed41ae8f590bde186c28181cb26c22e348b48a749eb35f14bfc83b51eb25f14bfc83b503964d845c7866f8b4617b40c1969326ca19bcba181c3031247ca1aed62306ba3d6639b902886bb4d842919623102e0d747ac85e71b095fe6bff97f90b465f141da97c30c425fe491d97c50a1e5ff4bdf58018b465f0abfcc5eb2f8a5fe49dc85a30bde186c28196232476071c1da980103064d9cc01c7ad2085600656d91691b215feebfd9366aff35fe4bffc7b720855fe691d81c72f8a5dccbfc97fd1b0a5fbc56d57fd8bd6168c2f6818326ca5fee3d69346aff317ac91d8f590e6e36149ca8d9e9eb3205c291835d1b0a55646cf435d8b460d7c2f68183077e5d149b286cd001a00fcad787d306ba0e0c7ac5773876a5f12b7dc5ef0a36186ab7cc7b70b1e338218fc31f2df65be45555029971e2eb45e381910bce1be4bb94f59a17a3d64814907d2192056c015865304c605dc45c8220afef22bc46157f58bc64ee2bf9c0b503b55fc60468156880f565c06d4051880e00fcacb95af00a12f965f287510a1e16f42df84cb0b0221e2bf7c5eb284152c626b94b0afdb164cbec57db838e5f6abf5c6a310355fa624785d4afcf11c4b9057e581aa055abf1c31b06322b3abf0c5030c355f7e14292aeafbb026c0ab57db8bd60762becc5dd27495f5e2c9881cafab1754930847aafa717bc9e057058f72522cb8285af23e5522e2b0948aafa316dcbe7c47f109d4bc62a992f126c912262f38488af9b14943cf57cba1763d8412f9088af931a742ca88210ace4e5abe3c1c727a55f161ed90d0af3f163c3de979eaf87149c31057c18b265472bdfcd91292e2b6a03cc32b00f1325e34e8c96af6b17841fc97b4af2311b4bc857bd9fa63e0c0869008af771fdca418561103950264099408af7338eca148d68af6f0b24b9357b58b2a151abd9c0f11aa55ec607884b8af5f20fcbd6c3e310f55eae96a8464aa97179caa557a987ce5e9e8e6906906c244aa3aac7550ea65e963f187d10c915e8e0e597a1af3e15848f9579f8396522c8f9579d8a1e5142bcdc0f129b55e662cf85090c315e2e94f978b08255e5e34f881aaf2b1bbc23d5793852a0f42bc8c4dd09715e3e27794d388da534abc6c62b0eb54b9e2cb92e6a5ab0fcc96a578b8cd60ba2bc4c1692d25184634e8610aa4f19ac330845ea937228444b48219042526c21b4be58ea2143ca938be50c315e1e9a08878af0b204443c578387ee1eb4b5b57818d821e62bbfc5110e6d5df633086c4aef71a7c67a577988da5b62bbbc315063632dabbac7b710995dce8f985b5109d50ee26d943aae37179cb8d57718fc24d92bb7c69d09da1dfaab4c83f2ad15db607881e2aed7023423357218ea25c82bb4c6330c8a1faabb3c157098a0532bb2c62d0e3a0a94175576382120532bb0c0472e45533631594ccaebf4c34126575d8c6218e4363575b8c72190c40a96eeaeb318c431c86c4aeaf18cc31d86c6aeab0a04b41575380b603faba8ced31d420d847805093809e424aba7c78310f15d361c2974b809608d2ba4c42700490f4e106820f07a5057e0af835aae8f091c124806526195d162cb92e728ca5a4aba1c44f007e104a0cfc19f0b0d5d0605482a48847108c26355538c5e554ab9fc211042a0b9ab9ed5551b59325e34f8c96a8af1134a2b57318cda08d2ad1d7312b455a0e33882d52d055cee1d6835cae730b5c399573785865c9ab9ac66f00924adab99c81110fd15c62b885d4ae6318bc31e872cae5f163c2ca8dd2ae5b11b4b95c0eb097556f626c95bcae5319b411b5727813e0372b92c6f305d95c8e3388234ae43144c267571f8c0a107c263571dad0e4602b89c5930bb65c4ab8dc8372a954a0e9418796a9431194a50846281eb107c07a571980ba0242b8bc4cf09a6107c299571580ba093ab89c4eb0c1d56163169584ae2313ac577570f852e0f422a8c5990aa15c362da81e6ae1700fc0e1570986365c1e39f877eae0b47cc2da93c6ae071fdca18556f89ea1cfcab757018012002c07f56ff8b3e142499656fda906158493e4cf5839633d2b7dc31f064a2a8ab7cc32b064e2a8ab7bc35b0761520e3fb948323e55bd637c884aade71ac435c936caddf0fcc29c85869edf5bbc26c8b9c9ecb3dbc3518f64ade3) (ReplayFast.packedGroup 6 0x62de04a80c2ac0762dcb0182b51fb162de15d82b71f9d3ef688d8fbd2c0562d698694d4a6a320fc9a858b38ffe0e6a376c6ed053d5aee1ea96bab163176c2798612b15f17f42ed94b8ae5711b426e972ab15b17d441f885cb15714dc29d87f0b1530f94c5056ff811e5bfa440c8111101629e402927728c616fc3c58878ad9303ecb6482030b7a170426698a58b0607d2c51c1e903ce15a42d984be83c703a40e381e2b143065c10081fab1370e94c4d589f80521934243989d88660feac4dc26d048d62661aa8357002a18dc12758978a4e518ac4ac6e525c5624e1f19316b1234d0cc0f543d839650f430a588f8bba184ac2bc017003a03fa9bbc7db0b364ddab64c2032d915d062c59856ae5f164cb9756dd824a5b72b1dc6ef2e8145469f49150a9b3136ca6c54df8bea537a313d63b0c4d54ae2c7952aa4bf135c92f588d8f3a125c3cb588b88e61bc2c44c7d726c5621e0e5970d90725aaa2b2c56501ce5c32c38c613245a61c2c42c4e728c1620e27c9606ad531c8c28b84aca69f21b443785b52d5115962b2934e9f7b0ae47de58818222184abfcd53d2ff208dac3fc3f507e212bac3ec831109d61ee29e853b06b1100e28c8402ab4b21bc2b395a4b0f3166c9b358778032007c1f980ff0999518607481e903ce15a4a30587586322b7ac39c3e329051eee3dd945881eb143407a46b78d6e61cabdbc0472f6d61ce3578648b0e313945824d519aa213946ad586f88ea02aaa82c5392a09541e3a89506b0db13f430a586b88e661a6344875ab0cf20fc43c87510e9a181c29b859d26a6161c00b842ab0cb43fc89b82b31f85618e38f8517094d618629d87eeb0bf141cc2ec471099d616e3958864b0b31ef467058578bb2151ac2ac6fb109d614e27e84e71b29614623885050959613e19283291545541e238950698f7181463d542f8b6a16c4a17440b8816154ac26c0f11619612e46588e2b09311c428094beb08f079c2d7860eb08b03a4a1758438d824a3ac20c4711ed160fe21284d0a74317dc9d0583d884a161ac1dd5350d8d60e641f95c126a660de9b59340ae7b1a7ca1556e78ff233f2b2bc83f266d514e41f981f28a621e2a79c83f25e9520e41f95c1259551963d694f2a7074d942ac8599253d4b2e965887aa6e719ac95b5241a112094c84c5029a7b6061275ac04b030d37560e393829a8b4c84bbe924110b9326e27b8614810719cc20a4079ae7a35a202fc05f03c20ee4814405f80f2351402f8c9b02b2020c6ea9691038e16540f2869d289a330a6eac1c70b2a32dc34e81e495831a745604dd38aa651949b24d4582b24edc02f8c9b0106071ca268cbd107e4bd4b2b81e68107017c041807880bf01e4216881700be1b347b290e280bf056464d93b700be2d5cbe08b4c80bf056464d805f276e2d5c6488b5c80bf05649db8c9b00f2181c41f881125ea21e43a68d4521c6066c9db859500be18545ab405f9d6a10d42178f6121b6070402f85869a8b1e1c86f8b5709be2d4a69cd6e7054133d62fb80d50e563d62650c04b045d326e03c86a319e9325645c8222810716549d3407982b2374cb4885f124f601e41dc83bf289a3514aaa8d8280f3374c0ac80832d224edc2f8927b0b46186c26a851100f2071c64a8c9b19421fdc43791f31a7215842a58dd5103d32866a2854b1bb5326e2f8927b276e5a449b94c959942325464d87f70e7621ba9b9c3b5306e4dcca418d7cb06f071c9d48d82810705646e996230be249ecc1b8083036e5d12c1bc1592852374cb119691276e17c493d85a30c3613542888079038e205ca018169289a371c2f481d880f32ea45a78ba31eca01e45ce5835a47636b2c19cf612112095484c54838322520a648c593192101462d3818100a160be9e29364aa4b085c10983b09ba7374ca92982f011660c4c1985a70116066c1da81c302d251346b497a30a961eb471d935926c617a47055831a89a2f52c17cdd32a4a022cc179831306748ec0e585a723e606240e1816926b2522c2f285e90f5a36749b18d86b063072c9d48b90b05f072c2d3808b02b2066c1dc83b5038605a4c1781e726b2075407285e9015a053c29285191c0a5dec652582f907e2dfc5ab97a32ef61eb43de8bcf178a17d4868885d2fcf1c841eb55259ba65494bf356fd8b265bf2bf3c593274e56d42ec85db2f4651343d68bcd26c62edaadac1cb25ad54960ac81cb2a4a5f9cada97c12f464e7c3d687bd25ae2e3c2ed9363171556d62c993a50bb2177c2ed8b7d16ea2de4ada8ce0afcf164ca1496fda74e54740e59831171d54960e585930b4e022c0cd83b9076a4e9cb7e97a323e61eb496b856b0b5a207c0f38615079e1a4c07284d5068a118c0aa814f2552549416c83d6adfb181c5a58eb51ec2498c84c825d19e94dce34f96fc9ba760cc0ac982f03964dcc5d08d3d0a965554bd191f31ba635ec3d685610ad617d42ce9365077205a40f381d9103e039407885e92bfa372c6df97e71bb94dce0e58593274e2ddcbe097a317121eb43de92d7173e175c2d6859d26aa0f3c1dc92a926e560ce0ac9833174248ec1da8d7ab067072ca148593274e2e7cc18c5d925ad60bec178593274e51345d4582fa89a378a9dbc5f1276d60b63d692e6b0570ecca56582987aa4342c13c69f06561dfac12c3a510f55f9628c97e4b0474fac1c19336b043)) (q (ReplayFast.packedGroup 6 0x5b32a67d4cf271961eec3d92270f52175218bc3173181491e94486e5248d655629793630a61027604e80da939765544e54c1198160fe460859638516070acb0c53b06b5657e14686ccb2bb065c0fa595b86322c8acacc837068e0f3c2d793c6b2af30541a38c24ad371f049a349cbad3630624dfc9bf13956556caa8c6f0f82316acaac7b90f7a3172ca9cfab021a3d5a039c8d3113a01caca8d293018d653e2199636ad371edc60853878c0e5a6a0ccc199270d61a6c349078acd70aec32c966aa1f30acc87c5869a1360abc7d549cb946a272c3e08a64aa8b161c9309868aa87066c0cb83e2a5ef1bb4ae988788d031a04a9a9271082a166c366511b8d921b1c40492f6a20704fc09481f4a1f743ecaa2954322f543ee881911b055a43eaca6c283134d652e3a594beb29301f404581b129a9651e0e393258bca4c92ca2c5a9100a065c3048201278216ec2df85c10b0e529495281f4b2871724998594184021882b40c1ef2d0161560df81af0b0d4b7e016964325be4892bf0c2d32b99498e9319746af37196415d96289a1f1bfc37c8d0ead7717bcbf04b198bd6615258bc4f10c252c5611d915896230724b874af99e3a5d1c8b14acb906e5c3a553c837249529f6418944092372a9c58a8af915b629f448d8b11274a15842af83c3246e2b2a589c59327492c1639096ba95f329f448d8b11274a164c1de8b1494fb246c58885df14f92bae2c893a4956f157c9d24aa792362c449cf8a7c952f1ce4a24491baf362a5c48d98871631246e5538b170be25e6c54b81cb14fa2be440894490e722adc58a85a30c32246c26a8b13063634040f38b0501ca49643bf869d15d52adebcd8a9712362adc5894af995b65e6c91d8a96954f5e6c54b81cb154e4ea456d4aa795f20ee45534af9906e5e6c54b81cb0c02168c1de8b152ef647cc53e8b130ac617ac68b81db109e16dc23f8af8b27f0f54ab4579baf362c4c2d182012df62be40cb93c10c4252742e084d50a1e2bac0fa8b0508360394c99c46d09715e6ebcd93f932662c5abcdc5a304025e6ca238b16a7ef0c6c9fb579b94fa17acbcd8b151eee2c6498a87b9076a2b2a7bbc2010b46068c301881107c252649c798a12626173430d858709863ddac9ec7ff205164ee033824aaf370ef49fc979b162d64d698f8845294964cec99939515f164ce56d979b162a1fe4c99939715d648ac1009361152d5e6e56d8a7d106e4dd4bcd5933b26a64cc5655939852a0baac9acadb30e229f2c99cb112fda0f0c58a5871906e4dd255bcab72f370f0c5654ab7956e0ef456d4ab794fa0d7c2d48805078a5e6c58b85eb24762a5c0cb8ab716220804be2579b878a29f42d4880524762a5c0cb93f91622177c55bc763154e0cacc38860d15d60d047799330923b4ec4a24491b8be2168c68b861909aa143c5828a7d32662b2c57c916b15d6106c2f89935156e1c8448d99370ac6535a48dc91d123620bc41c885d16324d0c58a955515b62044bcd593788da17a40e386010b6d64d657c8a7d038e601ac99caf914fa071cc9983d5300e2adac99ca7d15f217c4c038ab70e4255a4b5d8b19289a2c52c98c03f1ba5035e06780d7004953ae1f694ea90ff201443f592f8d0a4ab23e3c65b0f8d64b6240843107f5233e226840e8c43168c31043758d9a198ca1683750f4a1b1ca9a85990fdd1f1e2a292d1119e1f1ac95c76709ff12d427f5929854e0a72c93c7932a6e1b32c92c57707526482843c36106ca421a931c3a924c5648e39184aab2434b1c12680650b0d647e1b388dca38b1154c87511d81b202740fa510f8026002c0485055859659e281bd055206e44741b2910ea0ab471482a836320bd47161b38361238964763b49660b2371d9cb30591982b605da22bc82b08ae1b32c8bc7a1069d088632e8367006e0882b39c02f2ce601d2c8ac6530441644eadc95b708c122060d188810ba607f2c88c2032ac153ee3a893b129f5643e33286cab21b08149e040818b4e4b54012808108c1642e07d851331a964260989907839a07d2b64c5112d9164160cc81ff01ee07d2a39c08b0b4e17cc20093110a320144230817b25aa0334a39486785624b6a3e2c15b0a8a1e840bb88670f8923e62a287a111f1640e41f80a510f164061ce8354b1ff095412f9152b1fb40c41b090c4b1f752842995533aa662b32c7cd11f20c20d848e358f79f1610cc8f258f588ee134ac79c0150036040a577c777086a2bbac78c76d0ee64872c77c35526b6058c0e158ed82ba0742c75c5d90bb6177c5d65673ace6087ac74c5e90bd63822c73d7472dc5639611d9156a4f7080c93d531da63a4b9ab46c3152d1958963288433000258941fd58e38b1e164c6ac58e1a366458c12d825904a647ec7c9912b31bf0104c6ec6670469636e697823b190d6366c6c91b90ed646dac6cc76f0eda483ab85c59d03025c2ac6bc7a506ad63560cb932903ea05540e693b4a7a317d4ae093d110b95d2e1c7974ab1a70154014810d00e96346326867b086a1dc435458cf81460a92c66c4e7311d580e00581029f7b580c7de4c778b3a31dac65c12501360094a2f9752b19361ec77f58c79062071cb5558c58b261852c61c5eb1de24d1cc16c1693059567e2ce85f32b3e4d9ac60c23b061562fe3a894a6b17b004c12547eb8fe25a7c3f558bb870e5c8ac5cc2612c51) (q (ReplayFast.packedGroup 6 0x427c1c490a30cae020c7af90770de60a9c1bf889504820a1413f82871eaa42dc84d90a70056385c69b8376848342ac1bf8657085a08bc95782310012003402580411f5218ac3178667204a3d5424390a70a8a23ec46488bf118209048558c8304ba422c1268393073e59a484e4c8399064d8c6424d3791c640940238d3691f700e496843899ebe41dc02782a70ce623ec11b40839ebe41dc041827f071134de46590e08713020c7af90770de60a9c1c490a7329a5a1484b43899ebe41dc1538d37009608bc1c4909e9a6f3fbc7aa8f5f20ee0a9c94790a308661bcc812902d330a3ea4243989f119222fc86c800d06fe577411890ab0c5e151469b824186ca42741ac8393073e422c02b867b04ba090269bcd3b1a6e17ccad8502d808e08bc47dc37f213d020e7af90770de60a9c85b8e17008e427c86c82a71ebe41dc37990b71c2e011c84d909f319642ac32a8fef1eaa020c47d83890cce19cc85390a3205a4386017843307fa627429f847d030e006c9834083854e3d7c83b86f3216e385c023909f1fde3d54812802b21464a7c04184a106fe5fe2015c2a71ebe41dc37990b71c2e011c84d909f319642ac32a802b205b2344473837784a209b4143908b214e19ec21987730d5100ae01582a71ebe41dc37990b71c2e011c84f98cb2156195496892b908661bfc8538667046e0d7c1bb87c521393fbe7af90770de60a9c020902d216e426c70b909f21c209bc84582f91fde0494a6150e1854e010486cc37f045d40b67af9077054e010437995cd050240b484bc37f330940b609d910f01b13ed613b93909f4f026c97d4f5f856242b244ac2a72bba54fc338953d29ea0944013804f00823e9c85b8f5f329a09ac7da90a9205a4364cc490e1212e083404b83ed0cf6015c03b8895117e220cb21815b07264a8c8604fb58566428c853908b0866627c7d9c05711a6227403b4fa784a20a9c70b8fb51f623d0cca6826b0cae3ecc7d384330cf6015c03b8897113a232c46d83fb0dfa1aa2cc2d9851f5966662a290dab32f1e3c97e4f5f9ebe0acc7aa50f1808243c2ccac04329b9664e2c0882cb323120c08d8ae6b31f427c157907cb313438421990d8b30f16749aa5985a1960acc84f4fa5b30a3ea41548fa4b30b0ad41559076b2f765cc7db90bb055642b2cb9c2a701bd632e1c5953ca16f42dc15c82b3213542de85482ab216d385e7d58fb5055a3ea2708ca11176d37e607480b5064a0482508cdf91422312470597c71605382e102805e94232edc5088df9a73e382a508ca1127f2385a508ca11176d371e3dc9042942321246e38a111c15371e82187ad0f6e632c7014a11976e2844cbb8c4894232edc50899731605284670b939f1c2a177c5098a112a423844bec9883245a184cc6685891b8e380c26a8df9032e51f635e841f27f65c7ca3e840526f965ce0cb8a13142207fc9168e032c0a51141f29973077a3852cb9d7ed1c2d632e97398cb189264d6100938cb19721240da8158aa13167c2849509297d5396a72821eb0eb018408155b1809e56c2c29d4990ba6523aaa5d4690b0d5076a0e90b4a7eb106c27184bca7e71d1425e4f2d8b524fd26d9c80527e536c62d48805326a20b26d7c4e73189099e11d82669b4f1da43b98f2c9b3f016c01e98ca9b2b071c8f9856b205135f6c0385b52a9534c63ef98789a47004c06d4c7f8bde140c2544c258392559a5c9c5f50ba92b7e56f8d7d330e2e4c6988d951b6636c46918da71b3e30944188c7f1b5e5f140ff9875236659361e2834095bf2e4c6ca8db31afa36c46918da71b3e3094cc397c503fe2b7c2f581ef30a6184a6cfc1c72c99348e6918d9f271a35f46d88d951b662e4c10098c71849348e6ca8db31afa36c44188b93330e348c6984d898f824c526bed9731b2a36cccc28b9332f62b7c2ef922d1b3e4e7c48198b11b5e35f4c448d88b2e72e4ccc482011b4e65cccc482011b4e65ec56f998f31623622cc7d9890402369c9168d9f0fae2e4c2ef997b15be4d8c4818d7cb3136624612598d8fae533acc4cd95310e36cacbdcb933312662c6d38d951b66177ccbd94f9184965ee5c999893316369c2ef997ab317081499159899b5e3654a268db2b30b369c9919984b0a7614c27c8d7cb30f36546d983c3330b51346d75983840a1882cc0c1c703b564de3ef8c76b0a713ccc29925d1b1136565c98d951b4e64dccb9d39f1b5d64dec9b8adf172607246ca8da70bbe0f0c698935903b64c944818169016e65cc6cf5937972636546d385df326e65ee0e493c5279e35f42c893a7172564260cb81ff265264249da4d959726365456f993704025a446d893c10bde3624cbcc0b71f3936565c9993704020724b488db1106e3652b6cc8370a6a16da6cad6231b125b246ca846d0bfa08049c696d91b3d64de5c98c2532f2369ccbd8adf2c4608146c496911b6220dc0ac8daf28c64e342888d9f1b2a14d4c9b597bb2f63092cbfc1c7284165f614b909eb2f75f1c5c95979984a2e4ccbbc5df32eb071c96b59739afa4c446c4597187ca431acb7c5612fb165b6332882caaf717dcabd596b898a1d72c1dc66730755d2e338974ab03b2014c0e9276b13b1944c4e477b8df21dea2c1c57f0ae6160c2bc9535051e112c3645969851a1b229a7c73d269d659e2f98401094d65968f6918b31830c048af56cd8bc6) (ReplayFast.packedGroup 6 0x345a50cc5252a21285641c873b10d9275e1f88a3f2c2a29aa4ddc3f114a65854513497b87e20044011801f00325b5cb0a8964929b25344dd89d7143e25ea4ddd3f71432180cb4e8a1d129a26eca5e8a2127ee28641f8854b214e5e2450a49bb876a26ea50fd4bd14424fdc50c86030b46065cb778a1f13ae2024a268a1c943f52f451093f7143208042d181970c060e4cbad9323143e5bbc3fa8b48a97b4fdc50c85a30c0652f4100819726325afcb778a1f143a4d343fa9513142952f61f9853927ee28642d1938713ae25344bdd23b12f54fdea5e89d727ee2874a82897b032e5afc5109523245a2852a91c3f12c2a4dec50f5505a97a275c91d894c99cb1f7c67254bda7ee2874a15d68b2d394fde9cf894ca75f16742a9534d8bda5aba672c59d19c94b1e14498dea51b172c2e285868e071b4c32c8703251a58d27cbc5c11f2d49f6595916598e2409470a50b785a6548a851c5f526a93f96331911a9e870b0419d4d458c9e10cc47d4d278b4220b2690c3f9269933760f7975299b70afc8784cd9850a62ea66bd37502ea4f6a665c38524460b9a600c10f1e852fe60c380092c052fde02d910f02052fd61c59722957b2af41f8961497e75f642af8b48957b166c8514ab1ab1e08d2428c5f718f50f365b9914d079a078c1ec8b6b16da2ac45b7859316e6065c49c893b10a22da4a39960516c651141f2927d077257d2428c85116be2ac45b78b730f7a2aee3fb97d690a3065c49c893b3046147c38f85f70b9e174c42093a1094e440c3cf879b0cca2142558c51f0e3e0ef45588aa30c122d842d4823b07ca2be2558c3370d7e1e7a1e6cab116de0f341de8b609563078c1e68b6b16c22dcc5b285930346176c41c96210c1e2d9c27580fb16c61d560fa85d126d10f369bc8b7283c7078c9fc83d883c70f343aa83d91562545c2d18b6103c62b7c68b902519b1078e5b085a3021617c455d8ce3157a332ca148cdd0c3213545f9940501be33640f18cdb0a123f9466b4bf38be2186426a8ce3065e577c92a8cdb19ae1a74b834abd838e17c42a58cdd2ace3364a28925509aa5f2466b4abb838e663466e83c3264a332a558cabb0eaa2af41028ab0957b2aec1e6923b1517081453843cd95761d541ec8abd17ee10b454585f1166209a42d18bf51802345c5fc80df079a0f1460181b5077e3e8c5f996d317fa4b9cba287cf2a7a00341ac8fc306c23f5a5fac763085a2fd46908c032eda1654a154d21a97a2cc25fbc3d92cd21d8c5fb8abd15162cc41979255079a037c68dc33f1fa52af61028abb87b2168ca23496d8ff24e5a3aac3d91a42346c55e87550be220fc40885a30c325d3c8b24755907e5e14972875512da2db40e393d315760814b48496d907e4b94bc287550be20c6c4b64bfb907e35124b6d8cb0b46081430c833f277e3bcc804938709825a3a3aac5f10c0620fc84b8b31180209a418d875517ee167ca0992550c320cfc54593bf01be023cbde475592da1ce441f869d0ef21dfc37984e110c621745fd875507ad346e5b983b904d12af669383bd16de300c0e393d31a362af2693d3391a4e080499150a78fee40a2690d44d1a4134a60758f9e9a4b17c4c864d2187b234841de8abd16de4fe4be38c029a430f6468dc3b933165412689c4fb27ed33fe260875c99e720e44364b718ba2129a55fc00b046d1876849829287b30f6430e922d1a350f6630e8d1b07b22afc6898b7119e662c467f4cf39a5233cc200861d1a360f6455f85df1a5233cc2ce939f0c26548469284e7216e3482694c3d9157e1874c418d1a99cb060c2ab4c058f7a54aa30ec3d916e218741008c05038e4f4c55f43d987b22dc230ec5a30c3926d618d873f2edd0f661ec8d29136a513469243d987b2339468d8d09840a632a4dad3af1a36177c2d493af1a3626d491693a50c26344c2c88cf3011651cc67f84f109b234848538d08a16f1af485b5285830634c2672d39f1a49334e0c898b287b3181c40283c507862a8c66983d921a23c4c1de81bb30aa33947c592c7068e457c8e38255250a447a9d7d8cb275e081455f53af96e2042c9d797c71809187630e8b70a75f08042d0861d957e18742f793af19fd569639d84e92b4966162da9566b197168ca23935683c703a40f18569326562d6b66891ab1471be4c3e589d8f5a31dac4bc5090c413eae0cb83e503ed0d0e39d80e931450c7e1a1831f1f555fe61019896ae670f84b99578d8dbe5e34a4f553dab5e54f2bb6cc0118061a745fb5669980245ac5fb5643a56a62d2abac53d2ae956c613e965aa4a317dc92852fb8bc64beaa9fc5bf0de1548e1c595dcaa0b09a45b754fdaeda136c2b494daa8eb00bcc4e53078fca62b297dc58d26914b4628c84ac90ff201443f94fd10f54a8e30396652e8e172ca525269874a5992870c04d082143661029896a16f4fec68450aba98a2172853c6bd2a45428eb0a87d70bea57c4a3a509d849259944079448a12f007c01181d12a0941de28594bea05b146ca2850258bd265fa7f7c86307062172386c5f5107e1c327d4c52128a13d7e0758f55883664ca70bc0eb326534ee3a2972a9a6f19843c0872e99070dc41ab48bf8dbe1e1439848958932515a1c4c5d5107e49a21bbc665292901ce02a802f0cae10c4c96811500e50906106809900aa220a015c2970055020e09d80de8057))))) (q (q (q (ReplayFast.packedGroup 6 0x263e4b081c90ec65acc49489d30402263a4e9c7632d6624a44b08011003e48ac50680db275922064408a4d269a287c8b58a69142a297a440c59911022994a918a0d09b2623a440c3f112c2177c2fa93bb0aa51d5e0c4888113a627943ab8a4d13ee27b62c88c9a8eaf25340c4888113a627943ab89bf89ca63123abc9bf0eae17d41f8859d26aa1eb40c4888113a63dd440d49e594be29149cf895c8eaf274c440875713da27944fa8a452e2628224f2c9d311021d5c4f6894d0e7e0624af185292eb2279434e95ad24192796af189f32a0227c23abc9d3110227b43ab8a270022008c00f8019273e5b5a3abc88113a625343ab89f313ca27d23abc9d3110227b4b97894d0eae27bc2ec960a93df274c4ac4757937e22044e981892eb227bc7ba89f90c7e18e4522894d14b61d5c39d921893f327bc0e489ed2e5e5a2caf081891eea17944a6841b0bee0fc41fa883f212e4d640ed8437015a15142548ce10a6252bc4f049efa73e27b60c4894d149a297c51a89e589ca54024dfc9d3031222044a689e513de27b4321863113a6062444089e50fd25d644df8f7514a63e0451349bf8c8618c44e9894d031222044f289ef0fd25d641f88a6113f228ec34e9205243615144df906f070247a2530c94d1102274c4f289ef09ca5cbcad349ef93ea2914af58a2c93cb25344f289f5148a298426f960893cb06244a689e513db29344fb8a6509ca58224f2c18913ca548c0e481892eb2253429495e31e4e483c7ba869d13f227b441b98ae93cb0624bac89e50be62564afc89ef0a52483a4f2c1892d5d274e0c48881129a27949058a1f269a274c4b08a6503924e5450685ef2c4624a49de898fa2d2263a4e9c3f30a72168c9c38a1f2a5627e44e996f913e154ae34e84e12e11482e29c83f313ea297c2ca85a3143e4e1c9a68a6115be5efc5164a1392ba14e41f985a3270e27ee91d8ade93cb0624440894d13ca298c4388a5e93cb06244a689e5142a29a24f2c94d13f651344cbc9e5132e45a4705893093f722040c49759129a0fc49fc944d13f6138434e920f240a47a41ee8a13126214b419785ef23720b6c16c987e9427080caad938d2d31246689b8fe7055e4652440c189129a220448c8a131ff6482a2f0c5e108da5b62905c961241621c44b4520b9442287c4a4934d12ca25841f886430c6225443f4920a94273fec50955158406556a509c1c914424a6c5099515143e4d342f4846d039217f4ab3891b2db224aaa8aca212a2a287c50755158022008c00f8019106e17acc61884d0f6e587a509ca212a2a54aca268a12aa5730944988871907221c2a8ac1c925372834ab389289fff168ca434919910225147fd891903922884ab389ec9ff7149ccc14881831222044a289f3273e27da440c94d1102137cb034d3fa31646ac15691ea910306245268d3f140e2204a8a851f14a625642f5883707e20fd4821884f0f6e1bcc94d8a26933f147c06a992291030624526894d0836249427180eb09724fd4a2693ed0b6616c452d899f0e72249431f801f0c72006415281030632543cb878987135e2204199824f1ffe0c047fd55238be65aba69fc189129a11f469f852b09ae249423e8011003e2564a82c0db016e3f8a69fc6390c625414365899f149a513452d8d3f144e5444a5589e0aa2314e41f9859d270d34fe1f88d3eaa0b135c236841b2a0a5ec44c3550583fe0cdc26b846d083652c425c863f003e0a9418182fd213553fe2ce85f50aa552f628b872332cd52be0ff863f0c721d6cc29542b840660227d8c52704061cda438c7f710e122061f0888094430fc400883f5003e17bc68b92550a36165ca5784a70e46036250fc607107e17c49fc9096937727a44ac85eb0bca26ea4f4c5dd2a0927960e581c9126925e62e9885c87132014bd6418983120e244a68975839634020c4c18912ea429c4bc8a5b0c125a744f0895928720f0c4e349798c125a7485380110046007c00c8201264625e44b4896526f601ea4bcd0a704024c8c4bc86092d3a27944f48a1f2ff2245c9bd892a943f29844fed37b15bd27a60e495672fa64cd44ea49e587e2004400f8a632ff2287450f938d1262284c06d9699016e3ec24bcc839106e29aa4bac7630c1206244a6863f0c72429cb4e875712ea296c9bc89e092eb080499190a712ea29ac4b48979132705a47784979a64629ac1f89693147e0f0c4c989d092eb0804304969d214e1cec1f290d2871306244a683f50a72008c00f8639130e180cb4e8975131625e42f881d1212e0e2441f89e5132d25e60c4897893cb0f9c39d91fe92f3006400f8011004626444c3897912fe264c1e189709327178cb4d497987e25adcc01893492eb287486c8979121a309449a4191816e54620c4c94d13ca25d41f8818913265854916897e831327a40c896bf03124caa4f4c94d13ca25d4a1e94f909ca27f42ec8a2092eb1774a5e897503964cfc0c8d32b032250ac4f454bdad7e062499589758bba583430998cd12ea1354a7f890c93cb429c4a689e50b521774b068609032e5bbc3fa88370c26633426a8185126253fc4fd49e58c1252f4535969d26f22792a82c5df0bb225eaa5ec6092d3a0fc4b0a94bd245a2762a5ed22d26f2275a9fbd4ff1289429e0cb96be93fb253426f84d513fa54444fc4a2187e228b4b0a8a60943f1484a884a1d8b42) (ReplayFast.packedGroup 6 0x56b629d85390cc253b2ad2c7850dbe1d6aacec055022601d2accc2752cb555be42c956ea1fb00f429c853d013660422b8c56f0ae1235e08a88d69f9717cc25648d78902235a7e0d1a71f9e0acc8bd4fb99f720ad415c82ab21f93ee67dc8fc105523f2a7dcc2ad056e3ee2ac7c2b505723b2aabfd29f2e964d52abdc58d0a8d55be33498aaaab718ac31687589b8313e427e8dc0aa0b006400f80fe899307bc92781ef07c607bc09996810992081c2d184c3277e066c94694caa95f169c047932c9b7f36fc27a84f115d936fe57384fd1b7d1326a6f81ef02665a043028207295e168c30c85bd0b7e480c43c84c930a9480e2c0887709953f8ebe38c1a9fc33f8c7f09203090a481a908c43133213f8e7f1921109063f9a7f1c481090e3f8aa71ce111c29537e0f783e8a9970f8cbc283e8a6173ffc10352ef8eb24c2c97754c38cc61fbaa57c5cb0af616ec09981ef040e168c43c93bf0c31514e99886c4a49f493c1f154218052046c03a48d7a29e10c494888d732554b6640692d8875b0eb4c4c53cb86320c6c58d53ad885e28b27d2cfa530d14e2616d833ea6ff039cc265377881e532ccb652f7a9c2529a1fec43307f94b0604d812b098a61d295ac78b2ae51f1e01c87c6a5371614c92521b806659aa577c11f15dd4836017962491f30d9447c520b9b22514a516c03b14594816014964a93e30b1c4f851a58bd661f266ec0a319b945a640892f6a2a33644c48514f8cae64b2433c65910cd44f615a98b887ff197c1ff513b85964b02693c8051a4d34de36f8d3699070e7464150f388ee652a47dc65b11f541d613d967c9f03177cc744a6387ea298a0acc84902b133660208cd89eeb0b54b504f6f85c65792054c0a92f293d8e2f993769e4f453c0c44d91ad4a06226c4d2ad0c6a4b8a410c595104135e60c4915099ab03acab74c9b8b3a537a584c59519a92b6e3058f6e94d70354c0d4a658b1e6162531d87703112986046959c87ff00ec1ff4a5f83760a4a1f5c3eb049e019495a4a53a3e61584c364a458396177496b4a3f832e5814a224a3b807a530a06cc03d013e04f406c4a35850e62ea516c65f2afe087a513d217226e098c7cc4a2180960e141174a1f8092105c251959929b9284e32c92249423283caa6979a941f00cc2428111018528361bc816511bd28261b083652275102e2f9840a940f538c8df49f98a5a5ac429849f186fe27c24fbc25704a646e24fad075207d27ce26c8b0893e308c4117862d2a5127be32c963493cb073c14e49d982622a124eacb4b04762dd24e9d0e921be1d9c87349d198ae31943db8c62937f18bc9c44997971e263e2ef81c9137e265c56d81c90bbe076c05b8903274a54844c78d851af2157c56f8d91284a61046d249978392177c4cb89bfa5ae30824cbc5df274e16446bc935902d24f3a4c8c1ff31a9263e2ef93a70b2235e49ac861302d2139c9e78ada83af1794059817303ad0c7e31f8631063d25462ba9448929b03ac809438fa6aa0e3c2a9451d8f6e212a18fd6b5063e1472495c1c703cd24962f18d88922f17bc1019276887b1a8421e488181e23fd228ec3f107ea14742f784a88eaf149ca2845e18b4e0fc41f9845f08c2023cbae431f81aa1cba187c23b061e44f20c4c8810eae06244a6831f0bc24e7c2c98f631212139c30a45e18022008c00f80190bc225648b5934d12ca5fd4b6b45e18bc20fc40e489170bca24ac7b189252ace076c50380ad016a145c2558723135d24ae2f089170bca0044011801f003214848b58f63144265049dc892b141e65fc4c8491792a245ac290934d13b2650448b495183920fc41fa8a271ec62494ab38a070be6618ca914917a47625fa2f0c53907e6169c9c385e1289a25a22f0c1c9289a3d8c48b85fd14b645ac510934d14d638442f08a3e922f4e7c6d78908863f22044a6831f273e26fc4ae431f83121d5c18f96b3110225345228917144e43cc26a808b2d5a1a4cb84491792b25af42a583bf138d0c7e4408757031225344e98951063e24942cf8917289a24c248bd6a7143e245cb7c892a863f27bc2f281c90b1e0fc41fa831f289a296c2d396a713c21fe440e81db0f6e02b405b80b514a6281cabd89ae863f27bc18f944d14c6284c4c581c9040248acab38a08863f167c4f781c90b1e4f2c2f2832f09d227c418f898f2842163c50797bf13a9263ea26898f272a5a9c4f2431f8022007c19784e913e2036ca268a1f132e27944e88201016e0efc18f83d51f5927be4ac890912ba13a4197863f0c6227c44a489ef13e6259439687b726fd27be29f86430c6227cc3f4495193a606244a689ef12a22564484895d269a27ce50f95a512d127be4e98757031225340e489ef123628b4513832f09d227c4ab38a0093e3167c1f8801107ea0fcc00f85ef0a2a12a422f8461094e0364bae828f05ca46924f7c9d30eae06244a68011003e27bc9a68a45124a294c27490430f5a4d8ccaa9505140d27be3ab89d3110225342cc83f10bea154c9aa87e50f5a05a4a2689ef14b64fe44cb49ef8a720fcc50f9387138e48c44f049e594b6495450849d391024e7c2c9895d30da24224c7c53907e629ac2d3938691031d5c0c4894d110228d44c78a4d0bb2274c52f84e50c25274e4408a351ec624a42739500931f06244a6875713a6263c52f49d392c207247b18a212535)) (q (ReplayFast.packedGroup 6 0xc0417b908f215e09ccb3148f7907e5f12467c83f07b621144468357172e0d1c8e088752386233c5a290bd11bb0d1c8e081ef20160c0c1e548cf868e20bc0e583ce918720fc1f088c187b6478a446c83f07b62232459c3050602224680898cf2309223642391e3074a21d48af91ed32ca0c1415280a320251f0e29e99608edb1a8486444159072104655b818487671964b1688dc864320dc0e483d0843b0464064420f9e262234774820f059e23d2107c76d1cc60d7c10783211d4a10543e1821b117a23cc79b88911b4e1964186835f0a6e3cc479d821d0da60c8c216962f1e4611f4207841128da18ac00483b305251db61af820f06423a9420a87c3043622f446d88f31cc622347748aa3059e22443b648938cca233a448c5371e763cdc32c87690da60c8c3828f2308fa121433288cf1e511db62e5857b10f20c3429b87971e623cec79b86530cf21db447b86d30e0a4afc65896cf19851f0e1908ed089ff5ff40644415856a0c844468ee92b1e0a9c7318ecd312a13fa190c37f1e25083e731888d1dd215e42bd820f0f86096419084151d320b2c34896791ce510563e182531da10c8619087c304b2094c7318537082a3a4c7428ecd1cc23b2cb088ec50cae121c19188ef25224ae476783831d8110563e1825b0416398c056837f1d2a3c347878f0b06e60e1c369867d1d3a3bdc7888f070f4219542a283ed11222344474432185720c84ac7837f1e190c8619082a70f8609641298251111a3ba429b88931d4a3a4c7428e611d120dc41c18ebf1d9e584433086e5015a172429b85bb1d8a105447c85451092246c39a96b90e5d224eaf3964a8f87083c77143238ed21b4c2438704841f0944731820f064664bc3e1825f11260ed4b3348939cba39ba3e1c251325e3b3427fc2fd1d05105623e8483090e3b1c765878d0dca0b3c97e432399ee083c72f82511cc62234774835f1cca22cc15382b52b1e0c841918d891d9a3b24741837107063afc7678e8d02b61e843e199171186231446888d9112613fc762866b08291f0e1288e6889ff23ec2a286a30f85105629b8043082a4dcc216844f08fa13fc76348b3841e399467b8e5f006209441af8e6704c20dc41c18efb1d623cbc0ad88b31182645c734c3932cb9399e73282512cba0e947614cf7841e33dc3428ec104c23c2a732ce6504c2097c7354e659cc209947644cf7841e0944b2f8249074a3b0c12f8e66841f3a0478b888d1dd23a0474c8251070e083c7328e6d1ce20b1c15c928f19ee39a2107c387111a3ba47408e991cbe0944132837f006202b47868f111e160dccc978e9d1dee3a1c783820f02b6025402a83ed0a8a220c46488e89cbb0bf472e4e9d8b9214dc2dd9093253a11342564e99842a14ec29c86e50cda1922740c6851d0209941bf8f0a9d03592c128888d1dd218ac02082330a7214f410a805d004a028c1638e8704a22234774862b008208cc1638e6305fa3c3a72fce63111a3ba410a835f0a7214f474e8ebb1dae1a1474c82651cbe010402e802501463a0276bc35f111a3ba475d8e631d3a094478b8e5f04ca3a64c978e8185fa3a0275dc251042a14ec29c85371d4a3a4c15a826104be3a6472f992f0d0a58447408e97012a043c32f8223117622940618f030dca501a731ce9f111a3ba4ac38e629d0b094cb404e63acd63b5c1538f191d4a2234774830d015a56b416786eb07065a3c75d8ee11d0a3b7c04a810f323e22ec452889b0186283c23e84871db63b64731800b0549398e29b945708223b74216844f04c25674731568f8d161d7c00983b3049556b615386eb042a0d7c29d85391d823b54178868b2b5a1924a778f0b1d6219ac1c88f1111763c1c1cf88d11a8a092413c8e64acd70be4747426d84da49a278cc37f1e3159a615395d2ac07199c32452e9858e574a78cc88d1dd21bac10a853b0a723c643458649045a574a78cc88d1dd2561c74782f91da93c0e74d84871d2d3b5e44695d31dd13a2615a8ec0911b22341798f1d1d123b8a758c66f044619747974ea5806600c47494e8d8ca6193c7674e8b8c9a1c12446c88d1dfd3a2629d853d2e75223674f82f72cd6223417a835f1d1259f41c18e8b05e63b82745c2ab06be0e5c45988c102b6645c1c982f32d1d3a260ad8033055609841298edd1daa3b5c74296031dc2197411188b31182645c1c98ea4911b056cb35803305560d7c4468f0307063c6432e822311662304c8b839305ea3a22446c15b2cd600cc155835f1d1a3ac41cb82f51176226c45282ab012e083429b83a524d259a413c945d1cba00240298119111a01d406183ed085a11f42088e8a9d6309449344e8d874a3ac497482f51d1953be29d853929dd3c5e137965e9d133a24a568f16ad1f3b5c7428ea5a5d23a92b35d66b2d1e0bdc17a837f04da3c3cb1c8e86ad1f59ac76183a505ee0bd476694ad1d055a0612d8ec8acd759ac1bf967d85e63b52b35c2f31d7559a6345982b2559592e1bf8e6499ef02b42dd83f70b9212bc29b8e6d19ee397ab12c8d111e2239c31186a8ac3f0a1cc6e560d8a6e15e42b7846508ce12648494eb58a6e14f475a560b80864dcab04c65304ae19ec354560387065782afac149027a0baaaf2c7872ae5578e330878d0d9156b633f95ac99ef15142438cf6abc314ec29b8663104e1fba1d9c3b3049d334666887b71999) (q (ReplayFast.packedGroup 6 0x144c26651e1801e00840c3511d802a00240c350a9805642a27dcc03d14764472626cfb91899477614e96c52383029c0fa50f98b3a17d4a27953d214515662fa8558957f0a7c14e862d157d0ad615482b51f993f1e8e0910c9f771b7c3c092ea989b31347dd82bb21f13eee7dd82b11f8d470ea9a86caa38346041578fd2a2ff002cae44fc39f86443415590fe90af215c92351198f8644628aec6ad2635456694492f9053916e62dc85c510b9446650685d482c300540b094d4a21308ec6da495192a2511a866c3012121267600d9418921f24dc48780b71339432631b92c2a17b17dcc2d505d8b263382808c80503da21ea805c6cf23f53ff62e7887509a53f4628c872b09553f2e32a92a691631c1447988b0871307b41c44f3b8be6531a794c5a727c13c8e391899f01aa147c53582ed253a58ec7e54bf9b1e62fe2246c4f50df2123278cc5d10b82034c28380fb0952010c0a749b388e226ca787c20326453b869a18ee08daf20d436b884e989b3ee4884917f055e3f42245c0b70916559a308c0e701d62cec0e48611189a177cc4081da8c23039c0758b3b0c22314c78c8f0f18a13c6607580e718a620dc2d181c90c0e0f441de83c505fe0f8c57c461181ce03ac59d810b2d224c2c26a883f0b46072407380eb0632559c61e8d1724aa313c6178f1918a216543084f19b31a0f0c6259325181d3c3e2f598c32772312a466c6571d9a23343844f079b5248b46d04f039cda321a508c2bb14213bee35d92349dc717d4bb84ee18b4a20149ce4edf8f4a320a76ec5eb28cd3b6eb5b943525cd3b6628794629daf016c26281311d953b3e3b296609d9b195c01a83fa918f1d944634ecb8146040a764c66d05ae43c424b82d7253a4a3c14184669d8f194c13192249d8b015c12a80749d8718acb384ebf8f921eaa75dc5f709593ac609495929d4b17cc63d4e998be25b2a749c5f327b13a3633382830d913a2633382830d8d3a162d284609d07218c2fb80da9d0309c4b1c448d8b661232735d5b71f151f9e3f393649b63211442393412b2934ce1e88d2d815a64e2645c347191533de8098cd185f2457a645c23b07292c5639180d50959273e0db88e0939b0bdc87449978336590c1d84903b20a4e62461c59b118523e61f981891e4e54143a884d2918716243ed882c916706d481b488d868e4732439c90307611626332866326a9069e1f896bf034e5a7a1f5c00d012107b641f83db111a16245c281c903da2b4c1f58d670bbe1fac96b8c188fd707fc86843eb911a162441f81ed15a616fcc8641ed907e22342c48b8502160f6c42385d3063222cc4618d6703da431c8d18207032e07f4c679185052e0f641998c8b273e35c41de85a925462c5469941ed907e22342c48b8503da5f1c60c41ed90ea20fc1ed88470ba60f8447c883f111a16244e78845139a22cc5c288c31ace0f84699939f1ae24c7c439887503920f6c41785cb0b7e181c0f685a9078a36c41f581b50376322c3f589971ed5230e459888d0b1220fc2df8be5275635546a180eb09c6106cc998d4d1183168c68b48b3911a162441f8b8503920f6c6b688911ace43449e98201183122462ef95208b13230c446883f07b623042c483e3218e223441f83db118623042c483e3108e33dc44891a323c2173c103814b026647742679011096a34b49b08c0e8b1333dc42385d3032e16248f081fd1166456473596628b131624868884506ae471c4398cf70b9e07fc0f78cd12a66404c2b980eb09a6354a2c4c87321a233442c497d89183230c41f83db118208046c0c3e323c5265e11d9159211e07bc4cb8ffc99a3172c30391e319ee07b40f78d809187230c1de888d19a22e0c59981cb2fda2dfc70593d314e533461de888d107e0f6c7408c170bd64d640b4882f03920f447ce8601108a20fc2df8e631aba14d42db8295015a173c41785bf109e213437982b308fe33446a582ef095e0ee49544e818bd60e4c446882f154e4ee442693591f3a39be0ad80312fee645a6c0c3eb23da404c47bc30522bd0fae98683ea911b20fc1ed88f7111a06d442283bd06ae360441f85bf078a1facc7c4e6d868e32326c0c5a9100a211442385cb0c0e20b40d796bf1b01399671b820118b52236446883f07b6399429f87c11cd939ae8f088b31122456413991a29ccb399447b888d107e211441785bf1cd539b63f691ee9cd706d47318bc903920f3c2f5940d2085399647b888d107e211441785bf2e0a1ee49e385e30bd606d40df92f11cc939a69da81c29ccf1a242154e65967a08049d98bc49cc716749784e61832e08040fb4e5f80c2566a72ed4ad22bd369e2f5882f0b7e07644d8884c8fd74aa433887ea9b03209ca9a90370422580a467c04b31b923062df93c0911b233c460888d07c5230641f88c09123478417b82fd112133de43a91e2932f0c0c1e848fb85fe0c0c8ae48dd8b2237a2467c8dd11ee233c1f081a31022172c30388fb076206fc481c3b924c523ee417834524952376467883f11ee23ec43a8903108a0d5c1ed834711ba470a481c83f0b9e20bc10081ff1b562b8c2ef81c92a422b7c58893252ace240c1ec8da31b1a52f46c048fb91ee233c41f83db040220fc4228357268a36ac0df81b5108a0d5c9a2883f0b7e470482e939f02ea0d846da899722320f14954855291f34334cae98cf213e) (ReplayFast.packedGroup 6 0x139430a569f8b26177441b884f103e1dc430755d78b2661b2acad521284716bc2d683ce9e5b2e3c1e183c516fa322c5aa4f2994622f1ca118f2d167a0ef47948bc89e5b508c6c28f2ca847246ca11950f1679508e5188bc709fa508cc628bc8a8473cb41f08a31178e4c5c5e591518bba5482696c6f31a593cb65e68a31229a2f1a791c08b2fc928c65188f23077a2f242c98f2d26725f645e54f2d9e4628c41de8bc90b262cf4bec8bcb303e1eb4bd14f23979a3c8ca268bc89e470ef4518cb8f1e4628c45e485930ff23cb4bf68bca9e5b607c3d6881c94632e3c4a785a922a20f141e18b55254628c2791cb8f26f22f326c2c1ff1aa33614a4c49bd937a0e4ca118d5126720ef4737939f1c8535464de85df077a4e7c666d3a51c8a32ce2af9424960b147c19a80d503fe055c0db8b04937b508c4c789bd19664e7cb478d51032e07fc8ee8ccd0786575c6884ccd87ae65f46664cb3937a263c9cf968f1966354648d8d510786224471e4d519122356a659c2a7284607242ef89ff021607fc65997c50786390c455c837079e22ac1e84cb399ea60a46a88612937b508c0e489ff137a32cc1ee939f21a207fc48d969f1a170f1419c984f235532ce4ff89bd131e177c391939f2d1e342c7218837196534ce32a88b099675a3c9cf8d5d0392177c6598333044a34cc0ed4d0b878a0f0ca068c8491630f441e786d911626462582c7230a3e0cd44cf81ff279e3c8a518c3db1a1526f64c7939f137a2c14b2b83d72b2a28c44f24b05ad1e4e7cb5283c32d5d26f64c7939f1b225a3c582981f2d62635c6ae89bd1e592c164c7968f273e5a9458296afa6f23912b52d3791ac15a869cf8e3c963320dc58c48ab83920a640ed9359006222acc8c5423ad4a0ef4a11569f9a222b2c72154238392177c96b94229e475a84b4f4e038e46147c19a80d51c063c8c17680891b7a561c0a856a5ad4a263cb5696aead630f54b2b56afa476508ab56c8052f5a0f0c0f656a58bbe56d420a8c5ead43055c0a996112b0e1e62b4fd29d05d55a6628f8723133e58443cf5681852e42a2b21c1c92fe5546e41c88371c8d493e32a883703922b2c55383d1322e0a6ca8d520b85325162454c8a932312796b2b83d5303e1f443f1883f0c0e364438f85f724164b2c9a0857b2762493c239988b13ca1752acac7d9303d37ee349869d0d3e2e7c6fd8b549e53164c970856b13da631440f8b9f09ca1a4c0458f29177155fe0f694a4956f2adca184cb38bbe4e7ca068cb2a8474e7c62d540d84764e869f893a4a2bb035439482ea9a8f147c6a34e03933e4aa45354e01a1da37f615195c29bf71404a574def83b6213c05697249b7b145cbc04d858ba64b926a3c71f27421e7c9f5847322b9328e0669422987f5fcc2da8b18975b2da448d8cf5177127fe4ff8bad1c065134aca49ff93fe30fc6fd4badac8627fc6fd8ca31bfe4e7c5d64ca393fe37ec5008c3f9b0a351c5d64a0187c20edc80849ffa81a30fc10093bd0b82065c0fa994109aa168c6518dfd140227fc70096c93222642409b8def1b7a070c39f90e106361dfc8da84331f053806b408ca31bfa503461f820112360cbc86890bb06820efc1ed4ca3a81a30fc651891b04066002651d40d187e0804a4e8dbd281a30fcb40957f328236142878def21a23804701994507ba37fc18c93ed21760ccc6514e01ad024dec7005681a7f2590eb218c3e9a8f5a046a3968fa74e15842af9236ad1307fca995681a73e0f0c6ff56718f5a1a4c6935077a0ee1694ca1566b867246aab30c6bd2c97022c7945643a81a37eccbb8baca81b590ca068d84ac8748ec5d65595877a37faabfc20127f23804b168e032b2a55fc48d562d84024e3c9de560387b642baa06c393175a39bc700940d1c06621c9fc8c3ea81b17c441f92e5321a30fca87891a9cdf072455385eb20863bc47ce940d1cdd55feabf9382ab2b20c45f18bf310da37fc6fd873d0e8a37f46f785651db2080461f557f8e721cf43a28dfd2a6637ba9c1c83110d90e3e9c1929f071d4fce20d80f127e54e0ead7957f2e464e0aa72c5a30402065c0e149a3a9ca0ffa1c8c211042e0e44aca89a2abcf55041738aa2ab931d3cc1f55ad808e6372acac217042240daac9c4eb2c0d563e55195799f16447c13191e8a46b48d419b808502a954f6289879aaa6703ec28984cf09a21744c52491db06e247240ac59d036e64c23d1c8770f462052a94c1c13291467e1b3919eaa0b422486298d726b6531e875836720611c6638c871f2c2a4df402693c329b9519eb31965d0299287e50f8462a313015c33d95788ae311ec2b85001a0260bd48c482fd200148d61fa9234a8af46ac7eccfd923155066a0c918120120bfc8a95419a026501e17a918a89970fcc1fa84cb03114ece1439684a4d7027c151926b10c54e762b99992a73351ec94484cca6e754a41195355a5f219229a2c739186252c4625530b91ea1bb443152fd8f3619fc3cf52f98bea21043e78860a46b0fcc91a8188a5e30074b4452eb8bfa5de2961ce1d1bae52c46ff518782a2561c3cd4fd985563f6a7e4c5cf2c26210a7e0cfc11f92461c1558fd8a30f461c7e4c2b9055a3f2295fd0ad21760bd47fa524b8c5618b43b04b938a6e2e4a7d2cfa524954a9e31b88132ded492e55190bb2132490412d89a721c5490692090baa46b)))) (q (q (ReplayFast.packedGroup 6 0x27de14f95dd21f62a8c88f89f722bd36ce1de81890b52201430386bd104e4c7c6d9853b284e0d52a4cc0eb062d50ee0dd90d0a8670ba4ad682eca84f00540ca94d48c3b0ba4bb082ec88d311a430e53c982ea48c247cc3f511f132261e28c88a71f3404564430b86164dc61e190110a7e4c8468148898c6e22229a4cc3924aa311a99ed5df1b192b666808ad8a64316a44028607032e65141009941277a644428485bb0b82161c0fa844907862fe4a7252fba6c248f61de8adea35b05d49ac4fd195863a64571430ba45a0c2c1e183bd1fa2529c98b93cb078a49a41a0915321764ffc0ba98da9fa34f2c736c3db2c9a46aa3eac1c926491bde7728d2e8deb2b34c388adc86172acc1854403877a624a185c30b0786358c0ba8403262e340c98b8d63078a0f8465b909d15be08ec1a3904726b6455a201c1751c96651c3e08c611b0a48c456f430ba45a0c2a1b7c5cd03e90db62e081f486170f0c8088d0308060f0c80895432d7e07b4a5287390b5220142f283c503fe3544bbb92a30dea05d418589dd191a07240ee80ad06da1eb43e487d506de4d242a692f7043215742c683f71b2609a46bd8fd12876361a1b6c82d0d261de43bf86f3090a4f946c3430b86161eb41b693491cda08ec9f8430b905a1a4c3bc877f0de621749f285c103ea039407d830b0476329426d8ca88deb636c84c44038786404468181ed294a201480895430b52181c1ed8f130b0e1a2429f83c503fe3614994977725461d7c8d5915f23160cecc6d82ff02ea404c83080fb01ee07c475892a5014a5694201974d05dd0d263e0884b0df21bdc37a836d06de4d2497d854d069200ec9f8823f29d54066a5d80ed01de062c0b994269dcb05d43e08edc9d3305d4ac04e3d868246aa71ad4a51a4e0f061e093212b561b22444c63d0eb5200639593e48adb03ecc2f441d82e605b458c88370392179429a9519268e150c3d987bf07a20a6c14c80c31146221c4448053032608f433b8801083a093c772856c9abf03eca1940a58bf202926adc4352311344e07894fc996b1be4b7a96710ef1325e37c884e8d770dfc175461586d238f430a86bb192e51347204c978402168c71e93191c7e07242f58837192e246c56593c91963076c9a380b701661ed477888b1109d325e10085a3263238fc41b96232d9227fc70d85fd08da288c56f87f932b2356c1df8cb1047616dc2b1839a944708042d183e1267a5264c2998a12826173495293868d773164b598e3c8c2b0da4b508e3486d30da430a86bb144645347224a238402168c98c8e431446246ccbc89ff2d7648ac70e8dd70e7e28de07593f49447588c9ca89fe8d77316c35d934f1c891aeea9585a32c4608144ff9319272a390a30ac3691c6e177c58b861486d3288c2d18c972d660da448d86bb146e0804c5480e5196a5aec91e89fe996b0804b4b4a37ae06317a35dca23192e0da448d96b30b4628dc35d82012d765ae235dc97f12fa30843fc92bb272e2f9c6188509295e1a4c35d881b103e1eb42b08399068a4daca7894e108ee52fa51bca23192e0da448d96b9192e288c1b4891b2d6628dc51cc5ef277928de1978a25a35a312a1b4d6b30b4608141b48a252d921444b5785f10c352896b5983690eba558c18d8a253152650409b91bc944b588c4ff96af1896317c2f894d914490da6b1189ff040a168c98c83692d92308462e86f91096272c95d83bf17cd0da62d182052632588c4ff8d13196a588c4ff808929ca0efc0b493951b4628dc51c8d5f0ff20da265ad3951b464aec65a4d13863631746258d0f8df2136c9b84c979446168cb59938f12360cbcb5a8d1320320804b5d8d0f1d320ee41a08c970d9a42d2687c91b13fe02dc85d90d11a1e0b647db5019a89a317a689d6b3271e246c19796b50eba558c689820121720ee41a04d139236317c0828c4b1a2613a469d80eb13fe145480c56b592363ddcb5a96b9984a27fab5ac32f235a312c2d195dea35b1cfc8d6972b13fd46b62f780eb0e7e4fd48d68120a71f5acc2d1820507724e3ca2382052d5e5584b648c970d9a1d74ab19218a71f0814b48962313fe4e549c78c5cad67382ca9556af98be588c4ff85e9314631728d6c515186130fe0e68044944b504c6184a23a73e46b46ce92bb195e28945118c3f0f771fe41a39375246e0da41ca83cb107620f40c68193291605c411f82990f754aee11d93f12e790da60e48347246e4dd41b49231072a0f2c0c681930b5a20ec41e865d047e0a640ee803328b146b69cf96af2576315c304891b065e066ca268e3b07c20ed41dc8341195e3bcc858869f037606fc8d6926330764f7ab57d2bb273e315c8a68d851c7554aebe3891aa5774e7cbbd83b9195d30fe1df8d58897717ac61f41218e7e13a4075877d0976048437992ba931f263c6ce538fa71e5b2493d8e1f2a563762aaed55d27b15a96bee81549a1f27fc39980df1a1e3f9c71f86fd07b1372626e84ef1b91348e0048d22ad2f1d748749563aac61d1439e8e1aaac7558c720560f900a57c6b0796969a1f27fc39980df1a1e3f9aa99d23b1b494b2e0e49806a4a31d44a9944e381d2106c27194da9e5b141492895f11f913ca6b438fda9b6336c49654dfb8d3a0c7618e97069a27316c6898c309463237c8f7461593fe26f45188bc71e522e3c7968bc90ff2164c40f8dfb1772) (q (ReplayFast.packedGroup 6 0x48b452c8a551321338e9168c66998b07fc1e197c499734f6ca204ca78cc23ed2647c175327930fe39e8ade9333318456f8c6d279a31aa04ecef118dd01b63ea806d013a30fc56881c91332323c9e98c16991f0804b4897c4987f01b404e89991ff6588c1028d6b1a965a449ca8d7098072a746288c45063203ac9f74b19832e07fc99481f50b820734430885d276a0b6c0a64a0b8bee20041eb886093ef1b04be649998faa01b404e922d1ac91fce0f692e48fc707fcbe2406d876a01b221cd2552bbe2bc44cc8b0a886f0c6c18a8cbe861310dc21c86a100e1099e3a893d480db027403685a304ce20fcb488201040a0c246138ae10fc6362c05b85e533011f8ea4384d51092577c21f8d971bf2078a184c06d04ce5a44100809d0bca0c243f1923b184a31123f1c83f109210fc2a1d64303c510fe1ea957c861301b4133969104020274102872884cf01b42d1835f013a17941338db506122b84be38c270402072441b9347077e076c64780b726b2213c6c5816902da15142a185ef24565394927861b1afe01ac26a86a1087d0c266da8ffb2c462b7caac8d8a84cf01b42d1809d04ce27dc03682670612168c04e86070ec60c6c91d83e3077e0d045f68eef0d7708ecba3914a861302747fd962311d6179491d8c6f2ab23112133c7e3054e01b41af809d0bca080418486bb0fe6072418c9519016e4d640b494e500d60efc50582671caa3fc47094267906e0f4442786d90766099a505ccbf1fe2329a3f9c20116522c8c0e4883717ca3fc458592eb15fd1aee184809d00da08043f185e50ec60c6c35d935902d253941df83412cba3314884908c8d770c6c3b181c9106e54641e8884f015a0a5437983bf06821aec857441d883603ac3f9430980da02747fd96232d920efc1848e551c1a38ac0e4883725d50c26b11810b013a0c6c20e8e311c2633140e4873f25d6442418483c90729107604e85e5039220dc9ac939507a6282c20e49f7a47631a45f28d170bca14d46378c51188a072441b89b98bfa52e2394d23b15391c5e39487168fc701b404e85e50fc6338c6da89b9184e0804b8d8b191b163fc456f49b9838e5f1c0ed8ae1017a588c6c547e380da168c04e87e317ca3fec68b80df247626e410093569373041454e8c0318a202d469447e380da02741ee87e3136f080486847e38fc623ae91d8c688fc71f8c91d8c0318de12ec54e47e3ac4648ec6018c6f1afa3112036c06d013a48b46d4406d813a01b42f2899b0fa348ec631476d87aa1faa0b9c31b32b501b6559809d1b5205cc0368e4f07aa20fc5268a490bca30fc0e49519015a4d640b4876d163a559c70385f72d621cac43287ad0fc61f4447594e108e261242578ddf07ee55ea475ce49163a3894075873f062e27da3b6c1ff077e4f3c8578cb91bbe0cd4724995f0ed91efe8ee909e82e702742f2922d032e3464b218297163a07fc8ee90ac80db02741af85e50a7e26e41538e83245a3c1c5258a472a32072441b9347154e0f449ac80ad109e1efc1a582950db20a640b986f31d8226dc05b83bf19723b543b183b30e0a099c475806d11053b561a086bb23553b0604e8e830bca14fc9ac8837109e3c1ca8c80ad245a291c52589b9021607fc1df8cb904763b04724833528ce4232760c6f908393a0e04e922d187f0c544fbc3bf197126e604e922d1a3220dc58849b7963a266e2c593a4933303c420d84e129b526462f28b19272a4caccc0892b2a1e4062487c50327b1187647095e68a9b512438a93b087bf40148d4917a813b4dc404e439187860dbe0f68805077a5eb2185ca8d181e5cac60640a5807a443c06d409d86160f142d488050c0e179429f83c303da4044a5287390ea21d243a683bd24d20274319801d001e084410a864523c25eb4aa183910f5a209c3f883df0f0a1e2c05283350a9a0b6442d836f07ee12ac23d861d08be118c2bc81bb0baa07140ed9325121e270c4dc891109ce420230ec5e5235a270c4dc95eb136d153674182ee814b0f5c05243df8c8a14fc31987f1042a0844007801d0a9a191429f86330fe21eb48f082150422003c00e80170f3e0f7c175861d01b656a404888e113324f244cd461d83fe57d40e14391842a005c4168d790f021e242dd885d07b650cc1c8454d8e3e1c8442c80e12a8209a21efc2150422003c00e8269189a5a8c9784391842a08441ef90fb0721027618583c303da529480883c524d20ef43a881890e9a1d2439c85a9100a181c29f97ad2a8636cc41687ad26860f6c04e87850f16029419a836f07ee1534b91867119b20024c55846329a9153614f80ad07b6153417785f98ebe561c8e0454d87b61ce429f81eb03de0a7c05682ef2c761d7c049836f07ee12ac2fc85d51e163b547608f0d1e123a1c12b8a1086df1794ba0854d02ea2b346a98d2f2932321a14fc5e52a31029619c829f2bba07fc052812f06de54a2052c1ff0386563caed8c3f220502761ed954324d21d440c4874d0e9207b4303861d29de5d3c2c389f70e4617e40528991013a5c8c9548cd90012118c215409d9f4a17540e781eb054a0b9c04e9415007a50027d2d63b08f6028417340a583e202924fbc66907b6550c14f95dd0e6a27dc96e8fa5094a3ee4a4281c2a5bb06ec0f588e125ba579a4fbc18903fe54a4c6a815703e24b7230ec9f70c3a55b43af800b2e45) (ReplayFast.packedGroup 6 0x182429b859b0fae5044b0a8107105a50d40cb9270990b4c5c1f0898f07862acc1e281ff213a4264b47823b19092ace6ac834715660e5261fc2ff22bd303e6c3823b19492d2626c86129157072456588aa93cf13340c44917922e279a559c23b078a32ba530c2971a3929767298dad30e235a24f3c47d000e16a40cb83c503fe29744248a6107de275c29b960513430ef430483e52e8e511484889e704762682530c1ff078a16a423e85ff1aa24a8c4de8caf300a263a52ec1ff08fa297453083ee94bb07fc23e8a5d14c34a14be24a5d9b0a26f4237898f078620dc4c8d3751ab117fea0887d70bee20fc400915b10c117f60b487ad30f114d67788daa88df26f471c43ef937a38ea1e9cc451a7631421a4c3bf07ca62a4ac180f7026204dcb31817f04224f7a003c7d5000d01b60b481d4800f001c1e9846f26f20f4a003c00700da0d243ea8ad0869301b41a482050b46511c1a482052f8901b6036988707a501b61a485a306be0f4c003806d153a080441c9441288e2ca49bd83ee80db0d241e9800700da081429a83e91072431ca208c69276e0efc1ee8bed066a0c548584535869208142d1806d0a6a149c30d85c11cc216361da83e48a6b0d24b6483d3000e16341da85348b1b0d24102806d07260f94c5495830b1905fe102819726525b240c4817e8b1b0d2410283bf032e4ca4b64818907a6001c036875d086e16349ed816929ca4f3c0358131276a04bc366941d216629743b590b88b1b4cd461f886c8a6b2b7c50a8d9688d332e456f443d81120cdc53095490d8211a21e9c06d000e0f4c63881c7087a4c946b9443d800e01b41e98c7124760ed46db43d38bca46b41a4800700da07241e98b2b0b46080421e8e572df6559ca71443d8692001c03682010b460f4c59581c91ae617949ac956702d23854a7285ef2d7648ac03583bf0c3638cc6f58cc709aa163421e43d380da001c0e48a6714d20d242f2853504065b2471985fd0b46588ca71846d0b6e20dc9ed8e5b02d217c4a7299090c3505fe9da802502fe53921a4cab3000e0d243ea8d6486932acc00385ff163a0d241af83d3072611ba2ffc349000e17fc63186f7838e5c3236dd62110da389439c96888bff0d240038839039217fc2f285352882392467987390e8a16dc4c88e2487a72acc1a4800726f236a21a4c06d000e48b472840078692001c36d83c30dee0f4c0e3932507a6436450e85e524760ef4561997f1a550f4e3ea90d9143a179429f8a8d181a02dc5a4916b28d6302c1e9850f24be303a5a4cc1926f60ef460446f787861b6c00385e50dee53e437b81c7264a1bdc1de923b1a5d1bde1de922d182650e461146db800e01b436d418d838e363cab38ae4800f0d2403686f715660f141e183bd19164fe42f28b49235a17fc2f285351a5e321c4e089c50ffe4aaca3b81c910720f440c681930b6e559c0eb8299000d322e9fc83c319ce322c1de8ab315ba50e45664c8b8786322a05ec0bd15f5339e1e18c8b0faa2b52645c1970b5218240ff83bd07ca507c0fd85c10b9a174c6738721066a217441188272f9a161c95287968def0d2429f86f717ef0f0c0cb8201277a17040fa99410a1e5274bfc8bf929ca0f145fb46f780da0f0c55986f6918b0724bc98dee8def1bdc6b383c5077a32ec6458daa8def2d241de8d6e88df20e40e485ff0bca14d4a1286f719e6076c3fd87410e8a02dc05785b708de4d64462816d069d35bea858d6726f634ba69acdad047632f266bc4ef00de048a647c6bd27f5304605e94049323144c07d846b099d0fbe0e488310bfe179429a85b71f3a3bc49a391a508fe0fba1a4c06d0692304469a8cd733160f0c4c88d6f191e48f26b7cc152f8e2b3a69ac06d19ae453436dc3c3077a1b6a66bcc1127f20d22608cab300da30441de8adf0786358c6478cd699c70f14bbb4cd7a45a3932608c3c300da45342f2899b16931f546b4499199c631b2496cc0f0392140c3d9d56718191b6e3d98cd70db51ece60d923b1a691bde0e48839079d1b6e3ea8d3487a73044606434980da264437b85a106920f4c72c8b250392179467981db2f8e1d1405b8c6b1c5a3b5470743d386921bdc4c8806d0bca14d441b81c90db617fc3d997f307a51ece03689910dee0d2436d950b07862b3a36dcb2706321794a87934718da1f0449683b51add0fbe0b6924e87a733cc0ed9347016e1ecc2db83d316920fbc36d91a50ffa3f2a1a4c6f7132201b41a4914d1bf13b5610096ba9bf32cb40e4980d27a63b54639434994fa1bdc4c8806d06923b94be383c31bf13b961978ed5877a24b610083e5078a0d048584349932201b449685e507862b540ba83491d830ef45724e99afe6078a741c587261a64ea6fccee518351bde1de806d13221bdc036922d1b564de472946f78dee2b7c9168837266a393237bc5e50dee0f0c1ed97c51bf2548474c46f787861bdc9bd8e829d333a649e68fd09d3324945664e839dca35a26fcc5e51bf23a64a908ad49bf34d2c6b44db595ca48ec5504d29868242ea4c8c3bd00da2644662820507ce431c4ccc3c307b526464c889991a5135f6a1c8d669a5333141de8d289ae30efc5f74d299a5250fc4358daa9a5348b46324999932201b46628a7d1332338e91d923c93330ef44cc499180da26449168e52932301b4662899125f631b24c8c06d19c6))) (q (ReplayFast.packedGroup 6 0x49549fa8c34871310ec1c4998d18510e261c48a7d185510ee1c4843b331a5b1c63944b7840a5dfa21dc3890bda64dc2d08849096e1eb499d843b321a104221dc5eb0bda123442687410b6a16c476e81db109605a405686f32d264c441fb843b187512de2f588490bda180c97396b702d20fdc2fe8411091a64f43a084010ffa16dc0ea93db08d602b442786f3087710ec4878c54887713ec20d946f096e04343b2843a8bfb4b9c0c081692d6e17b4b11820528263b6c3a0929f29ba18bc37c922721824214872993d06c6306a1c4c5ed326e0e22234c3bd072211a419080070bfa662ca9545fd9842624c9bc8c5e8a6b0f548f14469877a0e44190800708d214d491d8da3318e369229ac469100a0f0c0f688790e7248ec6d18adf06365f1c65a891b2c4627fa234cc2118b2317423496c718bd11a662c8805078607b443c87390b420c6c65a89ff2c46577c512891a87230c841c884690a6a0ef4a0881690bfa547ca088169285226444978719132a64f44b94719a85258543eb83c525520fc42cd93e90bea4e2ca088719036a4f442dc85cf0ba661ec1f3886e925f2644a088169183664f460445fda82205a44c885fd1b2a60d2437d0d520fe0d8c85f45fda8522644a08859b1846304c0da81b731de0f9ca9d4535872211a41908007077a17f42ef853529f217f429a98932a6514d64de85df184214d462f87ff266a62c42da891b10de601c309873917fa135419a87210f3514d64be897f294e62fc770934488d30ef41908391000e24bc29a846890d705a465c4469932250440b489a1306a21ac23449a1984664f46334991ac2a50443eb859b0a6e181c40294a7315a20b41e281ab24e24b22497c5fd32ee26f42ef8b1718b110465478aa126f62a7a1c8c3bd08220e44a1f81c7318e4ea46d543918822071c190839132ee4ea46d64411877a0c841c8892f06421042498c51f162910462ef83c5132210446148bef047624c2208c5df106210424c8c3c50bbe30aca068bf09263104441893a1185124be6118c6526f6319a48bc1c7247634046c9491598da27f463547fd98764dec60e47fb8bbe2c5a3a0cc490bf74dec60f440b8302102a2adc8370392177c2fd855a8bfb315c91d8d9c845b08b4175432186424fe41908917000e0804999932117ee17f472387fd1c7d17f648d87412642246c2fe87fb01d638823fed51b28811fee2f581c92a3665e40ed89ff015a17bc281955c8e8320c4a208a2b14520fba2ffd8f3248517f610085a11236391c2fe8a1d1db245244ff8e211b923d546ed45fd8bd60804720848d13fe48acb5d8ddb1c42558c9fa4321800e0c842ff85fc8deb2bd448d45ff93220ef4a08886907ca06d486b45fd864233ac48b83210bfa2c3c2ff83bd1b5517fe1de89db13be0fba2fec3c326f635f21f7c5eb03925fcc41c942528824d1c67981db0ffa1fec3a080b71f9661f21e7c3bd12290c8648b800706420f3c1f785358bbe4eeca0843ef879e0fbcbdc941102d214d42d9d3db26e90fbe2ff8c8a879f246c1e783ef316238ea1e7c91b15ea0f0c98b83e11566263a190c91713420c841e785b31d8262c41de8db91b1e3bc4bec81690b224c446c145b3922e268419083cf032e16cc2ef83c32d1e62c46ba8d4f26b217f49a345b38bbe5a3c56a9285160624bc2d943cf93420c841e78535877a36b21e7c39307862972190c59b122e001c29a85df078607b437a83cf14020f14a52901125461d4449883db2f8a457c0f7901301d60bfc1908d98926307b4a52874d0ea2201457189151b664d1c3d6882c879f0f3c1de85df2a422b7a1e7c3c30bbe0ef40e48ae315864d1c778883706ca0f3a37ac3c303da166c1c986f5078a529480892a312620f6c2ef97c503de404c18c951923560444552c78b23cd24c61ed915f2d1e2a9237ac3c30dea0f0c2ef968f2a42503464446f58bbe5a3c5678ad3272a22aa29ac9170dea32bc1e181ed0a6a2804a528dab0e721d440e485eb03b64d646c980b702d203ac6c3931127ea35ea29ac59b077a36ac49885350bd6361c0b497fa99c71eb49b34caf8dea32bc1e283c303da529439c875119c632eca4c8e2699c70e4c41b8aa726ea3c0ca4c8d52998f1d44a524caf922e338c1e18e6c8deb245c37a8b0f877a2b7237ac917163e0e4c48b83c30de9268600389171236268457ad8b11379268600389a1000e0f0c55949318bd22b7c56e848d1b5524be498892f0b364e94309859109aa136457a947d161d16ce2f48b17164d11ae29b85b308d6369c2ea448d816e1234bf74917800e245c65782031e1e5fe49c696c9198e453471f4cc7906229f4b108e1a995f245c0038991195e50440b48cb9198e58541f8886903fe0ef44ee83e5147d331ea0887ff02d240a2662ca0b193532e62ef9358995f0f0c1de83db03fe21a4cb845b78b820714c17447f88fe16da642d367070a29aa4c8c99113430ef44c7499199d60f0c41c8990922f268448b89d784064e3248bc9a12ff2001c48b89d71c8227fc78793951c8d275e10196c91e1e5fe4c8892770b7e5f1486883831c6926860038c85197221244eb8caf0a6e166ca089615009a0f140ff89a0995f0f0c6574cb9990a0f0c1ed83bd03fe65c2657ce3b1ac25a3c1de8da48ab74e9c2ad85b72f9e3e72652c04f08c5321648b8007198a3214645c83f100a) (q (ReplayFast.packedGroup 6 0x1e5a3e8d4830fa242fa36dc59d053a027403783892d4e2044a258353131a286cc42892687130a7410388ae853b177c04e806f000e0e244de81c90db6230c62d81ff032e4ca445594f31c3a1364442876d1a220a7414b831121365a043c890a4910b02741c4806f000e22146d086db0bbe26f40e488c318b607fc45594f308fa35742d98169279e5ba454b92c2918753e46808e4529e638721c4c06f110a0e244618183077e4f3c9d385610abe164464e93d71afd230e0378885071216742ef93bb06d51f464f1834713910e263e8888507c601bc04e942907123c9ca4194f3002e085c00e898d1436278c4e4810901e20d1c8064389839222142ef8389267e1f6a442c06f000e2214cbb8c5b03fe3544455c0070bbe01bc66648858336027444281ff2c0a22ac793881107c25494a2248ab80de22142ef8cb902d24f3c20a94431bd52246a2f871c910b2244442881100de066c2ef9977131a31bcbec8591186e5c7ca398c5116923112442d9771109224603781c9013a224479394f306a626346808a1a912365dc2ef806f082a31c2442c06f18de2fcc63847db80de309cb478c168fa365dc037898d18de4e9c2ad85910fb6311236dc007137a01bc2ad8e42834f027403780071c6e29345248b1d034e1b6c3e883531ca2621c63147d180de393c41b85eb0fa20f6c04e8b111a320cd446247d1876a069a36dca49149a07fc51f83e11ca220e436d41a780de36a43e8806f1b52001c71b859d034e35941b581690b65069e0ff806f000e069c71b48739372158c99547fb8c0a204cc1e47dba8e630da3e5d5972b5e0baa3bcc08129791d069bd8c6e810311d498884010a2e05ec040472980de48ec6c5471d832e07fc9948e6886a72044a24874d0e9220fcae0870d26a64d049e883532fcd17f6628841b186d133e38e822c868b07242f588371f3a0f44696884e834f2924526819726521674a1481831c9e070c55393b5068a517a04ec06f013a069c724806f19d6395a0d3c09d034e133c2fe85df156d17f62ef806f32ea31c2267c06f1ca24d3c63141a7813a133c0d3914d0bbe01bc394806f0636299c53480070c2a07fc1dc83b5147e42ec6b9833b21a20e741699359218a0d8484441a7813a069a267c09d099e0f9486b81ff0bfa01bc394c891165517f603796c711222b82267c06f1ca25b1c6d443cf8e522b821c4c06f18e248ec6db430980de2cac5f98b28853320fcbc288110336167408394290a6e4cc4a7087cf19890276037809d1c92177c14c95b518d10a66037809d1c920e2456f806f2d1e35ac2ef83bf281a32fa04ec00700de18542ce85370532066c40896a7270e0e243a0809d0612177ccba806f0bbe001c30a93a50b22184c61b84e52e3e3142184c5f500de072420c85371496291c5248d6518c65f1c6808b1d03ce47cc71280e501de03b42b0818b266210946ef83cf02d205c477193650aa622143e783f7112e53843248477099e135418443cf83b24f6c2f4970f1c0e33d468c409d80de001c30a8299071207242ce85fd0bbe02740b492d70bbe01bc1e797fb18dd0276037951f013917f60378c631c9e5f6c0b485fc8e830ed414c4389876a1fca190c19b10e50a66003806f0c2a0e2403780070c2a167419094290bea0a642ef952110d60dac38ccad12d1e2b821b5c19703fe48ba14cc06f1496291c6b28da92b9616cc9ba816b02e20c6c0b4883b107a4d941ca83cb0f5a08fc11e830105320daca2c86590ca61de2190c06f06425f140ff87190bbe4e9444885610abe2b4491b8ae08e3301bc6b28e4f30e236a2190c06f0c0e001c30a859d0a6e0d7c0c185fd0bbe548419093cf03fe0efc36690d121c65d1c1bf93a5213242242c8825719390c862ef806f000e0c84594847d115517f60378e4f0bd620dc64b93470723338c703438980de0e242ef83910bfa65d461345fd8bbe01bc91d9521153a4e942c88613186e13c4a398c44879f01bc3fd8c44872301bc4c6923b13c50e260378c63247636a2190c06f0ff62bfa0d3c06f1c924534728418d8fae42acb0a4123af065bd2037c00706420e440d38389077a533c3eb87ad143a063403781c72676048c9d485fc8247071c81293a91b1901be0c68869299e1f6c3e587d70f5a5144287818909aa17b49d583c321b228741e78469078a4cec61c8bef00de0ca409144698e82311a0c6c6030a6e533c3eb846928a2143c2f693ab07864e3486c8a1d104606d4c2a9745001210ac344957f24760632234d4510a1e062426a85ed27560f0c9c6853721b228742d08603078a0e3ca6797470f961f6c1e78411100a07b4a5297870f161e1c0dd88e112d510466248c3b1ebe31521e7c411121620140f6978687130ef486c891b2f8e0e2461083cf078a2f9a1e7d0d9123628744ff937b0652495c9d58cd718610e2686c891b143a27fc81296ad18bd069e1de839108d20c841c489fb2476069c1e785fd0e320d0c0e385a11b2a05a4a088d992ace4cf238cd98d1b7117f62f6990d331a2b8a1e7c5ed13226434be38ae2834f48ec0d383cf2f8e10eec638ae4879f48ec0d381c7096e631c6808d9a834f071c2f69937100a07b493b81a7299e21e4461990d2f8e1f2c1e794e115b10e261c4843b331a245221dc5ed326e262c4c4880503da533c461990d10f21f2c54d873929c2313c075972b1886) (ReplayFast.packedGroup 6 0xa746128e1287df0fbc14a809d0b2e01bc10087372df648acb5d84d5318639546f4841d1c610c86075832087df0a5424583ef097a01bc47597c7013a01bc622846b17ca3ea4a288c510bfa135470b44bd80de48ec25e8c6e87df0fbc245809d0b2e01bc68b88ea88d701bc3a08c7087df01bc2458295065e48ec04e85970bda577c62880eb0e7e048428a83ee81d303a42f581c7308a50bc235884d0f5a16da25ec5eb091a3112245c295079f01b403797c7184d0a5614a809d0bda6434036806f079d10e6036806f0e52311221bc38107064b9a1f7cc51186e17f427084bc872302dc27a81a78bd2069a184c5eb038e4cec3d693c525cd069e245949303a901b604e860b00de001c03686150b46069c6ff96fb2c4654ac73241a7872201bc0368007013a316c0d38e43146628bc184891b1eee0fbc722441b9ff618521c8c00700da071c1848389aace246a184c00700de01b4101c6151ff60272036c06f034e0274036830928560a741018e55229a3ddc72d43218e8a51dc43685670b6212fa184c1a700de0a7463781c706124f4c5944309813a588c036429db1860272101c06d205a0272036c09d034e01bc03698c31c2501b6037809d034e0a740d183090bda17a40368e5b102249e41018191165101b62f4819100da0a740d18309013a17b40378321102249e41c4820387c2068c101927b30a64a940fd432193ae2caa036c29d0612069c04e806f0642396c0368e148643068c40883e125ca5ccc2e988472d8207f2036c5eb013a01bc19080b700da076a190c5eb1f622cac40883e117ca21ec78d8b0b105e07244dc429d813a069c037829d18de071cbe38b291a0212dc718429d813a01bc14e8c45038e5f1c6808aff096e37d214ec3210bd60e4420d848d0539106e04e806f07130e24591439186420274037841b071212dc1c88e2a88370c8404e806f18d20e262f58c970b6a0764c1696f486430c2404e85ed0b2e01bc1908e15188a2f947d488110c3237d46e184d501e2106ca6d83b503d90c862f58309064206442f5809d00de2cac54e8be5038e2c2c41b887286431d5c04e4309852a069c0378309071220c419094411c190e26637934f1ca90c862f4806f1062325cc638c6886130a5404e81a706121d5c190430980de0c2470998c718890c860d3806f1652631c54e43098bd2027403780b72f8e076c637806d8b6a17ac036931c852b64d404e41a7813a182c03780070be2069c30a916b0b461864a238d17321a375c26a850f1cca27fc48d94d31c39069e04e859700de4fe414a83092c46345c1c4809d0b2e0c240d39311052a4fe4b4985f10c32577c247832102c3165c29b85f10c0620fc40893872f0a1754344816107a710ac00981d0861350a414a806f013a069c9fc85f108720f4c184806f013a069c9fc8295285217c421c83d30b2e3b8c97396930a6e180c30c974307720d0495492632f8e31c45f6938711c21104a6043d3ad260fc42cb85f122d6374c007835324f90a56037809d034e4fe42cb83d32c464c4468b855b00de0a5403797c718d230dc39e84fb0efe0ee436743d380de02740d393f9285217c41e984370872156e591934f153910e62cb83b928260814c989402886f0a74037934f2882661462243d380de02749fc88690be25e74c8680b316162a741c8c0f112550e265958a9d164620fc4088438864301bcbe38c70861317c4c868b2b153a2c8c4948aff124e20fc40881c71a260a64585429d80de5f1c6344295877210da0d3c09d0b2e06d4a2340b380de4594be3806f07a5027603780b30642394441c80071c6e0c24a148d65053a0e440cd80b3034e01bc1908e51000e38dc18485f50392167429b809d1dc64d943e7855b2622377c38f8839149a29241e88389052a389428287fb1f9219243a5988a8ab701bc05981c90ab6069a1c8c0b3034e01bc0e483910ab7559c7034391800e01bc0598e3702d20c847288839061217d404e871f03aa02b4c2896211c490e263a28a36864301bc05980071c6e0c24a14859d034e2934524809d107e0d4c38681072b960f5c39098ad26a651249d881c90796559c14a988b1c0d0c26184806f0166393c2f581c9000e38dc2ce81a703b64d1c05b8390861301bc05989931c9d0a7603780b326ea36a2059c007053a1bd418480b328520a74190886b3162177c03783892d1e352c98893a50b2235021c4cd8b26224e942c88d7e864301bc38c40b3853a01bc43583213162177c04e8763000e02cc9d287db1c2502ce0e485df2fe662c40ed80b30bbe4d640e488371cde4d1c42793751a650c862ce85df00de2ca4bfd855b15fd0c261da806f013a0e2436d8613316221ac18483e1102218242ce8537053a07b4190948f0ea217fc46f93671c2663346fa461390d60c24408806f0712065c14e85df274a184c2c88af126225c7c57f84d916150c2636d859d053a0c2443598b10bbe01bc6758e5b2ff6385236dc389267221ac36d8ceb3162177c0378e1526222bac6f546db80de0a742ef84151655020638f85170102659a1c4c6db00de0e242ce829d0bbe1f440c19977153a31bcc5897fb18891f6e98888dc8fa3177cada87da8db70a741039773071301bc36d94290bea0a74103859d013a0e2430397af107e161440590972e160d5c3e88877197205a40e185532db60f1c14894c532c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc2604e806f0c2a0d7c3f6806d0402433c3dc8e4717ca6504a4e8e1f09aa3d7c6ec429980da0274037854b02e503a668b8c6a813b01b4a26809d01d250a40368309038e382c1c88ad51222244c91d8ac305324e3a1c8d7c70613027407494290b2e17b4184941322d60f3cc9a8a8d24aa0e4460643cfa7f23052184c5ed01d250a404e8309326a302cc8683cf15190c2604e80e928524fe460d896f12e20c2460a409d80da5134036809d038e5e8420cc7ad299d0586aaa8ade813b165c2f68537013a0584a0999351542072430c9255152617a42d98a8f270e11049e2855282c3027407494290b2e17b4301806d00de058420c8763326a12dc41f8bfb0c32643484b8c9b1522242c29687cf0d3a0a641ab91d5068e2a3a25bc4b71541184634f97088833027407485ed326a643454d8aa1121a242c184c30930e5058604e806d0b2e17b4b118d17016664d4548869d0c32577c26a9709152902ce9de8a9a813b03a42cb85ed0a6e02cc1c8993502c2495404e883f0b661864bcc8c1f09aa30f49c3978508321ce4a8141618166165c2f68391079e64d40748537185a30ec2d98c1d0c32577c9c3816109aa30bc20c94a88b6701b42d98c7d02d25204a4540b381d202cc92a916b0c2102ce2cb80b32f3a577c308d935184a310a059c10b01d2165c2f687a7326a184430c84d501661044184c83f061102ce3d39935016518462968ffe8167062403680e92852165c2f6861107c6186426a80b31c2225dca4147a781d2165c29b8d170f4e1f6c636883f270e0584c3597848fb703a499c87db1c5e01b49f683b919851e9e07485971a2e50a42f6861182164ef4636995707c604143d38611201912de25b8c3b1c2226d462a409d813a01b23fec31b23711f6e37a8de6879f13ec1e747d183fe28fa3e2c5e731451e8e12a92de887700e421d4757866e27da343c6870f451d063268ece8e7700bc46b43fd8ca20ff239bc095142110e615d84388e5304dc95a457d8afa4a6a38cc25d31a11bd6a26806c8db700b476346cf890e3b32340c8031d7d184e0928a3a8bfb04b466e45fb805e453a2efc061313516de329913c8817167420545b1809222522b3c50b21e5156e9cf806c80df205c037451d8e9a1d243a881890c911386a5387490e9a62fc0c4931a897f04dc9df44bd8702332a246c62b0d01122e78f8af888d7181cc814375904e0dd2234c25131c110ee32d87c4800f14740034439812a283a20ec81713950fbe33c88c6871b35346b68d43136a3552074c0e92719069e7a3995302263002074c06d289a08040748757034e630c59697c718e50e26914840686874c441c6936284071604406947e834f03a40d382010306080c1da83e286133ea45f285971a2e17b43018537270e5e143a6842b0012004cba298ed2fa90a760878f4a84072f940c48fa90b2e345c2f687e71ba6003c6d841a781d23ea4036859717ca345c40b81b50bda165c301853725ce398c6e994cd10160024215985481d3080407498c318d60814be38b2481d3080410180e9040a0a7418494510bda165c1c485152f32069c1a183911bed0e26100820301d2081414e830928a213540e3806d071236548f981690ac251949734389879e37b2184d45109aa17b42cb8391079e4d2214ecb2d1baa2a7a074c20328a2080410285ed071203a463b87ad053a5f1c2f5806d091a135440b83ef0a2a17eca71429d853a48ec1848ae4853b2a849bd8a8e81d317aca2884d50b2e0a74246841d24760c240748d8e883b17ac246945109aa11a492a83cf0ff90a7614e923b08750e261da838887df17ac20e43898bd601b4101945109aa08041028597071212341f783091c2203a6aef9255061217b42cb8603079e03a46e843ef8bd6081410082030712123421c925507dd10e62f5806d102e538cb6a8c0c87df0814100820300da0e242f5945109aa0fbc3dc841d879e21344188c3a87df29f47f143cf80da17b42cb97c8871301b414e83092e0a2b5214ec5eb00da2a34b6a8aa08407630c1018201040a0a74be38205040201b414e85ed0b2e30a43fc8391188e4e5c61c931108024d8c28a81b33016118a14eca9f24762b8a101d8c30402081410197c7040a0804c61806d04060cbc29b8597270e10642f68391188e0a7461c8515083e04860908c52853b17b42cb869d09f62082101c06d153e5e8c10194d70f5a17a42b596b716024e5c2008af2852b1cfc2749502840701b4bd187ad27764b9a0d3c06d0bda165c04ec8170722538a036c06d000e01bc04e817313fe07241c4800700de01b410141738b46345c30a40b3816e069a036c3cf052a05cc14e809d0b2e01b4a23979d040202ca036c3cf052a05cc036809d0bda4ef41f743cf813a0a742cb931902e608041e7406d80de01b46128d8a82e70a54085809d0b2e01b40378d1702e610741f2843907de08040cb98a90e6e5aec85890c72626040ccb5833f0582018486990cd214110760378295013a0a742cb8d1700da17b441f945124aa577c26a841d08d6282c91d98d7277a305c1f1888c88d751443f29307092e5ada20ec06d00de2b7c6bf841d1b2d10e66db8adf107221b4c43873b184e3b546cb43ef80de48ec47596c718e10f3e21c82950216027403783cf07de48ecbce8c0287df0a541e7809d0bda165c037839111d50a7614a806f07de) (ReplayFast.packedGroup 6 0x5d46d595672d62361a0c8c34906be1d8c04e806d0ff206444d58ab90392559c67c80b313ca0f620c8c349060e5ac4c9f91072852175c3d6806d19c2163c48d819113fd0c1e04e806d0ff20d241af876302e60c1c48f8923163e544c5538ef11f3a02cc1a58031016222a2183c3bf063201b43fc809d02e60d7c3b181c92ace02cc5278a511976382411d94ab27e20e546f08ce1103e0d2c1a698410f5a1a6434d8e2726c603ac2378317060e075c3a1920a8167072403685eb106e544c0594349813a01b41a489ab19be26bc66783d70faa6564686870d07b10d260f6809d00da01bc1a489e113ba34bc2a58175131e36ac2fa8721078e217419987ad26a65a5440d4349813a01b41b68349159a270c4e381c92ace3524c0f87ad19c21654c718d3d08161de21c6c59d0bea16ca1a4c06d00de0e6418c838d06910e6604e891f12460a621c6c7f906320f1c19991b3217606ec0f793ff2f7a0b7c886836706c2522c1cc436d80da1fe404e876306da359c56685eb106e544c0e48cb086db0f6c04e806d00de0c7418c8349a3560ccc1e3431db2b22c7a185c3e500da02746d68a5914aa0a646b483bf1b5a32f469a94ab1bc6169c245423da6ce4a7a0b9c23d02e50a663dd806c83bb0cd406a9538832703dc9af417580da5fd4737417383260e6a059cef11f3a410c42780310f6a22c204ec06d0166382c04e86f7016503a628d8ffe813b02cc07481dd1ffe05cc41f806d05321d8c0e385f102ea0c2cbc28739013a0c741a483d521a23c4c4318617270e1c54344836989821d6a1a4c7632fc62b1c9c797992ede2b1218ec503087e4e3a04ec0e903ba20fc18597850e7202cc7ff84d505321d8c037809d06d217940e3884903c60cfc8b483272302076c159877c861702cc14c923b02e60c2c56b817515860784074876300de02741b485e5330230441ea8d80861702cc91d81730b46071caef8ad8853303a40ba817303ba20fc14c88112f0a0c2c1da8ace86171ce40748fff107e17c40ba916b17ca146cba78fef158a2b24a588ac6853302cc4fd80b301d23ffc2f888490a360a64c9f81e3038e601c91d8ad6853302cc0ba923b158507760b980b302ea2b541da81e11b6905fe260938682e75f1c059c6f501d217c4c8680b2816f51b487094e4816703a42f8806d02e620fc2d193f9290e135405b81c902fe02cc0ee8a8f2f0a1ce4c1383b915110776036809d1236163c07493f902ea2a34b9e83bf151105fe0ba8a8d01d217c44248d17327e2a4cc0381e2816f03a40b985a3290e13549fc883f03920a640ee978506321ce4185809d00de18542f280e90be2212474c81db07aa10fc05b886302fe310a185c0e902e620fc0ee97850e724fe40e482990632027403786150bca168ca4384d502ea0f3c0ed80b7181a1dfc92a8bea83bb0274037817303920a6430a85e501d24fe41f181dd01d205cc9fc85a3290e20fc1f1887d277e05d480a80eb12590a6607493f90b4605d468b87b3076a03a49fc85a31a2e2f9441f85f1290e05d41f1887d0e721e0c7f7830a83bb03a442485351d3105fe379877c82e703a40b993f9154105ce0b980e9109202740ee85e50a8505ce074817f02e605d414c8ad507aa0efc1a0858d23450a66074817f05320f5407493f9053f0fa48f14299813a03a40ee85e50b4617c40ba806d18360f3c0e482010c36076c26a80b71a9e48acb5d955f063a355a0bfc5a301d245ac68b93f9290e2a8426a817e83bb4fe462f417f8a1e10420b9c31b06322c9a074c6f500da05cc705829902e603a4036817f164a5dec91d8aaf07722b8a0bfc0e9053205cc036836d038e2f949bf81e682e70a640748175083610741a4817314460ed460c417382ea0a6403680e9083610740b98c1918d60a7c6144173840a05cc2f2806d0b1e01bc1c69413279e148c04585c102d264140e481dd0a9202b41fb815708c60a341e3975702f205fa1c6d6c92c460a64036817508820e3425b83bf1b8a373c64f84db0c2112de34e831b272e60543fc8d9888832b7c6b68de5077e52ac6604349840a31cc6ba8e59077e0c6ccc18cc9076a0d2220ec17500da03a414c841b15a62cb454f8b252c5a2b8c95d83bf155d106e7fd85a3165a2a7c5f28d17032e080458693bd32822c04a4e85c109aa11b457981f501ca51ba1b6ce0b16590a7e95d8d7081d35f1c07441219e9e418c08d8fa081d305cc14f829906da07240ba8c190bca01b42c781db016e168c62380e902420ed461441218bde0c643fc881f2e7a4e5c3498bef18725bfc28a812086db0c642f2836d0ec608040cb85a302164d640b48d29077e658cb01436dac5a072410085e502ea0274036806f03b602dc9ac836d1ada2b7c70783bf24563304a558de486db05a4a7282010b46345ca4e836d28da66621c8c4e91bf50a7e036829918e60a7c05b8a391c210a7e14f817285330a640b9436d840243ac86883830fd90a66bff806c82e70274037861502e63fec48d417380de02740b9809d2d7105d604e81750faa01b4705891b2f8e05d60ba809d00da01bc2a5829886130db49de42998836246a0bac06d289a0a64036854b02ea168c04e806f13fe18548b593f9290e30c426a850f1ebe312a0bac06d06be027403787ed07b60c240ba87bd20be06d4867430986be0f6c04e806d13fe0c2420e904318b9)) (q (ReplayFast.packedGroup 6 0x220c45688c902ee1edcbba80071032151c419864d0d2e1b3a059c0b1015e02740368c65184602cc63092bb02e30efc5f440b3813a02bc0368c230ff2544c62b859d0a6e01e454c968b07c607245658bff066a0efc35d8be8816301e405880b282d7022cc0940b1815e027403680b102e205cc1c9809d00da05ac0ba8e4b2ef60ee465d416b838e0274036816b1ace1f540f38e3901ca03c42ce8e272a0e5c848f98f810b7a522c4d8935882e7081c0ac8b1e82e302c404e80af18ca05ae1c98174816302c4036809d247634bcb828daa816301b404e80af130226144c18c131532319461185eb19de1ee43fc8c571dba05cc9e3884b02e205acc0b881b0b6a20d4419864d0b2a4fc40ed8c33047e51cca2c80b1188101e6be38079013a02bc085820700de0c641da968b18460f8c75690c721620efc1c18be906724354ae883d502f2274203cd7c700f202740578c6718260274057806d0a96315c29b859d270e204430389871306066c1c9810b040e01bc18c8e6f18ca0d4c1dc8c610a6e2fa41a097970d3e1eb485a90a30d064bfa03cc09d015e042c103806d03a6075c03c923b1a5e1f544c7859d0bea071c04e806d2f421eb49b281e72ace05a46c381d5303e4d8c0888adf2f9235ea0ebc06d013a02bc085820703a6308c609854b071a315a0e9c1d303ae0564aaa8d6683af3194cac8c1283a7308c0ac8daa82f31674ba340af8dea02ba05ec17906a2517a057c55b015d02d6b029818815f02bc0e980b503fe35440cb81ff00de02f41df819703fe0a9cb4693e300de02f404e82a723ba4d5c41f909d2596608c6078297211502f615391dd00560f5c3df90cb078e02f4857827304fe423ccc78fad05fe04a47f940bd854e0aa4155907d29ee3eb205ac1d3015e075c1df83b500de02d405e94290c2a1794036809d2c862aa456e92bb163502d61538339062202d405e883f3046037c7e940bd854e0ce41888294816b027405a80bd03922b2c58f40bd813a02d405e892113c9075e0e980af03da075c972809d06220a9c19f83d704063f3c05a891f12462b3414c8adc84070a9c1eb833f06225a1c14b917a83af07b4972809d054e0f5c0eb965701be3f6c05ec0b50179075e036809d03ae02d415383d71fb65a1cae141d7959a0c7456e41d3815e0a9c0e981d7040607fc86883bf07ad080e04e8311054e2c8419f80b51fa62984b8e41d7813a01bc726806d06220a9c0cb8609067632f49678ef321765e5c36681ff0f5a169c59081b52a6a60ec25d86c7221a394c3328219140e5ee20e9c0af054e0274530819700da2c442d688372c86394c9658b211c2207fc38f91dd21510646a6e82f082db0dc4a2f40cf8a6e108cb758586815f156c05781912672027468e81c9019e05b41da8d6882db0274726831b00da296c52b854b1c7605b40ff87d10772434485d8cbd05a60e74bcb908906c643120b6c09d00da152c71d85f50b3a393452b81970c1201bc59095671c221cac0e9816d0536378a0e9c5371c9a0d0465e92cf2a6a064e2c486c6819f0ed404e8d69019e2c840ff8335077232f418a90ba819f02740e4806d0a9638ec2fa859d0a6e1c8452d8a57032e1824ab38e11081602046f181931c521fec238871b0a0a4f64a468203019e0734ba485868327027403693ed077232f20c8c0af076a02bc3f980b3813a01b46b48dc71ca502be05781ff013a02cc66f819102ea60a46d54191813a27744f0819703fe4ca4036806f1a5e152c4c7859d2c0a0dac1e3816902f606dc19881d503260092059c0af032202cc3b6966e81670d7c03681ff013a01bc0e480b31d6e3acc86883bf07ba0e041bf83712eee4f3c8189089218a42ec36682d905820b6c8718fb7215a439cafe81d307921b6423f83b281670d7c03687f903fe1d8c0eb81c907ba0f647558ea90bd620dc7ce97d10165075e19a83bf013a075c18a8cbb0bd620dc1a2837f1189075e03681ff013a42bc1c0837f279e0d146f094ab197506463f1819103fe0c1c1a4831b304202740eb806c869302745218a410532358a183c06f078d06460ff806f21a20f1c1eb872121ce1d5c0ff806f078e0cdc86883d7011207740cb9329032217a4a8c9359015a121c0b490db06d64a7c2ce9765081d064604e806d1a92281450187ba815f0c2c04e806d032202bc66f8add15be07240ba8dab2ace20fc6c385f70e560c1c1ea90bd0f5a5e5c18bc3bf19190c1e04e81c915ba559c6c38adf13ba01b40378d2f0a96263c2ce83c702da35ec14dc4fb2f9105b6205859d00da4c449b1808f08020c5a057c191015e05b4b37809d27960f541df8e3c82db02749e5816d067e0a561ee91aa82db18241df809d27960d048d590bb1de606fc0dd837f2e8e3e0c886834522a6095465d40af813a4f2c18380af02d9075e4d489ad0f76333a0b6c09d07322b32057c06d013a1fe40b9884900de0d244e289c11ac607249cb95671a7a352414a8ce1103e1eb4327869526c618542f281d70f62076c9ac80af02da516441e829b07a10a562ae98e3052a494a1a4c06d00de29941c68614862f05a40bd87ad03aa206c05686931e765eaa183c06d013a1fe403783db2f8a46ac1e381b5037609cc146827f04a241847c5915f23d2447c01b80570db622ec44d80770b2a4e5c6708e4b0f72358a0c8c3490322027466f8add0392) (q (ReplayFast.packedGroup 6 0x12ce24186512c6d108e3b18f8b038e182c27f91e70f261e2c8f491ed0ac612cc295810b066a0cdc09b9013012a16348f2929f084516363268487329d158e36991e90cf219347c581c70ac6479494f911f2af20aec4f7962f117a176c46d91310d4d158e36986790c9a00a42438433313e27ac46488d129d6235447888e70e8e1c0435287f70f5e5f5a27fc11b090a13fc5738335066e33a464982bb0566447c8c5929f096247948af865704ba08ecb1b91e91aee024cca683b71a7113fe242811b0ec600a421a843123d247943c4929f23da447c36982bb0cb213fa1a8c097012a0d448c545618c1614cc8f3811b090a157657e84f715cd152e33594948a9310d421891e906ee47922a3c2f50a87404c09390d08a6b0514868451b890a120c8f5999523c914563c791e88a0b04e48684503896a2ef227ac4850eea2ec226dc7310dca570a0a0c14121a1133e18191ec89772eac0788b38896f052c868447f81de462a237c5fd23c5110620e848323d6582c8f2443f815a47ac178848706fd108e88f82bb2b1d1076242848723ce106e22791e4882363048f6440f9f16447cabc82550cc23ed48af4399890a0e621e8d1ed1dae404a1e7d18b050209d4177915f2b6e0f2617f90128767025408680be8733046c53c438d873e54c21c4c09b20250dfe94f91e486db30fc809436985020a0c1a44353811a5524360959086a358c480941c9898a49ba0e3c1c7136e07243f581c68393071c0e490d1062f07bc8f141c9839246ac53f90130226043c7c58fdb007a086606d809f280d07260e391e306a2071c10c81c923c60ccc18b83e117aa20e44368305074a457a1a8d01303de43421a6c2fb22bd07260e389b703910d2e8af830523d90d26c7b91e8861347b411fc73d047d076e0cb83088393071c5e78baf0392076c18d8b6b2356478c1988317229a0f845ea41c9838e43445e78baf14fe13d48f385330392169c789819726621fd420f821912aa2564a1891e317aa07bc7fe880f101621dc9ca971717a616f4ad0430bac36372c2768df0855313b457d428d84a20a34145827f04e647a47c5911f22be194cb1a958b2c110a7e3a291ec839314bc8f38b070391071e0e382a90616071c5d7829f03964344103895512b234045dd92f529e6144c2e7884503da211c5e997212c261924c67971b0266049c2678b6a868b34045dd431d85ee462a185c1c7167e0aa614f8be51ff60aa20bac11d022e047c0ba42a986160aa218bcb9116ae08ec8af96652cc623fc8f6901306270c0c8c5430b820a404c183c0e701e229ea154cb3b14da04144a6429b96722cdc1fc8b3c85332d045a1869d166d0a561819012847f2f6c39f8bc283ab59248af406d85e60bd417b806c838f0a7c0e3883f047e168c2f8948710c63c4c6c09785270e1a240ea423f838e100c59f8bcf17a2072c868977b040e2d5c9d48b91063646ac1988b6b22d2570a10ccb6b175e29fc06f820381723f6a0edc6fd06260a5c8f591ab2d86462a0e3c1c716822ce49ca8b4483af335459d41c7838e2f4c5d79395179d071e2d1829f03ae6434102805f2ac217b40e38bb1178e2f5c5d183f9100a4ddc8f241c783ae64342f682052ac2017c14f81db176a071c5ee41db83ae64342f685d7272a081402f8bb313fe0f0cb4d8b7883af075ca878a8083af075c0ecd50f1509075e9ca81d283ab1b7c1b441d3aa1e29e20e3c8050b42071c9bb91eb23ca1be4a3c41c995f614bc6f884e923cd071e40285a12be105e613b915e82eb404c7358fda82e71cf4543417182e22db45d886ff17b105c60b881e30dfa2ed20b8c6fb29cd03be17b91ec805700ac86540b384b243da057c5370711027617a901280f3457c17c82f305f6404c8c5958723d901be075979080db47b472e9012800f156c37a8007016603bc03c83b9038e0274036806f015e05c430a858f0faa0ed46b18ced190d05c604e8811038e066c03691f30ac215ac68081712e3e05cc65b9397193105ce0cd88112e3e33b45848ddc82e332a4bbd8e22815f20440e380af013a23e4a258171013a071c0b987d5038e02740f383b52f6505ce6808e1882e32044a2583531a02285a03cc0b300f203bc1dc809d197a01b404e8b21038e079c0788e2923e615840f286930d46592c6f140ef8166001c03c80af013a319c54c83b9076a027405788110c0e304c077809d015e01b46308be91826152c62b859d0bea5e5c3d6936502d2066c29b8e83130601bc9ac85e9188251cc36685f50b3a1a7cbcb87ad21464d9495481b7036a4252077c06d013a02bc4c3898306a603ba059c00700f202cc1858173285205c41df809d038e01b491d8c8d1b3a163c0f38ced01ca03c456f8d9328961d442c084d082e70c1c0b8808902e648ec04e806d038e01bc6978adf0faa47cc30a89170ac216740f286930d3a4f846bd4173813a53cc48b4171813a48ec56e40b3800e01e4057809d18ce2a6405983bf00da027405780b32852315c2c78c2317d20c5411d973d18c242741f1914b28b60cd4ae9913f17fd03be2a58c56816702740578c13184626144c08298816346841b0910c800f02c41da80b1000e02cc04e923b062a0c5a059c0af013a0c540b8400781620d7c04e806d016618040e3923b13b6277c6d585eb1256535c0ed80ed01de15842b1856b0316076436b80311116) (ReplayFast.packedGroup 6 0xbec17e915f202621cc8f498f70e3121ce13d992e899f133c809484f85e6457a06ed1ab007a04f4427972701ba462c435c09b0139213e305813d05a2462c17b91ed0f0655cc04e46e38f06527a2f2c66123ce20bc398949f0dc647b4a5f876f0bc9213612f967300aa150a425d11f0ca63e2c02a91ab04be00b48f298f72b3a59cc44e95c311b658fc423d30f23d920f6330878d0e62527c3728837862647b241ad18b00da20ce1d291e2905f097c3c086c123da2a8c410c2d106391c06329825f005a22ec45e889b11b65674b1f90130e0247b240fd11f0ca63e2c8d5825f005a14cc3c191ed0a964794c7b963f11c6239c45a889b043e567415395c31033625480944dba23e46ac330878d10320a9c26d48198b62479432f860b0f1a14cc216825f005a58d445d889b2b3a404c38091ed05ee0a8c8c547eb84a204ec01e8f131e2a1fac8f4825722be06c402e81c101225d7c22483ab0b0d0e2601e813b2e6e462c15886590fd647a41c4842d089e479437b821f23da22f446d8718871300f409d97372316158c1c496dd0122404c02e8c3e871300f409d9737231609d4199915f01ba0bfc1c447eb8f26116c2b1403987f600e483047e3807a04f4b36455d8aba1f6e2798dc08bcb33ec26c8d048afb27cc57e4377a35647ac8f385490bf656748f2901306ee43448f4879f024e2bba22bd11f1f163c4c78a82512af209543c9915f0a5e14cc34284570afa107c2f285868e331d94b1e44c78ec61e4c3c591e923da10ccb1e428da23e3e2c7898f1509aa1f6c8f28049051a0944abc825506ee1144221915f2dbe1a142be84c70bcb0eacba3428d8092135432c8f8b005a27bc45d88bd113623cc46d85e50fc618ac33291e9086a1dc438c807522be014c146824a8fc701247c59495256e10b42cc807500a6015402b901322be4bb49968eb08bcb042c27984fd2e6e179438247dba23e19647c5802d1e263c5421884810bf628b446882512af2095447888bb22be646c111868523da15f43c4967f04960e7c0338fe52a611f5617b91ed0f7f0bd4179901322be09bcb1c47bb817e13cc06345e98052229444d85e9017d1ee601483b3293656723d9d11f1fb63e2c014866b07e210b43da87b30236479c208844d0ca647a23dad11f1f160a9c15788bf231647b43729631195a665c809876323d255e4329867931a655dc35447b39fb60d4488f8029017e228c45b88990db647a43d9901325da3b148af47b38f1e32b48c5911f1fb6634c181825104aa47b48af92b10cfe22fc109926910fe4bba018c0970db241843828031252d1ec67c58029085a447c15d87b12356046412f89ef11762294002c89b017e001403a47b1a23e0aec7c58029085a071c30587b123ce11348f495790db622ec45283b320261ca48f687652c551ec688f82bb0cb23e2c0148f131e2a046c2428597019247b445188b7244a0944abc82550cca1e24958867f22be15f441292708f5f462c3d79013026203be38080ee8f5f0be417b915f0c0247b23d3d1ab1fb6479c08e87a7054e515cb3c95ff23d21e74259947b012a404a3d3c6ff0ca247a43bcd0550edb1b2c8c546d7885a107432b86cf05721aec46886ff0dea043c47891e7012e404c36b918a8e8f19b416b90f08e8b0afca3d47438b6e098445d88bd114a236c966963f202647b409887018f0655ca37fc035023a120ca7480c88df7044425943af9e263c54180915f04ea4ab4b3191e3075e4c3237bc7292c920db237ac03532a20fea36bc45b1dae47a43a091ec8d5f099447288992c7e01d4ace91ed00ae404c9b7915e87ef10b47c581190d7647ac3368211006a0fdc8f3846309060324451929107f6196c8f786cb23161b94aff82cb0e6a1abc36089a52f4a57da365c2f322be0bd434282710d8f4ab480946bb806a0ae424386cf25260322352cfdb2356046401a911f21da097c10f967311760014b27469f85ae0d447c583f7085a479c23186990f1e0a0cca6865b2e725bb43ec91ee882310448f486db117622941d9869ba026132686884c923c510463c88351038e182c7898f150cc232b48c58411017e228c45b963504a209548af92f30d0a15f441295368823042c086852f2026131497684108d33046c24196368d2f447c7c58035090e1b3c15d8a2d11a655e412a88a722be0ecc97690128c2f04c4048447f806a146c30b88a3252211fc8f486510d2b10bc1fd447f8f02415423f4683a23e197c01a821f0b6e088c128825323d2457c33096670d0a1b2c1cf88272a61193e04b811d096647a42fe80ee8c233f6c01a91ab038e182c88f90ed0c2222ec45292cd2026185cb0b91e68c2f047428d80c88c23087c2db825104a647a48af866127210c8e8f5865723560ae401a81c70c1614ac3089013259a229c479832323da1d3c78b8cd08c23010402d95b3051202420a3c14721a1180613796468bfb19fc1448d1483bf3f6c01491ab0232447c876825f0cbe077c06445eba3ce00a408c81c70c160ae432b84870192228c453929111e651d419191e923da1e1c29484c520260be48af907523c517a600294208b6741842d9911e8bcb1b648c545b584ca0bdc8c586e508661944b1f88e311ce22d444d85b731a6447c80982cb25c516ce1cb822106be28c4c7c455d8aba13c4b8844b3885e12ca2cbc0c9252a646a2b1c1490a65)))) (q (q (ReplayFast.packedGroup 6 0x182c15382cb0f72462c0779012843701dc8d5878d2bfe1db20a0cf8b235601547ed8119005201dc002866d253e47940a091e931ee194435788a3034a1b8c2da91ec834b0a9c16580bf012e462a0a0d1ab00ee071c305878d2bfe14a48c582f723da4b24262827106d9043e336821126aa1cd2050cb6509b22d9a02ad1ab000a57ec8c5807705c6011c0d2809c800b46ac7c58f131e2a447c12f80a102160154216800523ce043c7ed90ed0d4a17a48f288bb0b6e58a41cb91e90cba0d7c228844323de23f4c7c942d0b0e0e8cc6b410f9f16028402a8005085a447c8d5810f23d2118c0248141054e5154ae1414184be00b40a086da821f00148d58077038e37f4216911f04be00b47898f15105e179408791e507e20504b1a821b0cba0d7c8f788fd31f2085c3d28375104e1acc91c95a2828322ec44d8542821f042c4264005885a042c8d5911f04be00b403b810f1fb643b435291e5089a47a432985b70d5e22ec4518004821f46ac88f825f005a04ac809959d112e227445a88db021e47a432986db2c7e0a9c42395c2821f46ac88f825f0b6220f48f282a7043d0156050810b1f1646ac88f825f00aa479c0878fdb21da05440a091e9086a16dc2f488ba828343b47ed810b2356447c12f802d038e05045cd8b4f0bd22d8c2788adb11762e8c07d821b2a8e1afc59b8ba72e0a2e920a0c0770cc2042c12f802d038e13ac26f84f70862251c4a48b5101922d945d58bb123ca228c38887210d6250d445b94fb176a41841108bb70bba4c52087c05523ce3e2c8d5911f04be01dc2a48b4f021e0a4c1518834821f01548f38f8b0a92071c5cd84f1174646ac03b878123da37f403b882116c501560508f8b2356447c016807700aa3f6c876814123d2043c2db414180ee028402a90ed1fb63e2c8d5911f04be00b4330810f043e4794a6e9435001a16ca02ac10b1f1646ac88f825f0a9604ac8f2901300aa05048f498f710960a9cb394141a35620f4168940681433e2c8d5911f04be01dc0e3860b01423f6c876811914f229bc146842d0d4a47940a091e70bd213c445d8a810b6e1b048f44141885a11340a0428d838e29e42ed8a7709d609062c8860e8143447c8d58f8b00ee071c06f82a7014210b412091e702ea29e426c84f114f62a0420f882f143d090688f91ab0c16136c0a0d1e90e021b6a050d1ab1f1601dc0e380a123ce05d42a48a7681433e2c30584db103e47a203bd43b23d601dc7ed824123ce12140508f8b07320a340a0832323d2118c3b88bb1066e0cd494743239f160a340a0842d0482479c03b8fdb23d60e6424280a10cce0a0c19191e5251e4aa419a8bb10ece47b41e192b08647195c34c8095202604cc868428da3d601dc7ed824123ce121405081c709fe2e6c27b8bb0848350ec05084b7051a01dc7ed8f8b005202848f58323085a0ddc809810d120e29e424391e5089a47a41bf8251251e4aa415382bf070a0dcc1d9918b20c2471c44f815b04810dfe326810d0052634c537889704d622848af83b30dfa46221bbc4c901410c8e05080771fb647ac0e3860b084614ca146c0771fb63e2c05091eb038e050421184b70ac1050605080771fb647ac21687b10d2e4792050c0771fb647ac8d582b90282479c24284f516ca1e6c97e82ed05e2028478b958719ed051e17c9012814301dc7ed91eb23560ae40a091e7090a2d9417884f50f3e199c3cd80a102163e2c0a880291d0203248af88a304b24a445a885fb044e1b0420991e4828302840a081471f1508663c385fc82831354050810b00ee3f6c8f591ab0572050410c842d0d76479422691e904ca029605287b92025086603b8fdb23d617ac1bf41419fb600a48f591ab0572447c12f979b021f22ec45283b32026029609a90d0814346ac03b8fdb23d602848f38175090a29e2050c0a11f1646ac03b8fdb23d6071c30580a505e2589c8f286d7064614ca052c0a11f1601dc7ed91eb23560ae40e3860b14e22d940878487083a404c8f285330a565804ad940a180ee3f6c8f591ab057200a408c839914f229c48f38487087e0bb48f2842d089a47a43b9864d04ca462454087b922be142c80980611d9501de8f581c7028201dc0a181290276479c8098f8b014257ec16a8f75231647a421a82ff22be09ac94791e508c612045cd40a19f16447c14682a70562462c04f928701c247b4024873b23c901de0a091eb038e182c06f82c305aa462c88f80772b6e00f41e780db014a028410c91e706ee0e248f4825703aa133a1c4d1e7038e580422591e5099a12045d584e714f10dde53784f316a108663f5838880ef037c16a911f0586462c153860b1f160a3401691e708ae27bc45d889b0432404c02a830323da1e2c299842d00ed086606f82a705aa447c4f788bd11b61964161918b2b721ca48f291ed098e0c04299915f085a4bb438c91e88283050428281412b6e404c01e8219235505068d581412bf6011c8c5854706ed21ae740884e86ef21ac06d41419f1646ac8f5911f005a097c15b89ef1176234444d8873028246ac1bb842d0a8756742a148739f1647ac8d5911f056e097c4f788bd11b622ec44d88d1005a071c30580df05d2027c06d804923ca17ec8f3887323da21fc8f4877331ee5824ace915f2582404a43fc7872bca14cc809842d2b3921ce7c582b704be27bc45e88db0cb2) (q (ReplayFast.packedGroup 6 0x447c12f802d08fa127425191e723ca197c2188a2d07f60a9cae188d3113a567440c40439f1646ac88f825f005a001423e91eb056e284c45d88a5008608747ed4043800a11f48d591eb223e196415b8f8b005a097c50988bd11e6010c8f387750e0a1b4436c956b2315010e002847d235647ac88f8659056e3e2c016825f142622f4479991d23da010c02a901305ea4c3c8c54055a35651ec960884f2315010e002847d235647ac88f8659056e00b412f8a13117a23ccc8e91ed1176234424c91e528ea47a433f804311360ba40e4901302265952021c7630f0e1c1436991ec800b01dc00280430e8e010c03b800500aa3f6c1a8911f0106479c06e80e3021e47a407082af231658c480981110df6479433588bf23da496c25a853514f50386071808323ce0374216911f008601dc00280551fb60d440e380a116ca038420f84f3088213c48f28a71080a2db409788bf09a1043e04191e701ba10b488f804300ee001402a8fdb06a21e3c3309601195a47948c582af01c1038e04191e701ba10b488f8077000a010c02a8fdb00660d440e38f131e2a0a9c16287bb2316228c45b80e123ca580422991e90ca658a4128825722be59248f6830320264ab40d8930c81c3197c24186f481bb01dc002804300aa3f6c0e399950a3647945cd84f7085e14545d84083a23e01dc002804300aa3f6c0e3860b09aa1e440a4856301061ccc06e8a71055e462c65693852a02246a06ec04300ee1e4488f80830e6600140e3860b0ac6113c8f280551fb6037415780b9231632b4334938523de27fc86885450366418206ec083000a071c305804300ee1e442b184590892052429784d5061a1bcc5b680dd0e721df206ec73323da037426998f50b7a173c071873081bb58c41d7918a810700140e3860b008601dc3c8856308b20b148c586f723da0ebc14a405585ba020a021c00500ee071c8d580430cda010402a91e901c2479c0ba877701ba043c21687a723ca11140a08233011a29c453c8a811fb213643ce939914f50506021800500ee46ac16587d52315043e06e8fdb01c2479c02a91e90086001494f851b23ca10bc5cd40e1800a010c02080770cda46ac08786e3046603848f6410f800a010c03b91ab038e182c16587ae81df08cc070c26f0699015602191ab000a01dc82a96792c02462c15382e323ca3f6c02a91e70f4e10b423f864e80ab086c021d1ab000a01dc0e38f131e2a447c02a91e701ba3f6c876803301c247941f896010cd6582ccca804323d2166421684450ca61ddc2db82612c5622ec45e91ed114a236c36f92cd0f76582435490130126457c33b8213295a1924406819e81c3447c0198175000a01dc32f84830dfe032421688a3116e1a0a06ed1ab000a56dc80980770546501a02ad11f2356001403b81c70c1603747ed90ed00660154216845b23d2194c3a14055a23e071c002807701ba3f6c01990ed235666548f286830c2222ec3c188a523da4b3480982f70093462c23790d0800b01dc7c58005009219b416b88bf23da01547ed80e123ce132c077869f23ca424c9478599050609ac233915f08420c0408786e52315038603b8005009219b416b87912e721cc43708141096e03820a0d0931902513a070c00500ee1e44024866d05ae22fc0e3860b02825ce4761809f23da52842ba944901c2050c0b98a80828701dc002804900aa3f6c33682d7117e47b405c8bb10e7a2eda070c005009201dc33682d7117e47b45b6873d16e5027e42482831d1a65347448233251e10b41af88170fb2012c8f291ef0f8e418202ac66d05ae22fcafd80471ede462c7d3826b11f6404a024c0051f1601dc0e3911f00aa479c0248fdb06a203848f4809f085a1ecc8f2865f0d3103867c5805523ce01247ed811b000a01dc1a8911f086a12cc05291e50cd61ed204fc78f0cc23ed4656855d22be462c18091ed26ba0cc4964404980aa001403b82dd01be04a48098143034a118c024866b01c222fc04f8836834b404c8f38077038e1e3c9ae91ed24b612d45d584f11779050e03b800505ba037c02a91e71f16071c2a48b9b09e22e8c3c783372af22d3a02acf8b223e00b400280770f2201547ed8141085a1ecc8f2865f08220a9c15787b52aa6462c33486612c6247bc8f495792026634c44b889d116a232c46d991504420ff41af87bd2a6241843559227073e19ec8af4141800a01dc3c881c70c1612dc29940a5805a594c36d405582860b7406f40059f1601dc0e391ab000a01547ed80a523ce03bc0a091e908c609941f890930b324cb42338421034a043c05086e51fb10696077842d023200a403b81a51146226400041419f16001402a8fdb014a01dc8d5814102a20a3419198951fb10c8e05291e7235601dc146935d23da1dbc7c5800500aa3f6c07783f716da610c8f2428d9f16001402a8fdb014a479c07791ab00ee19b410882a705960fdc8c591e507e2424c17b91ed0f0219fcb0c92f9247105068f380ef2356046403b866d0422071c53c89090906136427891e514f62a04849804f08a2159c36087810d6e5cc411994bf0fa60b2c2de8479097a4d92077d29f23ca120c2188b9a814b3e2c8d580551fb6001403b8141085a086c8f4826501de1494aff9457014903be7c591ab000a01547ed81190282086c8f48265085a01dc0778a7111ea3f62077c077038e) (ReplayFast.packedGroup 6 0x1e7c01c8fdb0572047403691ed0c02457c17c9013150204b4868406d8c9a1d042cb88f1000622940624039a356010c0008143010601543cf91ab23d647a43b98043000247b401c82a71a7e01b41a640778c26404a036d1ed23ce00141378d8900d900e68f591ed00aa132c041879f235647a43b9800100860104108800500ee026c092805b004a0d3402d91ed008211f47898f1504de024421698490b4e065401c81012ebe479405e92a880ab46ac021800101b247b4300805522bd03668f580050002010c04180d91fb6051c8d582b923d211f43a088f1114a0d34020800508fa017413781730122404c08580950189051e00091ab0dae106a06cc47d093203648d581438c02457c179918b05924c3a06cd1e523d246ac8f6834d027a01048f5805d04de02442168039054e036469f40398c9a1d044779291036e00e2041c043000200143338289258e020c0a1867f028212acb0891c52e9a34c20a1c0830086000496382890cce01040028f131e2a050c3cd84ab2c22115436486cd091a06a46984143a356000402182890cce0104002845b0286457c0a3817380b6185a0a1c45b00ba1a14048851f0d91050622d8218810746ac02180012cf20b248c582892cb6213a021d1eb2356001423e911f056e010c8f3807923d2020c7ed811f823a00cca0d85b6810746ac03c80430f3e47ac8f387750002020c8af82f920260494088c3191501020e88f91ab00f2010c3cf91eb23ce1dd4000800529120adc041811105d22db2088c6eb2ada4c3a041c00100ba46ac8f4826123ce1dd415b800508fa47b403b83ef024a10b413c809080f346ac038807880ef47b48f3800500db404cc2e8502808747ac8d5911f056e001423e80431fb60bc4019806d22be01c48f4877304c216dcb1788bb0da61b6445291ed2316031c049928680db00cc8d582b70cb20004002847d04a6284c45d88bd114a23cc179806c80e356c4000406da59a64741e8918a808747ac8d5911f056e1964000800508fa12648f2803b008647a43b982611426268c45e88f311b6188c38587050d4e178c36a97748087447c01d91eb23560adc32c804322be094c50988bd11e664748f6805580ee3b5c0a3404380ba09f43f14001a356001423e8f8b0086015400082a700e2479c08f80831fb63f64372806d23d2099421a810f25c6404a087c029012a634ca4d80c080db3e2c00291ab0086015400082a700e2479c0418fd900da457c17d80e1a3da51ec0a34083823e11f42518f6f23ca09449d9920d23d101c6153800508fa125c24e91e51fb63f64017811900e247b4a3d9013012a0304451929128ea47a40708cd080e3001424e8fdb092e47942da91e9069a01b63428271317a4a82000c05500863e2c8d5800508fa01b48f3811f00e23f6c01480c91146226404191e904ca10d40004083808646ac041876c81c31e0433f86df1d0209c4964809da4ba1d6a041c055000a010c8d58f8b00da01c40418781059651ec04e4083a35647b418e91ed23563e2c8f3811f05966254809815130ba12d455a40719f1601b48f3800509460b8c7b791e5086201c42318b6280e309c48af82fb010647b2036c00508fa125c24e91e51fb600bc08c80c911464a44a3a91e900da457c17d91ed01c21db2036c78d092e4794108847d0d0a09c4af19301085a14041fd81890cb61b2c8f7918b0dca1f34afb405580863e2c8d5800508fa47ac02a8fdb00520ae408c80c91146229c472889911e6043c8c5806d23ce12ac3ba804f0c46044403891e90c9a0994b2040719fb60ae4014800508fa046406488a711e6228c44c810f231605048af805704b201c20a0c6eb0cfe09c4c5e82a48223479c8f591ed32361d0432a91e9146a47ba087c2b90db21b2c8f487731d1501b623e82b900da47b407091e904ca561c902901281c31e1c33f81c9013b404c668867f0cce505c138925d0d9101b6c8e82fb0e82195c32a915f23d247948f7868504e2013c226990f2e461f7ca594055a3d6010c8d58055054e34fc9878f8b01c2479c08f800508fa47b404e928f04a201b48f4864d086a1c6447388d93256038eb62901281c3001424c8847013b479432b8f8b000a11f404e91e904ca0376c7b947530961c6204ed68500db09c41a64055a3d646ac02a91e70eea01b45b6879b0f3e010c06e91aa80db46ac7c5805523ce047c8f587750086001406a82c91502462c3cd879f013a010c43591aa80ab47ac0218f8b2356001423e849923ca195c036805523d21dcc13298f72c4a51d202ad1ab23d601548f680ddad0a09c48af8083a61e01de179918a80db001424c91e50cae010c7c591ab08fa0b248c586d900da47a43b98f4928e901b602182c92316001406a91ab1f1601548f6878700da2a041958043235629bc138884e80db46ac0218f8b022621ac80940558932479432b847d323a23bc94882fb28ea457c8f4868504e25a14164918b05ea1b1a021cf8b2356001423e8f131e2a447c016825f008601547ed90ed03be04648f280c907e219ac45188b70b6e58d41cb91e90cba47bc041807723da1b7c69b87810cfe214c06e918b05e6457c03682131f764b6498d961d24e25df206ecf1328f6189c67b407785ee01dc8c5408386be0fc48d580552e7e0b9c395807723da19fc38b87a531f2209c981407785fa4a048094055a356))) (q (ReplayFast.packedGroup 6 0x4021803922be01c43c4911f04aa3e2c01d918b05de0bfc809812f067900ee01c915f0106447c12a8f8b000a000402180711fb600cc8f582bb04a219fc3c4847d24de0124809925d00b2025436480c70cca228c01d91e48107001400080430072457c0388fdb0cfe1e248f58083223e199c1418e8d01c2462c05e80e39f16050422a84aa817b001423e8057005202f445180dc81c30afc375937281bb025c15980c6817b10b494888990d9e50848f2844d23cd020e0028001008600e48af80711fb619fc3c491eb08fa0aec019979b1176229406c80c9018e462c04a926f2026131474991e70956046cb088f8a807700ec06e407180aa01768c584c90791015637588ec808700048f6804300aa457c18290132c62659202ac05d23d2000402180550e8e3e2c16b800508fa09ac7b7928f1fb64794c7b83510ca258dc34c810b23ce1e4419e4055808647b40008005223e015402e91e900e2457c05e90132c62462c1578fdb093a128c04191e723ca23443b5842f11ce582205ec0710695020e329847d093a128c8f391e500761a52038d1ed00ba47a433c911f0ca601540218001000a11f4038918b055e3f6c24e84a323ce47943b5803b085e0fec46888e706061aa480980832af101c60218901000101b68f4800508fa3e2cabc810d021e10d4c7b849723cd0176021800100ba6594000804300ba457c8f69631017901768f692ed202624041894055a23e010c002847d00da47a4329805d231601c48af825700aa3f6c06c954d2c51015623e849d094601548f34071808601c47c591ed000209d418190131066598a038c00508fa1b6c45d88a511a20364a3a80e080bb447c036805d008647b40009631202601c447b40e1a3ca128c7ed4071a23e47a4329800508fa3c4c78a82a325423f6c00980930066031c45188b7244a0944abc824b048e1a341d481c11d0501b6038918b32ca000403691ec80e3000402191ed2c62404c038959911ed037694888b704120fb432f83ff110e088c0b78079836e4182038c043223e01740009631202647b47c5807104aa24048af407195460c140bc405d808647b4000800508fa0a9c16e82c50e463f6c8c580d9114622dc181996520264bb48f486530db658a47c58251009304bc1a04043a3da0004002847d23d61b4c02482a7008601748c5820d05660ac47ed911f1eea5d5414095cd21e247a48f7928f0c9619e48f283ed00c90176153805d21e212c4316915f25c602f2032ca2106e601e4830405da3d6447c15d80651fb5010e02482a723da47ac3698001000a11f47c580710086462c10682b31fb6011c7ba91e90c9a19e406e91e531ee017401794eb04a25a0c11791ef06e61e848e340dda51e09acc604043800212c40214071a3d6012488f82b123160aec1538f2880bb3e2c06e91e4809347b48f58001000a11f402491e90e8223bc948807101c23e2c02e99650502336c15f86710ce647bc8f292b91442418202ec04105023c4c78a84b100ba462c1819013025e4ab4048965d0336169c98640e180e247b4002847d0e8223c445288ef25220004a3a91e501c2457c182996520260afcb6240e18002001423e826b09624a3c8c582d51fb6025c01480c680e347b4002847d0e8223c445288ef116e000488f86db1f1601c48c58303202603647ed80833181036601992d2810709d402d8eb130925b72038c00508fa1d0447788b7223e1b6c7c5800100e2457c12b979b060a3f6c80982c30c2501c688f86db1f16000413a93092cba23b47ed80330cde0e7c0db98f8809347ac024800123da001423e80710506199c36984b1057e457c11989a7251e082c33e804b23ca41841f68657070e0dcc8f78079a38e4ae43d08628809347b40008071000a00048f691eb00923e2cacc915f017a0a3c097805b1d96612404894890f260d02032c13b007a49ca024d1ed00923f6c03c806522bd01e600083050d35019688f802d0cb20004002847d1e263c5497682770d0a404c125967f012a043403380652436165c8f387932236198c1c64049a3da00040248071a3166594036d2ed0529012600082c30072010e8af830501c500e60008277106659fa000d1ab0092010c01c800100e219b402082cb28f601b2038c7bf2315012601c8e01223e46ac03c91e904c201248f38039000a11f40384043807200048d591ed00860a9c70080410cda03ba021d1ab23da0c7402491ed0086020c3ce803923ce46ac3b782cb16d9020e01c80010ef246aa021c04923ce00e48d5800508fa447c02191e904c201c608f8fdb094601569d691e4808746ac021901300e23342021d1ab23da0d340218000809300e400091ab000a127402480410cda020c1538fd9046609bc8af805501c102f61829012810700e40248001000a12747ed849723ca126c8d5847d00aa47b43c1814123d21944041918b012e1bd4216860122be0be48098131098a14c49de93be81070004024805523da00e4336804123560b2c76b806d8466404c1378cd080ab00e4024866d000201048d582f723160b2c07740498072001424e90ed223e3f6c24b91e5006a00048d5847d00aa47a402485b680ab00e4002849d21da3f6c24b91e5006a00048d5847d08b61a0c024c8bb114a4b340639013012e0122021c27d325d00e600091ab000a11f48f58043010647a43b9805523ce) (q (ReplayFast.packedGroup 6 0x51449c684d5040251345a382a11752072c2ca800703ca1a74a308bdb2f3a2f0a150c0070a12525c5e14295800e2cdc5998595180d0a3ea26828f000e4fe45a381cb179a4ea45cc83b52f3e2e1a147c007179a5fd45f04219800e08642f7990d051e072c2d195df1a0229ea147d50f04310a361e18142843308642d195df0bde4ef4c86821b16860a3420185ef277a08644cc8b42851b2cec1908b468433001c2f785a32bbe643410c828d12ea29ea146d50f0433168caef8d170bde4ef4c869255043608645a0839116750a0e0038bdc8503001c5e0427d800e2f6213bc007168909ce1c18d2684d70ed45cb4259800e2e64b668b8e84972e941a18bc88447086410e980f167108860038b8f12da2e7a10fc007128d08760038b3c8437001c5364219800e2cda106cca30955082e41c96208413421c861836720f5077e7ab90b504c641e20edd0b11f5e04647ad41d586862cda0e4c00715062d0ca8b8b94837b001c0de800726c24e545c541c7800e06f69ca8b388367001c06381750363543c5a041ad800e0c9c1978a708353001c195832f14dd048e37c812309110696a268bd6833f5134a71419d936a2f020cac33f32f505e6003944d150d05d61c094e482e715945a1416f902260920b1c57d1635051e0038954824b14ec422812510f5050e0038bd6828337346ee8e0509ae388a096c615178d0496303887501b1047e0b18354823b210c3d59238822b36ec1854111833a641a087c3f307ea279a080c00d06a903d6393854c81df40041ef40e3800e29e2002d8bb009e5d2c00240e1854e0a82000c0070001037638386250e1503662ea80a70ebd032643c988b276100b6016967513dd031e0038a80818b0104b9140c1adca4ed205ec5c116e1027e2df888e813b16fca4840959762156c70240938b8252d2041c19703f901e60038b5880ef001c5e740758cce4aca038c13b007a5c62036c4fb1b7d01ae33d86530d4e562cb1440658dda21e202ec1bd035a161a02cc6eb24de03d4152405586360442024c319062a29ba021c31506322aaa01dc6092a9500e6a3481fc8007031400180c8806f0ab48ef40318402076a002d4ff2bdd0006000804300621e1436f80370e8e0b5c3368f8b0e5e01248f4800504a20974119915f00125912002c001008600c43c2803705ae19b436f872f009247a43a38f8b000a11f401c8fdb06a200a401d915f00ae015424b91e7023610d4060949b00e90156002847d0002010c018803705ae1d1c3c2866d0dbe1cbc02491e900723f6c1a891e531ee1944b1b810b067d012633f809e80731d1c7c5847d09463dd47b791e523d209ac1b4802f28ea3ecc8af4037808600040188785000a3c4c78a911f006e094401c8f8b2c92457c12b91e90cc2160c96495ed08ba20940d885868073447c36f878500d60954abc840f22be19fc976809c806f447c01880430002001423e80371f1600e48c580491fb600cc15780d9114622dc912821f0ca647948f4828f08aa4b22024d64922be0f2416e8612807300c4b618000806f0004035803722be01740188043000200147898f15042a0b14b1882a325424a248098fdb003e029c03686610cfe523469b403780d6010c0188001000a1a2cad28471006e58cc139824a806f000401880430d1656943c28005093a4dbc2808fdb2026329c036403180860004002847d23d600e48f4864d006e3f6c024805504a201647c5806523ce12ac3b88673251e336cba682a70062462a032c043000201647c5805504a2019202cc0550092010c01c805923d1015602480050002010c8f5803923d200dc326847d00aa3e2cb2482810082457c33d807123ce12ac3b88673251e336c153918b0db20bfc382901311de04bc02d88e5012210b43544071850201963c58149068101560028001008647ac01c91e9006e3f6c326802900aa457c03291e70ee2046c6ad406580aa457c00080430092019480982ff23160afcae940658002010c3c5800523d600e48f480371fb600a4024847d1e263c5425f996b0e8a462c06e88a3252251d48f291e3091e12540f888750ba901560028001008647ac01c91e9006e3f6c01480490c9a11f4135803b2c72599425882a72026462c04c810d07661b642c6810f114e479421a88f32552479c38283b70d3a12dc5564049807247a40218001223e0124abc825703a901260028001008647ac01c91e9006e3f6c01982bb08fa5e6c45d88a501b2031c8c580930ebd00de326847d00aa462c10686d9006e447c02382d500920944b41822f251e47bc8f283ed00b23e2cb24915f0cf6019202cc25d22be09b48f14049806e447c16a8055231601247c5964922be0bfc03b4049806e447c16a804708fa00ec8af805523160bfc7d39012807701ac345826b2c72092c947901300a64794c7b9475005e234c44e807502160454552833c806f01548c586d908fa0ac401d8f8b2c92457c12b964922be01548c582b10db2193417f901300b63ac426291e70ee21c1447788b7142600dc03c403b8c9a11f436d88bb117a234447994750e0a47943b8849923cd00e68f58043000200143c4867f0072457c0388fdb010600ec74680e30002010c128866701c2462c33f87891d1a10b4744800508fa3c4c78a802901ba228c41292910d9e0bfc8f29013255249c48f183b703e60f8a01dc08304a2) (ReplayFast.packedGroup 6 0x6f600393a50bb2176cc418bcb176a0d0c5d341b3afda001c4b2896302da06769168bca832b0e049e7417f8ff25a7a0b6c59d030605b438e4173800e2f4a0b8c5af0b5a5c3a0b0c03117a248b4c41824a82b35bf459e4065aba647742c280648263075459c4123854e0f72018c0070061039ea65945a816f3fb480783611ff100c60188d2501cd00c605b80310246039c9fc813106de2a0a098c123006202dc07393f906de543c5a140e780620f6a05bc03102460f6c05b8a7301ce031c0b98a6d2ef6555453783b914e9039e5f28a7b27f225d453640b78432048c01883db016e17c40ac81731ffe1354073813102c205fc0b89799032a1a74b69881b083208820cacb3726c22e220bfd46108da2cd41a38c7d072a0f2c2b482ff097105860b08b4082632ccca8b8b7481cf3ffc26a85f103da5e1402a8739277e5cb40989799098205fc2d1938701ce3a3a0bfc81716820a643bf4175aa1e2cca0b9c031044505669fc950f167102de05b93f91ffe45ac5f2815902e204141f1945b0f160c64803417196762decaaa8b8c82b30a3c0f697850e725cb4098d50f167502de8b58be503da2de45d58b9b27f22ce4aaa84e310222e2a02ecfd302e646ea018c12300ba5a4402e8123016e607401881e11a0502de098805d016e55849c6803102b205c402f8bc902862e9437c84ed07f212220b8c05f17b904c67fd80b7878605d402e938d0062048c10c85a3278218840ec85bb0b7e175c05b81bd02fe5e1205bc05d02ea18842d181b313f10176102805d07aa21240f1803103c2086406f8175016e0cfc1f18130816f048c1ea884903c620fc2f8916900aa0cfc05b8123107e5e148b4884903c60864a4f866d1f8d017610283c3006207842d1805d024608640b881950bda060c63b934d1ba61f9c3e983b5001e53841f195be832b0654018819d02b208641da85e7037b07840e481e1037a4ee45e34171832a00c40f0805d043214b45748105060e406a02ec3c3006207842cf81950246086430181c72f324964a84841f0a121d4c2dd85bd0bda5c04c8998572dbe1784ba9808f00ba028c1a092032762549c1168055043205c48d741c7832a06ce018830700aa0784082819d02b240249c48341203a023c37c81b2833b07640184195840a05d60918be50062078408283b507c60c1c80a40318246071c01885f10c3e05d42938511288e15bc41f83d50c062544aea884903c60864bc6968082eb071c01894470ade048c41f83d50c0617c44a895d50aea187c10c80df02ea21240ca81e282eb21241ea81e3024620fc2f8974f0f1602de15f885c8063071c01880b728c61444ab0812304e6201493b85bf10f21e1c1e040b7843200c42d08123038e518c139880524ee16fc43c87872c1e1ce49c6889302b202dc5a28b4114da1be40ba829b240d05d6a3184d50d261b0c597832d0ef502de091994528c6048c139880524ee16fc43c878700aa1b0c6944031838e4e340ac8031016e558415c9561271a5b240ba819d17922e940a18d21177d0676b6481752fea2ee45e389b5173d05d65ee8bd9033a2e9a05bc031038e4e340ac80b7167a2d145a18b4114da603c59b989703ad02de0ba8055271a056410c90bb054202dc9c490db090e439a0bac05502ea42ec04783408063071c9c68159293a00c415ccb3d168a2d0cc078b368063048c6a883dd00624e8cbe183350b7e17042ba857710f207d42fc94ad03a742b4081d09905e642ea018d49d02462f94018817500b6040c1df910e838f08140e3884907aa078c10c80df02b2048c1008a6d1ffe02e41929429043a346c26a8be522d62cec14d94d0838f048c0e3827302b208045a2893512660ae49ca8b40838f074c091821907ba08045a181c70bda5fd410e41c796860b0c0e38b40858729b45f293ab1676041459b831901d640249f68333165d074e1008b4482b3074c0918219128e25240ac82730d260ae45d892770b7e529439c946309aa0c6c3bf415983a6048cb488219176608640e98bb502460b0c0ac8b3885874e344ff8d512df22e2a0e9c20503a50afe1c58c4c85734c7c1c1837126d5074e15c821903a50ae610c82011671048e0038122826317c43018f1d1fbe46cc15c82ab23fa215c8c6412382620afc9fc8b4702464d845cc4123877a048a15fc12302624fe41de8839266a621c59a42ad90120f9214ec925178d0a562879940851f13bc26e8b9c82f30a747a24173890e46d2098c3db0786048e0038219024604c45418d2517662f741478bde8263048c0bc8d25024604c4156817902e60a547058b46852b0814ab0805f05290ab60988223a7f20f6a098c131024608645418bdf1766088c141828f9ff60afa111c131024634945414131855a048c10c81310bda643453c8a870bce627498a4131855a04c40918219051e660c705852304450ab6098812302e617c4c868a6d310e2a1a0b9ca851c1609da098c43702e6048cca0803102ea04c4147d8b5150d05ce09193f9328200c44ec817482470a3c0038bdf0246001c9fc98871685048e10c828f000e2ecc5ef828302e651449c684d504022d0c156812302850ab6290850f174a5e3c5df4173800e05cc1418219000e2ecc15682bf8f8a050a156c20132822f2410c8bb30a422e9405b9556854722e4c8c42a1843200c410081752b6e3eda147c007051e))))) (q (q (q (ReplayFast.packedGroup 6 0x14dc4298191245250242c38dd3085205ecb78922283230b4477a8eeb2b1a0bdc79e415b9e7a15fc1218f3304c232aa028c72b05ce0144395819b0b3a17d429b8555330e0644054d4090b8a2182028c00b0bea214c78a803f8b3a14dc0cd87fb0152204c31d86392812161c2ea8dd30852029c63c400b80160002013c2611ecd002e14681810aaa216442a8031037a50442fa80510a6e066c2ce83b9065a1f3c01f95af2e16102c0138011001a003c00580092852237c0ad889103a22e4c19e864908ee1bbc21587cb30aa0cd40a583a7022a47da0adc0310a6e470c10392e502b60bf617e8007054751345ae415b854e14fc51382a3226a41bc0ad91d485470a9c29b853f06863d447c48f6d06c20a8c337434384c6097493190f6865b06042aa87ad0bea0ee4a08859d2b5e565c013800d285214fc78a8859065a0a9c46f81779da63a8479c8f0102b7056c32c8361192a05da196c32d06850d162e285f510c50d0e303860304d22dbc5b98abb16d50cf631a87fb08f50cb6769967b1cfd0c9e05192bc864b513c28f835d0f3e1ae4a7a43239f7a4c1487d423d86fa08f2154cb7717022b045c1406d80da157457682a916350c860038b86863b167495495af2e46661a18ac00714e90c4e0038a82860b0c147ca406d8fb601b46ee84ef1c0905e6bde8179022604647cf431182f6059a185d33515bd04060808ab0860b45b412e920e85e326fca6141df83be0bc47a9826521050646026819081670c2c18298ff01650926124967f2e8e18ac40398ab10590c3e8d98f9302323f7a185c3051eda094c7bc43059f0663fc88642478492091c31b801506b10bf60038b5a85e3077c130825f1eb908f61bd823d0aad071e28f806514d61c8c4cf81c7044a1e7c97e8401321d0bbe00a83ea85d3607c64d42b98572109ca1b42dd832e07fc48142d78b3a041c39098ad0f9e1474a24880f28b617d4ab48537032e18240408d9101920b04b1d82cd0f2e523425791c303d6153ca64422d8b52138440298bf045a20b2150c33505410b2e2948156858b4c4ca5181fa8587109c2c3887709a50afe0ff8faa857b03ec3aa42bb832e07d4b719264857314dc75242b58e420cd428f80d5013e351a150c6bd2f990a6e2fb8d5f0af231ea0e3c59b0fbe071a0c8d29f03210a661f291e280d7095c03541a1866e0d4a040cd910101063e0c793368283043c0d04115822a0502036c10b00d905ae2d3816a84eb0d9421d41bd8fc206f2038c27500e10a5ea1490f8851f0194640428d80ca0f5a141c06507b50a06251854a84ef2104340427380ca55ba135c0652fc10966018935084970194957422d8d5a36ca111c3b90879071e0328c84832b0d7ca824081881602020c7cd911e59063629e9426831709748c4417386f244620b0c1ff321503b62fa818c81bf0cd4b4c40bb9d92424a05cc487119901be01891aa80cb01bc0e38007045a02ec0328031167e072c0738751068901961df806f0062071c00383d516d608b4188933903b205cc5d78b57213a08ec0328a7f01be0ce405c8fc480cb00c40e3806f017608b499c81d9000e2d5c11d909d07aa2dac14b83c317a205cc5d794f303fe06545dd806517420c3c26b86a302c102ee003806f0062071c0b98baf07aa2dac4ab895306be01dc19386fd04462cfc0e593a923e649340c5818f2e1e0a5c076883b057a0f2c1a780bb2815088e018806f038e001c03b83d516d60c9c0b98baf044629fc06f833f01723f4a0b9c03100de071c0a3817313ca08b601881c7000e2f541e1944d17a105ce0378031038e001c1ea8b6b00ee0c9c2fb968b052e45345ea883f045a29fc19f817304962e441f0950f167d092e003806f0062071ca148bc507862f442c7973d077e2d5a116c0070062071c03b8223167e072c9d483b51721088e01881c7000e0f0c5e883b5032a07644b68ba084431614aa1887a83ab48b45e68c911791071e1e1806f2852001c03783d5245a2f245b4859302e24e920dec40d0ab105ce777915922f9039e41f80e682c345043c99142826311c42838f5901f2328a037c03100de071c0b9406f8262071c03781608263071c098988704ed04c600381c707ba25944b18131037a2a140ff83c3066a642c1418871050106f60e38cb30379071e110803100de07540e34221806207541e1800717c62f4210cc00712b107660038b9083af001c5a341d580de0f0c5f980072fda2f7a0e4cfc7056a3f0a0b6cfcd057643fa098c06f006204c40b681c7800e2f520bfc007167d05b60988031229a01da0acd4f90b5e16b4b55413180de04c40ac8161800e2f820acc131229a09f2098c3b500de05840989471051904c6037816100de0f0c0b685dd29f2001c5a196cd0c1a4e54098815882db1774a90800726f22e544a0894314ea05b412c41618786001c5ed800717be05fc5cc406f87860584003806f036700c45e84161878605820c1c5d92a410586003806f03062a0c0b098b11765060e0378283000e048c5b785dd030656d45a141838bba001c4b0895f032a05b45d285910c1e18342758143160a2eca037c3b5077e00c40d9800717a625544ac8b9116ae1fe411d9513178a16740c196e727e20e6c67094ab2e7a2cfc2b487ad174201dc0b68c7726ce29fc2de8baf1ed201bc5dd41b3afda001c2c981bd150a06cc13b97c104d5) (ReplayFast.packedGroup 6 0x252074c60b107e520c5eb859301d22d040e595b52f4207942ed87ad1eca4d8c04a40e98c161f4406398b1012a0ae46d78bbc81570ef4a8881b50aaa4c443d680ab12be050c99c935301cd02ae2c9881d0ad64b849d285db26722ce2051c83f30ce0ba204fc5f50fc2162420486748123001c4ad4071800e24f2028c007126d00fe01f8051084218dc31c86350c761adc0b585370b3a066ca0486070c120fa4757403f8a6e16740cd80512812171401f86350bea01c4048886105b61542048c07100a2216429b859d03363c54a0440718a6e16740cd80512812171401f85f51092218c2dc8f39085a14fc14682a705b20b041698e7f1dd63b4c36c803301723c942a78177073a3c7a028c03f0b3a18dc00594290bea01441dc80710122057c1ad8dd305de503c10380e9068102460cd85370b3a014403894290ff618dc1ad839d0bfd01c61dc8051007e167429b819b0ff6204c31d8639001601c44cb83b10c12170c2e38245020a0c4419c802501220b6416080aa81230ee4028803f0336204c038833906821c8429b859d0ff60d144cb40718772014401f83390772014401f819b102618ec31c86350c5601c416c82db05820d0404f83e90b3a14dc0cd87fb077250a42fa831d074a00c430495351026161c3448051001610a4048803f06821d8c3ca852b08fa028c304859d0bea14dc0da81eb0aaa154c42a97e88147422485690e93066439c7db86dd2c5d027ec33891c80e3002c0cd85370b3a204c01f83b900a20d04b2c85870852024434495350e4217d43b182a728520c7442495791f16447c8f6870323d501461dc94290b3a00fc03894110146002c2fa8dd30aa60144409819b013e53140b3409f90c64a340e8809e814704fc09d940280e30144a1485f5033618ec31c800b0b3a14dc0bd815b014601c20adc813270e1a24a2440a3814600fc0ad81678e560cea0adc0a30bea64342ce853703361feca148529022a3cac0ad40a380a23c54028817b014617d431c863b0e1a1c7ca14815b833614dc2ce88130b0e10a4986817b254e0fa440a81bc814718e431d870d0016066c2ce94290bea14dc038c8631f2e171416e930d07d24a9a028c3bd007e01443668335051901462fa819b007e204c005859d0a6e01c43448587014601442aa88590321028e2ce80511ba501c6409819b0b3a14dc051815b0b0e1a4403885c7073e059a0adc0a30aaa2164005859d0bea374c0ad83bd28520c740cd863b0c7200fc214868f03a21e541348025051a0b6404981670502051409781f5073a0a5c15b91392432095c8bb42b7a3fa1d943b3920e852f050c02f900a85030e74b704269819a11d475d40a3a852066c0bd80710afe10a434781b7037a028c42a8280814705ec0cd803f102618ac005859d0bea661c051943480e3056c40994290bea0c740cd863b0c7200fc005859d0a6e4a342c38691048a0094038998710ba0b6ca62833a80e3171c2e1885904d20524038812f0f2a3d0c05542699da63ccc1318e7482b7204c0cd803f001616742fa853702b6215442c82691ba60a5c2c38eb91e7a052c3ca8caa852f05ec0cd942908521a3c0db81bd0503532c95342699026056c42c819b0c7618e401f800b0b3a14dc0c88587085209a40bd854f004a328c79d4269833614dc2ce8813007e18ec31c815b10b206442c38429001607443ca807913a604fc75d809308ea00940b3839d23f631d48ff4243800e2cba0e8c149029650020c8c5c31d72052c09f8eba82b717d40cd803f102618ac005859d0aaa661c0bd943500a2028e31d86390bea14dc2c38429004a328c05182db0519028e23a885d1d76174c09b80ab05820a3201fc59d0a6e066c3fd88130c7618e4315800b285217d401f83b9063a056ca049535261a161c344842903221554cc381b502f606dca1a802511c2074465196a5029a125c05182eb05190746c4689f900f263648de92190eee484a0c8c19b0a6e1674409815b0b0e1a249869535285217d41dc831d007e21643cb8191221a46f48a991b92376095c3b280788323066c29b859d1026056c2c38689007e54d442c8797261a50a42fa83b9063a064403c98f1242e1da490c41bd8c7618e40ff93290169064647081bb2481056ea1485f507720c7401f86770726064442c815b037a19fc77a8ee705f63cf20decf391dea3b4c7738f330c9a0adc3d18e7503763ae20adc68b0d0a1e5c77a815b1da506462aa8051836a3ae201fc19b0b3a14dc01f930d074a3c1201fcf1507720ef402882971026002c0cd859d0a6e5024a9a8587085206443d6803f037a3ef41348aa316de5fac5b141bd807e01441de83b90a6e16740cd94092a6a204c2c38689052e17d4935879721f6347c55191352372094c8b9403f801601441dc85370b3a066ca0495351026161c21481910c7618e42fa8853007e0a049148c790aa500fe0058051077a0ee429b859d03365024a9a88130b0e10a40c88853052e17d40de803f102a18720dec2970bea14dc38f92472a82579c1348b6f259e2db20c8c2970c5617d42aa998702f606dca1a88e11546064425188f52bcd064631d86391f7a328c191405180a218d4ab694290bea02a2028d4290bea0144054c3b906390146395800b033616742fa853700a20b440c8998701525e2a0c8c0510e561c84409863b0c72002c0cd859d0bea)) (q (ReplayFast.packedGroup 6 0x8040c4d38d00620844010800f042e061c0c490368323001c4b3418f941227d20c4c6450c661fc499187ee82ef1ffca3b416b8c5656aa0b3d96f03d1057e0038b80821316fcac440ff80220854a86401f803e008e0038b7e803f17c42d182052d22588c9db861b282614440038b8716ee2dec5bc94d9170100665ca937917bd00460038011003e17d401189350032062430283f10a720fcc2ce9987032e03fc3d6858704021fd4beb821881ff004400f85f5004624d400c81890c0a0fc429c83f30b3a661c0cb87ad0b0e51343fa89692fae5a4410c4023800e008c1fa801f00220624302883f17260714a8893a91285008e0af8011003e17d400c83f1330e1eb4bdd401f81fe006400f97ed0431007e00f802281ff001c4b240238046001c4ae8965272a2522011c0ff2a46004200fc0112f3a062200cc0ff000e2582008c167000e042407f80110046007c00c896512c21edcb6b416781fe042432186310fd20a0c8f741098212001c4b480ff000e51344b041098212001c4ac80230032004400f922d2dad0426318863903122f9407f81670d8a09643d68031000e20fc008802307e6007c00c895d12c25b5c4a295f92f6a252408492752afa3e9c3fe41678be25e62087c05d140e27fa07fc16701fe06240b58507021e51ac18f410f843203fc0c4816b0a0e059c08783f307e2001c4ae831b02ee04cc09790df1d0a13dc4a24177843246dc27b93f682d705dc0b582191092059c003895d129225ec278950082ef05ac0b386310c7e1cb410c89bb01fe0624003895d1292259427893fd0a1a09044a2416b82ce03fc0c4863f0c6200c4288946b021e132c3969463024e04ccac3815a82cf03fc86c80ff1432001c4a282190b2227a49d2415f800e25a2082c1ed198d03fe0c486052d3a004432180230c8e007c318801902be059c1af8007121201ec4b280ff13760864a90937b12ba25a428e957e81ff057c0038965031203fc2d4863f0c6200c4b5d8ed9129204144ae872d0df20f141a091a682cf057c07f85a9031218fc318800712ca24fc0b396bb1db225244ae872d27b9059e01180070032004400f83f119ca5b5c916821882bf03fc991821913762124003816681ff03fc10089bb0432001c0af8167933625ea0afc011003e00640c486052d3a008c003807b214e4dec4b440ff840e06241fa863f07e6007c31c801901fe298c269850f0eb206bcb5f415b9f8204ee176806e821306241f883f518fd041e880910b06ca40d2082c909065e2572074c59301cf0d1ca1193a4814363f4844406f800e02845b58d0900dd028609d80e716de0a340748105166202845b684f109ee2d945b1925d01ca4932050c105166203a40ad893901422af45b9818f31d653e2082c0e91272057c5b68105020e0f6455e818f31d64e92083c1052fb103a608480e8820b01bc2c8966116c5039e09d806f127624e4146810716c25f043fc8b3102be2db4082951301ce07fc08487d124a20f92082c06f2f822cc40af8b6d07b202840824107851a04ec0838b3107722a8cbbd8b6d148a0f640b380a180de53ccb2b80a0820f041c99c8167a89a2dca0afc06f09ca13c427b8b6716ca4e4c5b1413b82762dccc4783d9318a2dbc4c880e882b729141ec413b80de21a409d943d166204141e1916f16dd04ee0ad8b61027650f4598413b82be569c2c9813a82bf21a4082806e82b721a4037960716c6056c598937b0209056e3ff806f269e33f46698b6d154608e40d0410583fe0f32037c06f16d604145b1988314e104ee1de8b6e820b04145b785a5020a2dbc0378b6b027629c4c58922d02b62d9407384fd0802323c5b6410580de2dac08280e9a45a039a037c13b01d22dcc5f2833f16da06b403740e981d22dbc434803114e20c640af829881d3078cb6680e882bf00c41dd966a82b75404c479883318a62c407383d916c62dbcc448b64827f0c5c809413b96ce04ec598950f14e104ee53880eb027e04ec5b5413f8402632a09dc4e70b5504265b3893909ce137c0508a7128e62d8a082c00716d60414a148107afda0f62082c00716d629c408298b116c904160038b5f14e22dac146944d2aa22dcc1ec96572bae2db2074c0e7271a039c0748007151503a6a879935000e2cc2073c00716d102ae005821704220ef41da976900e20a0ca984095800e258c4af97051265002e408819b012a0ef4a9283b907c20144003800b12be5dec49940a3800e2eaa04ad511007e025441f85f50a6e16749c388110c0e4b94a2480a324c21d4c055818d07a502ae41f85f510225124a8885370b3a4e1c01f809501461b7c42e87ad0c0e49840e2875325ca0ef407380ab000e03a45a1979707722cba074c0e92f422f42074c1e7060e51cc25d85db25ad028e3ad841f0145039e41f85f50062218c97c810729da5122055c0070015028e2ce81070c924be43e7828d1002326a04ac83f2672039c3868749051a1c849e8400b801620fc01f85370b3a4e1ca8888110336025499c80e7014645ac43d8955073a60e204ac83f0bea204403b895b0062514443192f92892130491c923f2f19002ea8888110336002c00b801d2a4a256c1f0944b014624cc084894b01562202005c3b9077a002c29b859d270e5444074839d07c20254c1c80e6812b182c5eb8b410b26072cada93d303ca176c0638f6528e6) (q (ReplayFast.packedGroup 6 0x147c055821101ee0ac40798025009e0da411584aa864b1e14a2b422b867e0194079836d28ad02ae07980f70a3e08441b9822b004a013c055422b86e60cdc28f83250f32199c1158289001a08dc0ff81dc845703dc0798373044a08ac1088025039a182429e8327066e0894032815b024e00aa192c0f301ee0844192822b060e0092192c51f06e60cdc97e83730a3e0e4c1928229066e03ec10887610f3e0a6496381ef03b90c9619b8324872703cc07b86e90dce0c721b9c0f3065a0db438f8337077e54b40919456863b1824aba823d84220094158823c8623173c2df8047047b013c254417d842205f411e945e860f0e141b9945e83171944219818a853b3f5c7d183651fd509f682991a106ca46fa0d8c869012106961de935a8123001c18881a5062206c414e8007245a2f1c0ac8b410362031c04883bd07ca0a5a0d8c1b10622001c6488bd7000e0c1c5f98bd88363001c03b827d0bda4ef40d8427d80ee0c7413e42a7854e4b121c6c2a72bb10c9e153832680df3c8c0374325854e0c921c5d6a900dd035e06b806e871324c403741c7838e01ba16bc2d700dd0a86150806e856b0ad4037411d823a01ba1c3c2a72ced0e0e1538ca083bb077403743818f9601ba15cc2b900dd0ade15b806e81eb03d4037437f900201ba1bed57d00dd0dee701806e86f30a9c6854377a2ba01ba06fc0df00dd0dd6153930a86e30a9c55f436f99ea01ba1b6c2a725410da64cf806e86bf0a9ca274359854e65321a9c2a729e90d461539728869f0a9c47a41f983f201ba1a6c2a72cf10d2e153947a868b0a9caf44343854e573219fc2a72b8d0cf6153928e86770a9c94443398e2a01ba170c2e100dd0b8e171806e844f089c0374237854e08da16dc2db00dd0b4e169806e85cb0b9403742df85be01ba164c2c900dd0b36166806e85ab0b5403742d985b201ba167c2cf00dd0b1e163806e85830b040374225844a01ba118c2a7046108ce1538232845f0a9c1174335854e0cea199c33500dd0cc6199806e865b1c8c03742eb85d601ba191c72700dd08a6114806e851b0a9c146431f866201ba065c0cb00dd0346068806e863b0c4400385ef0b4618649de92552bbe13545a08ba327e62ef2185c72b00dd09f603b829d061609f4188856506390c2e188883106160c4418b831f077a050a18fc0072d9e2ec218bc007178d0a7618b80c700ee662c13e8205000e2f6c1e1815f271a0a7218bc0c7062e01dc10280770286017c18e40d581aa01ba18ec00727f22d0218bc27d02862f8c188c00717b50c1e003922d3162620c5e38bb131122e8a17dc34717210bb61a38a7485d3001c53742e78dd6051a008c01119e10b76008889085a3004416e40d78022035a15dc011057504c60088130856b004415a411d80220472064c011019100ee008803a8073004401c40b5802202d215cc01116310ade008871681eb004407a42b18022328a156c01126f90aae0088ee0853300446d8429780221f42140c01125ed05860088160810b0044042425980221c32122c01128d109060088d9e843f0044a7d4219802260e210bc0112905083600896f283f30044b7841e9802252320f2c0112889074600881f8838b0044a7841bd8022210a0d6c011264d0646008931a82fb00440be418980224ec20b6c01126d9058e0089266828f0044324402580220092073c91930ca0ac40b640c1800e2de2055c0110419025600881b7018101ee7748ef3055639f2038c2d5251d0146038805100f613742738e0480f7058c038cb0700e213942748afa80e32c1c57b84fd1be10146711857d09e637ca010c8050559005e390806e801f005c0078282803b42b484482af1f6d005e007800712c601c40038095148a24cc00b8bf312cd005e003821703121f744a0400f800e02ac49980e700e2001c010800f003a084c10b8017028e4ce403d83c5068e6394028414781ce001c010800f003a005c4b383bd26f201ea073c0ab00e2001c04a895f1266164c0038021001e007400b944d12ce4ce4073807a815707840558147080601c48f081e10422085cbd383bd07cd051e03887d7282206d40de40ab835a01c404a8191289a5e8c3de95b50f5a02acc75981f147902aea2681e1000e051c0558966832306440f281d10322001c010800f003a085c00b8071038a062414187dd00f507160388191042e071414187dc838b001c010800f003a005c4b3807b17c607120e8c09503a229140c881e5800e258a0f1c19b076107460038932838b0ef44af41bd8422085c0d0d089218a0d8c8754191837a06840c8800712be0ef49bc8940837b0684003944d12cd06860de81a1012a01c40e280ab028d0716003818901d225020dec1a1000e02540de85d9129d06f65898094834306840d6c00712bd0686a53863b0c821d6c00382110042003c10b807112b626440c381a1051a63e20d0c007012a0084007801d002e5b5c2c585d92a42241467a95bb043d051e003893326c2250204ac095028d06264088213042e0f840d183b0812b001c04a8071034224140188211042e062410088b3126606b4a8b8940835b191431980ab077a1fba0d0c205031102560c881470342001c4998071012a06f40d6895e837b00c410882172a5e5eea0d6c0710062084410b98f92a621f5c8f04095800e258c04a8831077a4cd44a041a180e2) (ReplayFast.packedGroup 6 0xc3c8e680fb05d903d619c832301ea06242c38689023905f6048875d047e44e48ec8363244105c602680650f863bfc0b6ced106c63cfa0b2c30b0505056e7808ed306c63d020acc06502ca0d520a9c3e723ea418c1b39122816302c4829414b81da06d40d040ed831e445c07691da82830f9c900912b06c6473209dd1c906c647e2099c13322520d94888413386ce0d848e54131a0ae40e41b19066825301949ad98d7009a048e900912b06ce41a2084d4c721110386070912d22260d9481d40e181c247441b0906a81e744bc836836123a503be897921506ce41b2076c36720b503861b1836720b1037e06f84fd09f230d206fca9109ee2a6a051c4f109ca028a069c7c31d463a441b08ea6819b028402640739fee44840398f66813b43d4819836521dd02560e5809d051a0a0c066809500164f4c00392d71a0217645d698ea819b0a0c146809d0396001c06693d3150e079c96b80f10bb62f0c1b78bb6819b056404e40c1839605c496b4095813a072c9b0809515be294c003828d050629d496b8d010bb62e341b78b8a812b02540f083e3013a4d840038065001e0a0c10b922d171d02ae08c8fa0813b02740189361077a076204ec04d013a00c400397a30f7a4d840ec82830156002c5e240ab813a001c0189830813b001c0d94095a6c2001c01881d902b22e62046c849050502160bd802480ff001c5d2404d80ca00c4011828300fe01940038b83001e02142ec85db16fa03042cd94110fae5854c448f63009a02340af93e9037a03b2046c06500fe001c5c180850bb22df44c883210bb60304146988916ee28545bd836f310629ca042c065010a1054190408580fe01940038b831322021203fc00700ca01fcbf68b8480ff019403f944d064101fe2c9800700ca01fc5ba87f9245a2df467093a50f5a176c0609363303e2ddc813815e80ff01940f692e50b26001c032807f2a3a2dd40ac8b87245a002c5be408580ca001c9168b7c80ff01940038b3280df062443d406983fe079200ac0010506011c000806503da0a3497480d505a60dfc00a808d03fe01fa00ac047000201940f6806f051a0dfc338801500d222249728357262e03cc0f981f103de08441e285a9012a5d340e1406f802a01a44448047000201940f682110c1207fc0cb9329051a0354169837f00de19c43f7807f254a14dc2ce829710ee161a03fc2110222053404280c480d311c428380f9008e17dc41f829b039e0c72023c007002a024402387390ada08fa023c047002a0244a8a806917aa177403f847126d218345d4407f81220c6c3ae8bc3237a1394909814b21d101a69c18047aa2a011c0038bd300d217cc0ce4069808e00540038be10122084439e806901aa0334091809d23da1d74aad850708e2357c07c9369136604c41a9857300fd027633682a723d901a60238015000e2f84048873d042201a404e812323d902765f0873d063646f416991ec80d31d74aad90c91abe3d6421282a7056d011e055804700d20274169836f000e0054048831b0eba08fc8de40bd8cae4b6a055c28d000101a60328068813b0c2c06a837d0276027418f92a880d30c2c06a837d00d2217a03fc17d253901a62e785f710a61f9425792d12539011e00a804706de0b1c048875d000e0c22023c5f706ea01941b8403796ee1a845a5402b8c6a11cc0f440158a3e00ac00a8333065a03540a88037002a0ccc1b492a9008e071c94e4047802a035419983690056147c0a8840101bd00de144879e802b005428f871f005601a4023821104d209140ff803680d317dc38f851f066e0cf425581092d06092c43240158a3e005419b833d032e01a48818f6f017901a600a802b066e0cf428f835d0e8e07fc0a740378a3e00ac023821100fe07d419e823d0179005601580ab00d259a428f82110246011c00a826d028246148d1927f006d02ae015812300d259a4a0c408d819a073cc37407f8a3e054c066807e80d300ac04680cd00d1023628f802b02a20d343ce4047808e01040a8407f822248d200ac02b011a033400a8069b252048c0774015811a0054066874901c2048c69f401581a60334015851f0422182433684a5047a124c034874d0a3a0a640b6853b063a175400a81eb246901a6108823d048a147c0558069041a1e72034c02b0a3e084418e801500fe01a486e92348157147c138879c811b00ac28f8151015604a41a7835d067a023494e4129867617cc1a784ac8157147c015812302a201040ad823d04de048ca0c402b81e600ac196836d015617dc094812302661294a2b412981e600ac196836d01561294336851f02520cdc0ab8041046e0194a2b4129815600ac24f84a50e1e0cb433685bf01f6147c118838700ca055c3c78785053d00ae05585f3045617dc091802b024e04cc1ae815b067a4a741a58dbc805708ac05585f30a3e00ac250833d253a0cdcbf8402b8a3e02ac2fb822b024612ac094879b069600aa115c0ab0be60da494e875701e603dc1088369009e009418392a8815702ac115800d047a08cc199838906d2035423992a900ca633c0ad4233815608ac006823d0a3e0cf411984ab0cce04a43cf423d8cda08cc196422b815603ec07980f70a3e084401282b1047a013c020831108e60da4255836d067e0194192822b0f1e0a7e14f834510f10a7e231800706922e7414f8ba88457)))) (q (q (ReplayFast.packedGroup 6 0xd4c3339232806f03ac07280370a2e08442e4853b0af216ec2b784af06a20cfc020846506b20714389807a81d70194789407ba27601ea072c5c90b76017c25780df1e25030674a8f1106ca3bda045cef3041e39f202fc2df1e2500de2e485790b7615bc25384a908c2117c1a682e2804720ac2c383a1023d007e3a7874b0321005e003801f14e6005c0ba401f8046001c02f8b77002e2ccc00f815f006e03940788b7b17ca541c5bf959316f1017e003801f02be00dc00b8b3300460394078826716f5008e00380171666022c5c1805f00465f045ba801f02be00dc0f6804d2f0a1ce43a88b7b018255c41bd8b788117001c00f815f006e003c00b810516f62ccc078808b16ee0aac5c28ffb02ce2dfa045c01f02be001c00b8b331ff62dfc26f8591308d007e00380eb0116007c5c2408b800e03ac5bf810b002e2ccc0458007109203ac5bf8763006e01342d0938116f2583c68340eb800e003c91689ed03d22df45bb947316f1022e5c1826d00bd00de0038b87002e621c599401781fa001c07c8b8316ea1fe4075808b16fe00dc0af804d2fae1eb442f8017069e570a07cc0eb006e057c00785a9045a001c0c140eb800e03ac1e285a901fa182402689d50492457a075c00717062e1404597ed16fd022e04580371ff6057a045c00714e603e400380eb16fe03f45ba803702be003c026808b170e04fc00b825910be2df43d684e10b1633845c1413f8632001c07e8b75006e057c0268b850bba50345a58331235503ae003803702be03f45ba80eb170e05dc14a8b7a81d700dc0af800706322f945bd80eb006e057c07e804d235604fc19898a7078d03e60038a73009a03e45bc9973040503e6003803702be01344608b7f01f22e14b2b818381162e1a07cc00714e601342ee93a50b260de45c1408b800e03f49bc8b74806f001c18d818314e600dc5bf801f2d92588c5c28b7b1a1e2de201bc007030629cc01b84f109ee13945bc8b7727262dea01bc007030629cc01b80f916f500de003818314e6062c5c3819703fe4ca418d800f006e169c045820116f25404ade8b7d0b2614dcb02940f17064b54402803a8403003ca39950116f900de39f87630efe0aa41e280368317001c07e96c716e9060e00380fd16ea060cb638b868307001c1008b7f2bae2e0c0c5899103062df20c5c00703162dfa100c00701fa2dd410085a32d8e2e1cb488b85040a2decb5d939516f1081666a8b790bde48ac93b8b7707222e0a07cc197000e07fcb6482bd16fe03e45bb418b800e45445c240fd81fa01348f140fd8346001c1f08b8701fa2ddc102818b16f620e4003818510da51343fa873920ee2e0a0c5c00707c2062a102c00707c208120f4c5db162d03f600383e101fa07a45bd82010416143c310420b800e08165c3914d012107a6003818b84162e1a07ec00707c22e1c41c81a316fe062c07c962116f503e607e800f000e620cac98a7316f203ec283847103ea044407c8f190049062e0038b7f0b220f845c388390c12003c0f581ef2c422decbec9883245a564c4f68b8514e62df45bc80912b9214dc38d847103d100ae316802a805f00bc0c54023840a008a04fc725013d01861098060842b0854123426f989a0baa10cc83f051e003c10c95c10f4a1472116c83f09c25294402882d0f02217c032822c824b202c09242238b4e088a11fc23f012109b61028a7284d3458489382551f1d018604d80610049091e33f82e6847b198c8e14233877a16a41e2882707c608cc11b817100ca5b8416984688473097412d8f7e846f08e42454233877a0f8c0dd81b700ca0f1406283bd31ae013485f907f06c240aa115c057005904e60a2813905d501ae895806b23f5085e2d4882c821306ec084420d8372498a104c1ab03724c32035d16300d63f7a0efc1df04ae413c1b0919c83bf451c1b0904081bf037c00b8282838f0f8c07a418f840e063a0cec0070091041e08381318262412c1b1905082630d848cf40f5826604c2070c53300da038206fc1df01be03d417082db038e07fc0ce41f3800e01520f3c06531ad0676026800700aa06740d941df81ea0b84141804d10b203b20e5d6532449059687f81652091071e06f80f505c20134094810882cb0d9c8cc4129a85a1e945068c8303ed037e07a82cf05c20b6c0188129037603340e38089011e037c86f81650a65071e0e9839f2cb904a607a82e105b6019409482510166071c1cf8246838f013403280ed2ea221641399263105216743f6412981ea0b3c17082db009a04a405881df0396412417b82f305ea41a48399047038e3fb20efc04d05b60b8407a80b1059e43fc17b82f305ea5e9c89c90f7038e3fe20e5c04d05b60b8407a80b1059e0d848c182f705e60bd4bd391d922ae403c0e3c3a5295904a6094819d90b20a0a094c129078a05c2094c2e101ea04a40ce41b3a21a414c1b391be833b013403283c7073a048a094c3b907c604a206fc031012a037c0bf418f8412408c81740f581ea0ef41dc81b5031e05c46a882fc831f06d40db82e105b65f2a0bec1df02e3001c0b6c095165d03d60dc81b503560b3c16d80f504e64afc8568eb92176397c179909881eb03d4141415b809a01940b698c8823b44348df8363234103d60dc81b5036e06ac17082e505b60194007804d26b605c40ad80f507ca05040fd800702fa) (q (ReplayFast.packedGroup 6 0x18e0268065036a06940d04027877a624c013405f8b52019431586352a6a0182011c04d0296037c2dc83bd02b600241e285a9009a019401883570f52069431786370c7a200c1bf806100466484364841f0896111c05980ef01ca028c03c4009877a16a4032800f045a0a341f28008804f0ef41f3804d00ca05040d281228013009c06f8043283e06d400440438b8225e2004c3c5077a2124032800f0b5208b40048037004e010c0cb80df0b724fa4026941101ea0d5c0ac87a90f860d5402f862f0c7a200c0fe93eb003600340dd80612786161c9bb80db00c60484039807d06ce47c47ee921123e901f68908fbf2422448a039cf6706ce3e42021c19700ca003c026824b25520404169807328be01f40dd80412626010c0e8407d80fa02ac06381190405031e7c68f9104ea3e12055cfdd06ca3f5203ecf4f01564132039c1b5036e076a013c065001e16a411683c5001200dc1de804d0062081c1f3805f21aa21bc85f824b05a60d940ed81b72055002606f85b900ca003c2d4822d27d20f141de804d06660a84004862f0a7618f413b8803108264840308159020206941aa802310ba0afc006818d2be60f9c289817102a61e6c9528027220a46c41b3904c804f013401381bb02fe41fa013c26900e6097c1298f728013019400782b501be0a8419985a9045a0f141de804d06ae0024063807d026605a488e8c9b0bea0e3c2e982bf07ce05b49f3802702764492013c265004d04ce063807d0666037c004879f078a0ef410b857b0b0a4e742dc85a9038604d4c7340c78666037c00487970f3e144c032800f0b5208b49f480c727161d82063c3c5077a16a49f4824d066600240328357001e08b402685c1057e0f9c063813301ea273c0b640c780ca003c2d4822d078a0ef42e082bf0bea0ccc06f80090f3e144c12580c7036a06dc8bf976282db00c4072816d2a3e090a063c065001e16a411683c5077a0afc1f393e9049a0ccc06f80090f3e144c3cb83570b720134832876100ca18b411a8171008208e406382651ee500261de806506ae037c15083330b72003c2d4822d27d20f140268825035a1ad42dd85bd0b7e17042fa8147057e0f9c104818d2a5200246bc81f9035e06ac0ab80f50f0e27c43784009809a0194004911d31ba03d2104c74b2a79078e3e787e1028d069e0a681a702cd05fe815836721a904c608f82a4820f00c404a817e813b041c098809d04b6078a0f4cf17255a0532098c13104c2094c0f44127809609ba01cc1270196034401c4205812a001c5a3944d1685067e003819f17650616003804d2a4216bc2d6986d0abe06149978b9881bb001c04a8b4726f22cd2001c00301b904b6003812c840746c41b2919a8403001c5ab8b3f065207fc53f413f800e0134018813f171e03a45e241e9a08a45541b2917083c744cc81e8365222906763de8b54832314dcc30418b808a0574911885117f1060642a885b0cc6019400781250af649240c44125a8920854b1d8124810b06040424003a52a000a031c0632a6e130c2154183aece0b2a01bc007006d05de1dc819c82eb0c6c18b411fa452047c1754167812a086a0afc0350cae121c94c413f800e2f22096c031173e2f14ac9988313fe246c1468368811f0134018807702863014096408b811e022a09ed19324320c048b9411f814e3dea082c7e10f9e00fc0a340fd8062573c5e883132b2a050a07cc2fb234100de01b8a8681e342ec862832f05d903ae0269231169901c60a681a7012a01c2072c00716ad02ee10480ba818f3bbc931914a8183010465240bb88525b8a05cc5bd2a7d02be89a90f704ba3db2047c29d0566487c8eb836520e1022e8c1904906ca466203dc1e3078d01c601b8aa080c3003c156821680bf16a4c77835506ae635c17788032785013e30381ed015d010e02d8024806f00dc9bc8314806f0ef4003944d1505005e00b827f006d005e00b807100be010c19e8285050e5834045404380be019400b804f0a6e424c2e4853d0b76010c1c58eed05923ba417a8e8700c259f2021c01700be01941128537212601ec20b849901aa3bb478680651e121dd4021407b80be01c4045405f802e013c339807b109214dc84985c90a7615e42dd856f06be4aa43f8961f050a017cb0684670716125c779808f01721f0479a8e7b1ce23cbc08c8773018d02e6026815f1e161dcc786408f92360cbc18b4071802e013c29b853d070a061a01bc017067a14dc84985c90af216ec2b780bb00e200da03dc5371e26019400b835f00f614ec84992a90ce6172c1e287ef06fd01ee00b853721263c4c032835f05be17242dd80df095a113c74e92d107160b4c7988f371de639cc73e877302322c9202fc5790ade1464bb54037a5a20e2c1a0401781d601ec0208017011e08ba00bc03700f6005c1638ee919b23ad4216805e802f01ec66c8eb5002d01ee03d8f12802f14f429d835b002d01ee2b7857908ca0a3406f80e480bf037c026853b0a7a0a0c1ad884900be01ec06086d901710396af085cb0b76217414140c19cee39ec1b28e7880f73a6c79a83651df9017e7908e9706ca3be200bc0c1002d00de2bc856f006e3dd416a834308c900de2bc856f006e1194333835300bd00de2bc856f258e117c09e803732e60b7cbdb8ee9042243f477682df05ea3a1a01bc5790ade03940758037071a) (ReplayFast.packedGroup 6 0x6d40a89751009203b4a9b823c80a3007c00d828d05820b1c02580b300ca00241e383a52dc1012e0dd8065003e002414683c700360b1c160804b073e4902025c1b703760a340394023803e004c004828d05060b1c06f82c100ca003c026819700460f1c0dd81b7038217e403a804b073a0b740bb80b08097065c30481fb283e560c02d85cd008603fc043823c8047007c00d8009051a0b1c160806501660f1c1cf83a50756008c0df81b50092012a011c197003e004c2fc81fb325e01d200fc01300120a3414180df059a0b04032800f003e0ee4011829100a2016401b82bf029a0f94c678043052e561202cc3e5061d014614680230522007c00982cd058207fc01b817929be0c3a011c3b900260a3400f8197058e0b3416080752b0e17e40ff8a5f006e1a2cb8a8178803f004c00482048037002417e801380120a3416382c100ca014402c80130036065c3f980768037004c00d862f00b20a341418051107e181c00482c705820134032802302e223841e381bb036e20449cd963b1906027442d801f01b1008e009801b0c5e0164146828300a21bac41f8607058e037c16080650772297c1498357036e0224011885b003e04c2009c01b0c560a0c028883f0ebe004c0b7824e803701443af8013003659141dc945c80370a0c41f828d00a20884375806100b2002416382c100ca006c03183e300ef17e452f83c680c701943f983b902e1006e03b8065051a0a0c028875f2c7620fc30380a7172645fc00d8059058e0b040268063013901de146828300a21d7c41f860700120b1c06f82c100ca216c0c8811e80b30144375807d00b20ee404583e300c1016603e8283107e0a3406f807910ba16ec028867f00ee00241638607059a0b0403283c710224e6c3af839d22fe008c02c87510f0e54a48c340598cfe0164366408b8c5e01f414680512b0e0b34160806507720a441ab81a7051a0b1c1dc807d00f201340da81c680fb0a34141883f00f20dfc06f804300120b1c02895870dd60b34032800f009a00c40cb87f3078e0ae40fa81b50ebe006c031936b042a071435c80e080f30144375828300ca003c42d86630312049203bc0510dd60a0c14680df00ca003c0f198ac80a30194141883f2f0a002414683c700a20a4443c880b06ae21f430382c7009a532c03b80ed296e07ac0c04077850620fc43e94cb2c760194bc28009078e014413d829110f2202c2c085850c0e003c0da80770bea2e4cb85817b03e20aea03bc065051a0d5c00482c7009a45fc152958503410146141883f2f0a002414680df05820134018879700a2050c03b80e915bd01d614680df05821e5c028809080e70b1c066405180a2486490b8769237101be01a88e9252602fa035c0330395018e03296d1320221ea030c065001e07b4037405f9f120d847a84051b1e246ec3b287732379012e0d186091d0501260268eff1da20d8474f40278096587a00fc04d00ca034a00bc06500120f1c1ce8335009a0b4c0a540098012005c1de81e6802f00241e28061077a1eb401882830fae012400b80e500f2017c17480072a4261b42a08b54802f012400483c5003e5d2c2d48065018a0ef4411882700c2009c0cb81c30c120a0c3e4885b0ce208c406f8bf5216e4aa4125800f0062018c80894a7213a0a040f5954500a2005c2984063812200dc195817903de46ca024c009078a0ef4030801f0506019485b800f09c2001c1f280492365014601880c1095601b4182402584aa08aa00fc009077a0a3400f80250ec60194007806300a20f92031c009104e0ef41e285a9102e08dc0354025804a06d403083c5009a0d0403a403d809a02bc7b8806306c2095c8374025878a01841a080cd003e0a3406f82eb0012209c1de87ad078a05a40db802511c2017a012c3c511fd007e1468009104e0f1416c8073003e00940db817c804b01cc066401f878a0a3403982d901be01841de804d0062009401b801f0122001c0d4818501f1007e00488270f2e065c03083bd001216a4032800f05061f5c42a801f07ca507c16281fb262617340c581c2804b0024032800f05061384039828d05b20184004882710460ef41e285a9009a0a0ca53966503e6009403c800701e100963048065001e013447089cf007a0904a2f81df32ba3af40e78199004901ce14682d900c20f140da807280eb07cc0584073809a001c02480b080c73dc41b0904504c63d32030c28300120f142d48065001e0184ba582dd004d018600483bd00c20f9441387ad078a018c0b481b72dc2017a031c5a9077a0184032800f009a0b74bd4406180121f5c41383bd0f5a0f142d48065001e0134a53931724d20f8c16e81692e9606dc02f800700c23e1c1a3928b171d0186026803103b20bec11d8f7121dd017e00380ea80a31384141402780120a341194023809a00c40c74021a1ee0d9c8bc40098506002498b8065078a008c1de89f10202014406f80430042013490091cd06ca41a2010c1b5283e0372004c065078a008c00488cf0042085a004c3c5004627c403283bd02020144169804d04fa0f9401183bd078a00242d48805294e20b4013807480a3092c0268065067e0e0c045402787c64f3c0f94023851a0ef40ad80090b520134032803101be16e4011802700c6065c076805f06ae1ea4317863d10060dfc0309969266254dc9e7805101dd))) (q (ReplayFast.packedGroup 6 0xce9b5800b003203ec146831f01be006c0098065001e01340188877101e02e40a38229003a0a4c09581c50d720454aa7402b80260194007885b2b0a1754015847b10160624af78376805721e423581dd2a8900a60098065008a049c0c3401180ca065c0ff932900460c7c30480df0026003c0188537315a0a5c2ce940f2c0a02d41b582d1002202ec2e8814d02aa078c37882c301aa1d2493680ce801700240038095050600ac014804d020e03a4a268b350016075a015c095020e48b410e4029812a2d0a00cc28d006200d40038009003260c45e84019806a001c00481d500320a0c06f8035006e00a400496510066004c032800f0a6e16742fa803f00920b4cc589883033e027c0de885d020a622c01586e9012612bc26a8401318a01fa024c01300ca02a41374019850600d40038037001248b409f8065001e62c40c2819f0122020400c988319222ea201ac28d0506001c06f80290062081c03287f3001201340248bd103b231f4532948b006a2f12024c0290062081c03287f30012037c02481ed009662b43d698b1009e5f5caeb905d0fea2b7c10c8878809f01943f9800903da003c5d982d701f9012e916813e809300a4018820700ca1fcc004804d06260c5400387f914fe48b4aa897d712362a1401ac7ad315900a614180331f6e004c856801b1ec2013414680291fea043401b82f521760b4c0b38d51000e0bb40ca40299092006c7b08013215a00cc7db803505a642ec08c8037139a006c7b082d32176046406f90e7109200a400990ad0062012423e8487090a436c86f90932ae60864c5640498db2025c06188a711e60bcc38490990c9a3a04871403581be439c00d8f61002642b40198fb7003a422401a90e9009211f443388ef116e5e6c12896393065012600d8f6100663edc018872921be046c24280e2806b0c0484c92ed21c6098c3b287028067006c0098031006a00cc146828305b2037c42490ad1ec2422485d97cb21ce27bc32c88bd11e60bd492288671fea1dcc3b4877508fa438c87495e521bd00d614682de806700c4103801300ca003c026828d05b2037c0198035009607b43f981b5009e012433180c931ae02c400380552f4e1e1c0f780f3022e0102024c007051a0b64018820700ca012c3f9802300360a4c0da80350066037cb288009001e0134c6b80490162517c06b806700aa6154bd386870f2d013e018820700ca012c3f98009009a0c54189800701d229fa025c1b5006e00cc14682d90062081c00d804d009607bc76f80b10082044c02f8f6c809700d40198031040e59440048065009614f4a2f81cd009e1fb442a88510bfd013e3d2800900ca17ccacf93af10aa12440b9404b8066019402688df2f4d00d6019828d05b200240268065133a06d446f804b006e067cbd38007001200c401a805080970a3406f803300ca002402587ed10b60b64b288855036a267446f8049023e036c0df97352b0a348c0188207032e003c3f98023009e07ac2ea959b08f6297ca9a86632b8a087ca29404f80360134018887b00c23bec331928331f601b4079404b806601942ce804b00b2013a025c031040e16746918033051a0b6401b804b0136101c02cc85b0505012e00380090062012c01a8bb300a362c45e8404b8b3a037c0cb801300ca003c0b180830b820e0201ac007006260c4003801b00960ee41d280b30069012e2c987ad2aca207201ad8b116a100ce0da8033051a0b640188207009a019407681b3006a06fc028804b00b61fcc02c80370aae044cadc8ff880b701340768033133a01941aa40598012006c02683b9073e001c059819d16b5012e028804d051a0b640d9801302ca00c4103836705ea012c7f64051809a0a3416c81b300260594018820705ea4084025c1ef024500ce0198282806b006c0268f6d1ea20d9c7cd4033851a0b64018820703c201941bf884103da00dc00381b5009a019401880ed0aaa06cc1ab83b9065208049168b548047019401a401b80ca002401983c7003606ec01181b7009a02841ce90d6806706ec009828b04f2074a011c0652fbd006e00d81bb1f6d007600981c90065006e0db804b0036008c00e804d0062081c05087a51906435a025c1b7004606ec094801b0199010605b804c8047006c02681b70211007600e801b015a004c01181c9055e0514844403580120f1a011c01d0046006c056801301be0bac097901d06064874b2482ff22e900ce06f82ea803b008c00d80ad0026465406f81c9028a0072011c01b015a004c379826f01ce04bc0a48333004600cc87f90032322196439b84850872229c479991b232e59248a282572326199422a867f32d100ce00d8013015a1bcc13780e7029204e4019848521bd00ce04b801b002602b4379826f025e00cc45388f3006a023443340359ff20c0c17f91392c9243da019c01b002602b437980e70272042c06180332111008e00d8013015a1bcc1378149025e039c09c810b1fc2008c01a8041316e030c04b90028083004c05686f301ce42b445388f3011a02f2011c01b002602b4379826f231e405c18182ff241259248b3401f809a46fc8da815f0f8201ba00dc01b04d601040328285046a06ec315965f0205006e00981bb2159004e00f801b0026002414682c7059a0b0402680650062008c02580b3078e066c1cf83ab00a264bc0388207037e) (q (ReplayFast.packedGroup 5 0xa3400c8065001e0044199801d01a201a40068169002e0064005828d00220ccc00e8065001e517c0fc80f700820134058801f074a008c12882f5051a00640088333003a0194007800d02d2002c00b945f03f2014c06f810b0036004c8ca8f7d005a43fa00fc00d02d2005c00c800b051a0044199801d00ca003ca2f81f901ee010402680b100260bd417c9144802f0064146801106660074068800d02d2002c0098065001e013400b81b302ca007c0f283ad05e60084026401f803207fc005401780ca003c0948edf141a00e2008c009000e007c006816900160a3406f8019003601340ff8197279e0044013831f32be008c141801702525e9c1d2803d05462d6a013c00d02d2006400581ff009a02c409481b28023006c00681690032002c14680df0216013403287f300460c7c8dd80b13132004200fc007001200a40058019051a0c3400e80cb00ca003c0688245001a05a400d81ff03861674004804d02ea0c6c56f8a6502850036004800700160a3400c801b00ca00343f9801f061a07fc1dc802905be053407d802706360242013c065061a037c81880272e9a492c3cb40298032002c03287f3051a0ee40ff830d0036003c00e80d103ca0e940598b5b16ba0c6c3fb9477036205845a940259f32481c90b802f22e9000e14680df0032042c00991951f9a463c2438002803f0064005800d0c120a3406f810b0036004c03283b9003e46547748f7d2092460410682d3228a009487f401f8032002c0068007051a042c00d801f05b20b4c19980291ea24f3c7d1903f32be025c052906e805300640058283051a037c0d183b90666005c42d82d305b21824085801b00ca06e40148f991e6e3f9c89b8097014a485ca9a819305e100a60dc8019051a037c00581a305060ee4199801705b207fc99480650fe6006c01481fb03ea053c1d385cd074a0a3400c833301220b4c16c800b0c12042c00d8013324e161c67f813d0eca193480f8f6b1fd244e404c806a80530a3400c83330122002c032800f01ee03ec09b8085047e1d7417892130ee2486200bc1ff0086005c0fb401f801a0ee400c800b000e182414680df0216006c032905323763bcc10686d900220b7c954974b1fa6025c00f40119f06454c02b80b3005a4432006c00d0022002c146801900ca037c0078023057e0c7c0ae83e5052e00a2006c00d0023002c00c81ff20610036146800b000e006c00c806503da0a0c008819703fe4ca4011831f009a182406f800f26b606e488e8029001a14f40ae811101f6566c015958327ca217401988790076399c111808f02d657cc01a82df063601748d08347171500d6026831b0239) (ReplayFast.packedGroup 3 0x4003801b0032042c14680df001a05a400581ff00220b7c169814d296e00142ef8197038616749e7929d0026008c143806500120f940f68879002a00c40c18763004a4ca407d81f10506003c087884921d6000c32a924511de4a441798f7922ce35148b9401385060a3400882df05a6006400d800b03fe05340068169296e00140f880fb032e070c2ce93cf253a055c9948009009a019401887f3073a011c294812d001e43ac1b28545239d003e032885510b656142b8400580ca003c16982df032e07fc00480df050607940fb9583044e010c46f800500f618dc0f440118016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38493 : (runProg 6 (evenMask 217) (s38493,get4 s38493 0) p38493).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2168 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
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
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6399 := (m.poolC false [18, 63] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h30 h32 h64 h76 h78 h87 h92 h93 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u28 := (R u92 Z1413 92)
  have u31 := (R u32 (R u29 (R u23 Z1574 23) 29) 32)
  have u96 := (R u32 Z1625 32)
  have u160 := (R (R u32 (R (R (R (R Z1648 u16 16) u28 28) u30 30) u31 31) 32) u64 64)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u212 := (R u160 Z3617 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u167 := (R Z3688 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3864 u216 216)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u136 := (R Z3395 u211 211)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s38493 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u43 Z3019 43),(R Z7098 u30 30),(R u1 Z3 1)⟩,⟨(R u76 Z810 76),Z4628,(R (R (R Z7817 u31 31) u64 64) u128 128),(R u76 Z810 76)⟩,⟨Z1768,Z5218,Z1768,Z1768⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5826,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u76 Z176 76),Z3263,(R Z7301 u16 16),(R u76 Z176 76)⟩,⟨Z1027,(R Z4764 u78 78),Z1027,Z1027⟩,⟨Z1955,Z5325,Z1955,Z1955⟩,⟨(R u113 Z2603 113),Z6102,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z348,Z3866,Z7423,Z348⟩,⟨(R u23 Z1161 23),Z4881,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2076,Z5487,Z2076,Z2076⟩,⟨Z2755,(R (R Z6532 u64 64) u128 128),Z2755,Z2755⟩⟩,⟨⟨(R u76 Z500 76),Z4233,(R (R Z7577 u64 64) u128 128),(R u76 Z500 76)⟩,⟨(R u92 Z1345 92),(R Z5123 u78 78),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u107 Z2238 107),Z5678,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2867,Z6824,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3078 u28 28) u64 64) u188 188),(R (R Z7172 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z907,Z4672,(R (R Z7852 u64 64) u128 128),Z907⟩,⟨(R u107 Z1818 107),Z5252,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2486 u128 128),Z5842,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R u65 Z227 65),Z3373,(R (R Z7324 u16 16) u31 31),(R u65 Z227 65)⟩,⟨(R Z1091 u87 87),Z4783,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1987,Z5389,Z1987,Z1987⟩,⟨Z2647,(R (R Z6232 u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z4030,(R Z7461 u31 31),(R (R Z377 u16 16) u136 136)⟩,⟨Z1213,Z4897,Z1213,Z1213⟩,⟨Z2092,Z5504,Z2092,Z2092⟩,⟨Z2775,Z6646,Z2775,Z2775⟩⟩,⟨⟨(R u107 Z556 107),Z4310,(R (R Z7642 u64 64) u128 128),(R u107 Z556 107)⟩,⟨(R u92 Z1389 92),(R Z5160 u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2274 107),Z5695,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u49 Z2902 49),(R Z6909 u31 31),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u109 Z3137 109),Z7203,(R u65 Z64 65)⟩,⟨Z960,Z4693,Z960,Z960⟩,⟨Z1864,Z5287,Z1864,Z1864⟩,⟨(R u113 Z2517 113),Z5859,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z269,Z3553,(R Z7349 u16 16),Z269⟩,⟨Z1123,Z4812,Z1123,Z1123⟩,⟨Z2028,Z5413,Z2028,Z2028⟩,⟨Z2673,(R Z6314 u30 30),Z2673,Z2673⟩⟩,⟨⟨Z394,(R Z4142 u78 78),Z7495,Z394⟩,⟨(R (R Z1252 u87 87) u96 96),(R Z5069 u78 78),(R (R Z1252 u87 87) u96 96),(R (R Z1252 u87 87) u96 96)⟩,⟨Z2168,Z5622,Z2168,Z2168⟩,⟨(R u23 Z2802 23),(R (R Z6712 u64 64) u128 128),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4449,(R (R Z7697 u30 30) u31 31),(R u92 (R u76 Z611 76) 92)⟩,⟨(R u92 Z1454 92),(R Z5176 u78 78),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u109 Z2317 109),Z5792,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2965,Z6942,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3207 u128 128),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1002,Z4716,Z1002,Z1002⟩,⟨Z1885,Z5303,Z1885,Z1885⟩,⟨(R u113 Z2549 113),Z5970,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3773,(R Z7388 u16 16),(R Z298 u78 78)⟩,⟨Z1139,Z4846,Z1139,Z1139⟩,⟨Z2055,Z5450,Z2055,Z2055⟩,⟨(R u113 Z2712 113),Z6394,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4180 u78 78),(R Z7542 u31 31),(R u65 Z443 65)⟩,⟨Z1315,(R Z5090 u78 78),Z1315,Z1315⟩,⟨(R u43 Z2214 43),Z5642,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2839 u87 87),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z724,Z4496,(R (R Z7773 u30 30) u31 31),Z724⟩,⟨Z1617,(R Z5192 u78 78),Z1617,Z1617⟩,⟨(R u45 Z2334 45),Z5809,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2989,(R (R Z7021 u64 64) u128 128),Z2989,Z2989⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u107 Z3035 107),(R (R Z7117 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4636,(R (R Z7831 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1774,Z5235,Z1774,Z1774⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5830,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u76 Z184 76),Z3322,(R (R (R Z7306 u16 16) u64 64) u128 128),(R u76 Z184 76)⟩,⟨Z1031,Z4768,Z1031,Z1031⟩,⟨(R Z1964 u166 166),Z5348,(R Z1964 u166 166),(R Z1964 u166 166)⟩,⟨(R u113 Z2613 113),(R Z6138 u31 31),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z352 u87 87),(R Z3980 u78 78),Z7430,(R Z352 u87 87)⟩,⟨(R (R (R u23 Z1170 23) u31 31) u151 151),Z4885,(R (R (R u23 Z1170 23) u31 31) u151 151),(R (R (R u23 Z1170 23) u31 31) u151 151)⟩,⟨Z2080,Z5492,Z2080,Z2080⟩,⟨Z2759,(R Z6578 u30 30),Z2759,Z2759⟩⟩,⟨⟨Z512,Z4238,(R Z7602 u30 30),Z512⟩,⟨Z1350,(R Z5129 u78 78),Z1350,Z1350⟩,⟨Z2242,Z5683,Z2242,Z2242⟩,⟨Z2873,(R (R Z6838 u64 64) u128 128),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u92 Z3094 92),(R (R Z7179 u16 16) u30 30),(R u1 Z36 1)⟩,⟨Z922,Z4677,Z922,Z922⟩,⟨(R u107 Z1830 107),Z5256,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2505 49),Z5846,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3412,(R Z7328 u16 16),(R u65 Z239 65)⟩,⟨Z1096,Z4794,Z1096,Z1096⟩,⟨Z1991,Z5398,Z1991,Z1991⟩,⟨Z2651,(R (R Z6257 u16 16) u30 30),Z2651,Z2651⟩⟩,⟨⟨Z382,Z4040,(R Z7466 u31 31),Z382⟩,⟨(R u32 Z1218 32),Z4901,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2096,Z5508,Z2096,Z2096⟩,⟨Z2779,(R (R Z6670 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R u76 Z593 76),Z4349,(R Z7657 u30 30),(R u76 Z593 76)⟩,⟨(R u92 Z1394 92),(R Z5164 u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z5699,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u113 Z2937 113),(R Z6919 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3158,(R (R Z7226 u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R Z984 u87 87),Z4698,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1870,Z5291,Z1870,Z1870⟩,⟨(R u113 Z2521 113),Z5863,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z273,Z3632,(R (R Z7365 u16 16) u30 30),Z273⟩,⟨Z1127,Z4831,Z1127,Z1127⟩,⟨Z2041,Z5417,Z2041,Z2041⟩,⟨Z2677,Z6330,Z2677,Z2677⟩⟩,⟨⟨Z398,(R Z4160 u78 78),(R Z7503 u30 30),Z398⟩,⟨Z1258,(R Z5073 u78 78),Z1258,Z1258⟩,⟨(R Z2177 u170 170),Z5627,(R Z2177 u170 170),(R Z2177 u170 170)⟩,⟨Z2815,(R Z6740 u31 31),Z2815,Z2815⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4458,(R Z7707 u31 31),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1484 29),(R Z5180 u78 78),(R u29 Z1484 29),(R u29 Z1484 29)⟩,⟨(R u109 Z2322 109),Z5796,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2973,(R Z6962 u30 30),Z2973,Z2973⟩⟩⟩,⟨⟨⟨Z139,Z3211,(R (R (R Z7271 u31 31) u64 64) u128 128),Z139⟩,⟨(R (R Z1014 u28 28) u148 148),Z4728,(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨Z1889,Z5307,Z1889,Z1889⟩,⟨(R u113 Z2553 113),Z6002,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z309,Z3800,(R (R (R Z7396 u16 16) u64 64) u128 128),Z309⟩,⟨Z1143,Z4869,Z1143,Z1143⟩,⟨Z2059,Z5473,Z2059,Z2059⟩,⟨(R u113 Z2719 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z459,(R Z4188 u78 78),Z7552,Z459⟩,⟨(R (R (R Z1328 u28 28) u30 30) u154 154),(R Z5096 u78 78),(R (R (R Z1328 u28 28) u30 30) u154 154),(R (R (R Z1328 u28 28) u30 30) u154 154)⟩,⟨(R u43 Z2223 43),Z5646,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2844,Z6788,Z2844,Z2844⟩⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u143 143),Z4512,(R (R (R Z7790 u30 30) u64 64) u128 128),(R (R (R Z749 u16 16) u31 31) u143 143)⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),Z5203,(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨(R u45 Z2338 45),Z5814,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z2993,(R (R Z7035 u64 64) u128 128),Z2993,Z2993⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u107 Z3044 107),(R (R Z7137 u30 30) u31 31),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4646,(R (R Z7839 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1779,Z5241,Z1779,Z1779⟩,⟨(R (R (R Z2458 u16 16) u64 64) u176 176),Z5834,(R (R (R Z2458 u16 16) u64 64) u176 176),(R (R (R Z2458 u16 16) u64 64) u176 176)⟩⟩,⟨⟨Z190,Z3327,(R (R Z7312 u16 16) u31 31),Z190⟩,⟨(R u92 Z1035 92),Z4775,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1976,Z5361,Z1976,Z1976⟩,⟨Z2626,(R Z6170 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z357,Z3998,(R Z7436 u31 31),Z357⟩,⟨(R u32 (R u23 Z1203 23) 32),Z4889,(R u32 (R u23 Z1203 23) 32),(R u32 (R u23 Z1203 23) 32)⟩,⟨Z2084,Z5496,Z2084,Z2084⟩,⟨Z2764,(R Z6594 u30 30),Z2764,Z2764⟩⟩,⟨⟨(R u43 Z531 43),Z4246,(R (R Z7622 u64 64) u128 128),(R u43 Z531 43)⟩,⟨Z1358,(R Z5133 u78 78),Z1358,Z1358⟩,⟨(R u43 Z2247 43),Z5687,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2882,(R Z6861 u31 31),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u45 Z3108 45),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z931,Z4682,Z931,Z931⟩,⟨Z1850,Z5279,Z1850,Z1850⟩,⟨(R u113 Z2509 113),Z5850,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z256,Z3420,(R (R Z7335 u16 16) u31 31),Z256⟩,⟨Z1102,Z4801,Z1102,Z1102⟩,⟨Z1995,Z5404,Z1995,Z1995⟩,⟨Z2661,(R Z6282 u16 16),Z2661,Z2661⟩⟩,⟨⟨Z386,Z4048,Z7480,Z386⟩,⟨Z1239,(R Z5058 u78 78),Z1239,Z1239⟩,⟨Z2100,Z5594,Z2100,Z2100⟩,⟨Z2783,(R (R Z6686 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4358,(R Z7665 u31 31),(R u92 (R u76 Z599 76) 92)⟩,⟨Z1412,(R Z5168 u78 78),Z1412,Z1412⟩,⟨(R u45 Z2309 45),Z5703,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2949,(R Z6925 u16 16),Z2949,Z2949⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z3184 u30 30) u64 64) u190 190),Z7236,Z87⟩,⟨Z989,Z4703,Z989,Z989⟩,⟨Z1877,Z5295,Z1877,Z1877⟩,⟨(R u49 Z2525 49),Z5867,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z285,Z3639,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z285⟩,⟨Z1131,Z4835,Z1131,Z1131⟩,⟨Z2047,Z5440,Z2047,Z2047⟩,⟨Z2681,(R (R Z6346 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨Z402,(R Z4168 u78 78),Z7509,Z402⟩,⟨Z1283,(R Z5080 u78 78),Z1283,Z1283⟩,⟨Z2202,Z5632,Z2202,Z2202⟩,⟨Z2821,(R (R Z6763 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4468,Z7721,(R (R Z665 u78 78) u93 93)⟩,⟨(R (R (R (R u29 Z1490 29) u30 30) u31 31) u157 157),(R Z5184 u78 78),(R (R (R (R u29 Z1490 29) u30 30) u31 31) u157 157),(R (R (R (R u29 Z1490 29) u30 30) u31 31) u157 157)⟩,⟨(R u109 Z2326 109),Z5801,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2979,Z6978,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z3237 u31 31) u191 191),(R (R Z7289 u64 64) u128 128),(R Z162 u12 12)⟩,⟨Z1019,(R Z4753 u78 78),Z1019,Z1019⟩,⟨(R u109 Z1918 109),Z5311,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2557 113),Z6022,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3816,Z7406,(R u23 Z320 23)⟩,⟨Z1147,Z4873,Z1147,Z1147⟩,⟨Z2063,Z5478,Z2063,Z2063⟩,⟨Z2731,Z6470,Z2731,Z2731⟩⟩,⟨⟨Z476,Z4204,Z7559,Z476⟩,⟨(R u92 Z1334 92),(R Z5100 u78 78),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u107 Z2227 107),Z5650,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2852,Z6795,Z2852,Z2852⟩⟩,⟨⟨Z764,Z4600,(R Z7801 u31 31),Z764⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5207,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2358 109),Z5818,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z2997,(R Z7056 u16 16),Z2997,Z2997⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3073 u64 64) u188 188),Z7160,(R u65 Z27 65)⟩,⟨Z894,Z4656,(R (R Z7847 u64 64) u128 128),Z894⟩,⟨Z1784,Z5245,Z1784,Z1784⟩,⟨(R Z2482 u128 128),Z5838,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u1 Z206 1),Z3353,(R (R (R Z7319 u16 16) u64 64) u128 128),(R u1 Z206 1)⟩,⟨(R u29 (R u23 Z1056 23) 29),Z4779,(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨Z1982,Z5385,Z1982,Z1982⟩,⟨Z2637,Z6214,Z2637,Z2637⟩⟩,⟨⟨Z365,Z4016,(R (R Z7453 u30 30) u31 31),Z365⟩,⟨(R u32 (R u23 Z1209 23) 32),Z4893,(R u32 (R u23 Z1209 23) 32),(R u32 (R u23 Z1209 23) 32)⟩,⟨Z2088,Z5500,Z2088,Z2088⟩,⟨Z2771,(R Z6622 u31 31),Z2771,Z2771⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4262,(R (R Z7632 u64 64) u128 128),(R u107 (R u76 Z547 76) 107)⟩,⟨(R (R (R Z1383 u28 28) u31 31) u155 155),(R Z5137 u78 78),(R (R (R Z1383 u28 28) u31 31) u155 155),(R (R (R Z1383 u28 28) u31 31) u155 155)⟩,⟨(R u107 Z2270 107),Z5691,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2889,(R (R Z6880 u64 64) u128 128),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u45 (R u29 Z3121 29) 45),(R Z7194 u31 31),(R u1 Z44 1)⟩,⟨Z936,Z4687,Z936,Z936⟩,⟨(R Z1859 u164 164),Z5283,(R Z1859 u164 164),(R Z1859 u164 164)⟩,⟨(R u113 Z2513 113),Z5855,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z263,Z3493,(R Z7340 u16 16),Z263⟩,⟨Z1111,Z4808,Z1111,Z1111⟩,⟨(R Z2018 u167 167),Z5409,(R Z2018 u167 167),(R Z2018 u167 167)⟩,⟨Z2667,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨Z390,(R Z4130 u78 78),(R (R Z7487 u64 64) u128 128),Z390⟩,⟨(R (R Z1248 u87 87) u96 96),(R Z5065 u78 78),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5618,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2787,(R (R Z6700 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4442,(R (R Z7681 u64 64) u128 128),(R u92 (R u76 Z607 76) 92)⟩,⟨(R u92 (R u76 Z1447 76) 92),(R Z5172 u78 78),(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u109 Z2313 109),Z5707,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2959,Z6933,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3202,Z7242,(R u1 Z100 1)⟩,⟨Z995,Z4707,Z995,Z995⟩,⟨Z1881,Z5299,Z1881,Z1881⟩,⟨(R u49 Z2529 49),Z5871,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3694,(R Z7379 u16 16),(R Z294 u78 78)⟩,⟨Z1135,Z4842,Z1135,Z1135⟩,⟨Z2051,Z5446,Z2051,Z2051⟩,⟨(R u49 Z2688 49),Z6374,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4172 u78 78),(R (R Z7531 u30 30) u31 31),(R u1 Z408 1)⟩,⟨Z1304,(R Z5084 u78 78),Z1304,Z1304⟩,⟨Z2206,Z5638,Z2206,Z2206⟩,⟨(R Z2835 u87 87),(R (R Z6770 u16 16) u30 30),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u142 142),Z4492,(R (R Z7731 u64 64) u128 128),(R (R (R Z694 u16 16) u30 30) u142 142)⟩,⟨(R (R Z1567 u93 93) u96 96),(R Z5188 u78 78),(R (R Z1567 u93 93) u96 96),(R (R Z1567 u93 93) u96 96)⟩,⟨(R u45 Z2330 45),Z5805,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2985,(R Z7005 u30 30),Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z3258 u128 128),(R Z7295 u16 16),(R Z166 u12 12)⟩,⟨(R u92 Z1023 92),(R Z4760 u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u109 Z1931 109),Z5319,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2576 49),Z6058,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z333,Z3847,Z7411,Z333⟩,⟨(R u23 Z1154 23),Z4877,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2067,Z5483,Z2067,Z2067⟩,⟨Z2748,Z6506,Z2748,Z2748⟩⟩,⟨⟨(R u76 Z488 76),Z4224,(R (R Z7566 u64 64) u128 128),(R u76 Z488 76)⟩,⟨Z1340,(R Z5119 u78 78),Z1340,Z1340⟩,⟨(R u107 Z2232 107),Z5674,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z2862 u64 64) u184 184),(R (R Z6805 u64 64) u128 128),(R (R Z2862 u64 64) u184 184),(R (R Z2862 u64 64) u184 184)⟩⟩,⟨⟨Z774,Z4616,(R Z7810 u31 31),Z774⟩,⟨Z1742,Z5214,Z1742,Z1742⟩,⟨(R Z2381 u78 78),Z5822,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u43 Z3009 43),(R (R Z7081 u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u107 Z3028 107),(R (R Z7106 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z812,Z4629,(R (R Z7822 u64 64) u128 128),Z812⟩,⟨Z1769,Z5219,Z1769,Z1769⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5827,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u76 Z178 76),Z3317,(R Z7302 u16 16),(R u76 Z178 76)⟩,⟨Z1028,(R Z4765 u78 78),Z1028,Z1028⟩,⟨Z1956,Z5344,Z1956,Z1956⟩,⟨(R u113 Z2604 113),Z6110,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3868,(R Z7425 u30 30),(R Z349 u87 87)⟩,⟨(R u23 Z1164 23),Z4882,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2077,Z5489,Z2077,Z2077⟩,⟨Z2756,(R (R Z6570 u30 30) u31 31),Z2756,Z2756⟩⟩,⟨⟨(R u76 Z501 76),Z4234,(R (R Z7587 u64 64) u128 128),(R u76 Z501 76)⟩,⟨(R u92 Z1346 92),(R Z5124 u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u107 Z2239 107),Z5679,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2869,(R (R Z6828 u64 64) u128 128),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u92 Z3082 92),(R Z7173 u16 16),(R u65 Z32 65)⟩,⟨Z908,Z4673,Z908,Z908⟩,⟨(R u107 Z1819 107),Z5253,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2490 49),Z5843,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3375,(R Z7325 u16 16),(R u65 Z232 65)⟩,⟨(R Z1093 u93 93),Z4784,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1988,Z5391,Z1988,Z1988⟩,⟨Z2648,(R Z6234 u16 16),Z2648,Z2648⟩⟩,⟨⟨(R (R Z379 u16 16) u136 136),Z4031,(R Z7462 u31 31),(R (R Z379 u16 16) u136 136)⟩,⟨Z1214,Z4898,Z1214,Z1214⟩,⟨Z2093,Z5505,Z2093,Z2093⟩,⟨Z2776,(R (R Z6650 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u107 Z557 107),Z4318,(R (R Z7652 u30 30) u31 31),(R u107 Z557 107)⟩,⟨(R u92 Z1390 92),(R Z5161 u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z5696,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u113 Z2921 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u109 Z3139 109),Z7209,(R u65 Z65 65)⟩,⟨Z971,Z4695,Z971,Z971⟩,⟨Z1866,Z5288,Z1866,Z1866⟩,⟨(R u113 Z2518 113),Z5860,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z270,Z3560,(R Z7351 u16 16),Z270⟩,⟨Z1124,Z4826,Z1124,Z1124⟩,⟨Z2029,Z5414,Z2029,Z2029⟩,⟨Z2674,(R Z6318 u31 31),Z2674,Z2674⟩⟩,⟨⟨Z395,(R Z4144 u78 78),Z7496,Z395⟩,⟨(R Z1253 u96 96),(R Z5070 u78 78),(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨Z2171,Z5623,Z2171,Z2171⟩,⟨(R u23 Z2803 23),(R Z6715 u16 16),(R u23 Z2803 23),(R u23 Z2803 23)⟩⟩,⟨⟨(R u76 Z613 76),Z4450,(R Z7702 u30 30),(R u76 Z613 76)⟩,⟨(R u92 (R u76 Z1455 76) 92),(R Z5177 u78 78),(R u92 (R u76 Z1455 76) 92),(R u92 (R u76 Z1455 76) 92)⟩,⟨(R u109 Z2319 109),Z5793,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2970,(R (R Z6945 u64 64) u128 128),Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3208 u128 128),(R Z7266 u31 31),(R u65 Z127 65)⟩,⟨Z1005,Z4720,Z1005,Z1005⟩,⟨Z1886,Z5304,Z1886,Z1886⟩,⟨(R u113 Z2550 113),Z5974,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3794,(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z299 u78 78)⟩,⟨Z1140,Z4847,Z1140,Z1140⟩,⟨Z2056,Z5451,Z2056,Z2056⟩,⟨(R u113 Z2713 113),(R (R Z6398 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4182 u78 78),(R (R (R Z7545 u31 31) u64 64) u128 128),(R u65 Z446 65)⟩,⟨Z1316,(R Z5093 u78 78),Z1316,Z1316⟩,⟨(R u43 Z2218 43),Z5643,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2840,Z6779,Z2840,Z2840⟩⟩,⟨⟨(R (R Z746 u16 16) u143 143),Z4502,(R (R (R (R Z7775 u30 30) u31 31) u64 64) u128 128),(R (R Z746 u16 16) u143 143)⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),Z5193,(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨(R u45 Z2335 45),Z5810,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2990,(R (R Z7026 u64 64) u128 128),Z2990,Z2990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u107 Z3037 107),(R Z7119 u30 30),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4639,(R (R Z7832 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1775,Z5238,Z1775,Z1775⟩,⟨Z2435,Z5831,Z2435,Z2435⟩⟩,⟨⟨(R u76 Z185 76),Z3323,(R Z7307 u16 16),(R u76 Z185 76)⟩,⟨(R u92 Z1032 92),Z4769,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R Z1965 u166 166),Z5350,(R Z1965 u166 166),(R Z1965 u166 166)⟩,⟨(R u113 Z2614 113),Z6142,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z353,Z3982,Z7432,Z353⟩,⟨(R (R (R u23 Z1173 23) u31 31) u151 151),Z4886,(R (R (R u23 Z1173 23) u31 31) u151 151),(R (R (R u23 Z1173 23) u31 31) u151 151)⟩,⟨Z2081,Z5493,Z2081,Z2081⟩,⟨Z2760,(R Z6582 u30 30),Z2760,Z2760⟩⟩,⟨⟨(R u43 Z525 43),Z4240,(R (R (R Z7604 u30 30) u64 64) u128 128),(R u43 Z525 43)⟩,⟨Z1351,(R Z5130 u78 78),Z1351,Z1351⟩,⟨(R u43 Z2243 43),Z5684,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2876,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u92 Z3098 92),(R (R Z7180 u16 16) u31 31),(R u1 Z37 1)⟩,⟨Z923,Z4679,Z923,Z923⟩,⟨Z1833,Z5257,Z1833,Z1833⟩,⟨(R u113 Z2506 113),Z5847,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z244,Z3415,(R Z7330 u16 16),Z244⟩,⟨Z1098,Z4795,Z1098,Z1098⟩,⟨Z1992,Z5399,Z1992,Z1992⟩,⟨Z2652,(R (R Z6259 u16 16) u30 30),Z2652,Z2652⟩⟩,⟨⟨Z383,Z4044,(R (R (R Z7467 u31 31) u64 64) u128 128),Z383⟩,⟨(R u32 Z1219 32),Z4902,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2097,Z5590,Z2097,Z2097⟩,⟨Z2780,(R (R Z6672 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4350,(R (R (R Z7659 u30 30) u64 64) u128 128),(R u92 (R u76 Z594 76) 92)⟩,⟨(R u92 Z1395 92),(R Z5165 u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2299 45),Z5700,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2942,(R Z6920 u16 16),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z3180 u30 30) u64 64) u190 190),Z7227,(R u65 Z69 65)⟩,⟨(R Z985 u87 87),Z4699,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1873,Z5292,Z1873,Z1873⟩,⟨Z2522,Z5864,Z2522,Z2522⟩⟩,⟨⟨Z276,Z3633,(R (R Z7366 u16 16) u30 30),Z276⟩,⟨Z1128,Z4832,Z1128,Z1128⟩,⟨Z2043,Z5431,Z2043,Z2043⟩,⟨Z2678,Z6334,Z2678,Z2678⟩⟩,⟨⟨Z399,(R Z4162 u78 78),(R Z7504 u31 31),Z399⟩,⟨(R u29 Z1266 29),(R Z5075 u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2178 u170 170),Z5629,(R Z2178 u170 170),(R Z2178 u170 170)⟩,⟨Z2816,(R (R Z6747 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4460,(R Z7710 u31 31),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R (R u29 Z1487 29) u30 30) u31 31) u157 157),(R Z5181 u78 78),(R (R (R (R u29 Z1487 29) u30 30) u31 31) u157 157),(R (R (R (R u29 Z1487 29) u30 30) u31 31) u157 157)⟩,⟨(R u109 Z2323 109),Z5797,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2975,Z6967,Z2975,Z2975⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z3234 u31 31) u64 64) u191 191),Z7281,Z141⟩,⟨Z1016,Z4732,Z1016,Z1016⟩,⟨Z1890,Z5308,Z1890,Z1890⟩,⟨(R u113 Z2554 113),Z6010,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u23 Z310 23),Z3810,(R (R (R Z7397 u16 16) u64 64) u128 128),(R u23 Z310 23)⟩,⟨Z1144,Z4870,Z1144,Z1144⟩,⟨Z2060,Z5474,Z2060,Z2060⟩,⟨(R u113 Z2720 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z465,Z4190,Z7555,Z465⟩,⟨(R (R (R Z1329 u28 28) u30 30) u154 154),(R Z5097 u78 78),(R (R (R Z1329 u28 28) u30 30) u154 154),(R (R (R Z1329 u28 28) u30 30) u154 154)⟩,⟨(R u43 Z2224 43),Z5647,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2846,Z6790,Z2846,Z2846⟩⟩,⟨⟨Z753,Z4589,(R (R (R Z7793 u30 30) u64 64) u128 128),Z753⟩,⟨(R (R Z1624 u87 87) u93 93),Z5204,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u45 Z2339 45),Z5815,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z2994,(R (R Z7036 u64 64) u128 128),Z2994,Z2994⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u107 Z3045 107),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4648,(R (R Z7841 u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1780,Z5242,Z1780,Z1780⟩,⟨(R (R (R Z2459 u16 16) u64 64) u176 176),Z5835,(R (R (R Z2459 u16 16) u64 64) u176 176),(R (R (R Z2459 u16 16) u64 64) u176 176)⟩⟩,⟨⟨Z194,Z3328,(R Z7314 u16 16),Z194⟩,⟨Z1038,Z4776,Z1038,Z1038⟩,⟨Z1979,Z5382,Z1979,Z1979⟩,⟨Z2628,Z6174,Z2628,Z2628⟩⟩,⟨⟨Z359,Z4000,Z7438,Z359⟩,⟨(R u23 Z1205 23),Z4890,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2085,Z5497,Z2085,Z2085⟩,⟨Z2768,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R u43 Z532 43),Z4248,(R (R Z7626 u64 64) u128 128),(R u43 Z532 43)⟩,⟨Z1360,(R Z5134 u78 78),Z1360,Z1360⟩,⟨(R u43 Z2248 43),Z5688,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2885,(R (R (R Z6862 u31 31) u64 64) u128 128),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u45 Z3111 45),Z7188,(R u1 Z41 1)⟩,⟨Z932,Z4683,Z932,Z932⟩,⟨Z1853,Z5280,Z1853,Z1853⟩,⟨(R u113 Z2510 113),Z5851,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z258,Z3488,(R Z7337 u16 16),Z258⟩,⟨Z1105,Z4804,Z1105,Z1105⟩,⟨Z1996,Z5405,Z1996,Z1996⟩,⟨Z2664,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨Z387,(R Z4122 u78 78),Z7481,Z387⟩,⟨Z1240,(R Z5060 u78 78),Z1240,Z1240⟩,⟨Z2101,Z5596,Z2101,Z2101⟩,⟨Z2784,(R (R Z6688 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R u76 Z602 76),Z4360,(R (R (R Z7666 u31 31) u64 64) u128 128),(R u76 Z602 76)⟩,⟨(R u92 Z1441 92),(R Z5169 u78 78),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u45 Z2310 45),Z5704,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2952,(R Z6927 u16 16),Z2952,Z2952⟩⟩⟩,⟨⟨⟨Z88,Z3189,(R (R Z7237 u64 64) u128 128),Z88⟩,⟨Z990,Z4704,Z990,Z990⟩,⟨Z1878,Z5296,Z1878,Z1878⟩,⟨(R u49 Z2526 49),Z5868,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z286,Z3641,(R (R Z7374 u16 16) u31 31),Z286⟩,⟨Z1132,Z4836,Z1132,Z1132⟩,⟨Z2048,Z5441,Z2048,Z2048⟩,⟨(R u49 Z2682 49),(R (R Z6348 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z403,(R Z4169 u78 78),(R (R Z7511 u64 64) u128 128),Z403⟩,⟨Z1284,(R Z5081 u78 78),Z1284,Z1284⟩,⟨Z2203,Z5633,Z2203,Z2203⟩,⟨Z2827,(R Z6764 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z689,Z4480,(R (R Z7722 u64 64) u128 128),Z689⟩,⟨(R (R (R u29 Z1492 29) u31 31) u157 157),(R Z5185 u78 78),(R (R (R u29 Z1492 29) u31 31) u157 157),(R (R (R u29 Z1492 29) u31 31) u157 157)⟩,⟨(R u109 Z2327 109),Z5802,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z2982,(R (R Z6981 u64 64) u128 128),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3250,(R (R Z7291 u64 64) u128 128),(R Z163 u12 12)⟩,⟨(R u92 Z1020 92),(R Z4755 u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u109 Z1924 109),Z5312,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2558 113),(R (R Z6026 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z328,Z3817,Z7408,Z328⟩,⟨(R u23 Z1149 23),Z4874,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2064,Z5479,Z2064,Z2064⟩,⟨Z2734,(R (R Z6490 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z477,Z4206,(R (R Z7560 u64 64) u128 128),Z477⟩,⟨(R u92 Z1335 92),(R Z5101 u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u107 Z2228 107),Z5651,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2853,(R Z6798 u31 31),Z2853,Z2853⟩⟩,⟨⟨Z767,Z4604,(R Z7804 u31 31),Z767⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5209,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2360 109),Z5819,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z2998,(R (R Z7059 u16 16) u30 30),Z2998,Z2998⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z3074 u28 28) u64 64) u188 188),(R (R Z7162 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z904,Z4662,(R (R Z7848 u64 64) u128 128),Z904⟩,⟨(R u43 Z1789 43),Z5246,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2483,Z5839,Z2483,Z2483⟩⟩,⟨⟨(R u65 Z221 65),Z3357,(R Z7320 u16 16),(R u65 Z221 65)⟩,⟨(R u29 (R u23 Z1057 23) 29),Z4780,(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z1983,Z5386,Z1983,Z1983⟩,⟨Z2643,Z6218,Z2643,Z2643⟩⟩,⟨⟨Z366,Z4026,(R Z7457 u30 30),Z366⟩,⟨(R u32 (R u23 Z1210 23) 32),Z4894,(R u32 (R u23 Z1210 23) 32),(R u32 (R u23 Z1210 23) 32)⟩,⟨Z2089,Z5501,Z2089,Z2089⟩,⟨Z2772,(R (R (R Z6625 u31 31) u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4266,(R Z7635 u31 31),(R u107 (R u76 Z548 76) 107)⟩,⟨(R (R (R Z1385 u28 28) u31 31) u155 155),(R Z5157 u78 78),(R (R (R Z1385 u28 28) u31 31) u155 155),(R (R (R Z1385 u28 28) u31 31) u155 155)⟩,⟨(R u107 Z2271 107),Z5692,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z2890 u128 128),(R (R Z6883 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u45 (R u29 Z3124 29) 45),Z7196,(R u1 Z45 1)⟩,⟨(R u23 Z941 23),Z4688,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R Z1860 u164 164),Z5284,(R Z1860 u164 164),(R Z1860 u164 164)⟩,⟨(R u113 Z2514 113),Z5856,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z266,Z3495,(R (R (R Z7342 u16 16) u64 64) u128 128),Z266⟩,⟨Z1114,Z4809,Z1114,Z1114⟩,⟨(R Z2020 u167 167),Z5410,(R Z2020 u167 167),(R Z2020 u167 167)⟩,⟨Z2670,Z6294,Z2670,Z2670⟩⟩,⟨⟨Z391,(R Z4132 u78 78),(R (R Z7488 u64 64) u128 128),Z391⟩,⟨(R (R Z1249 u87 87) u96 96),(R Z5066 u78 78),(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5619,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2795,(R (R Z6706 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4444,(R (R Z7684 u64 64) u128 128),(R u92 (R u76 Z608 76) 92)⟩,⟨(R u92 Z1448 92),(R Z5173 u78 78),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u109 Z2314 109),Z5789,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2961,Z6934,Z2961,Z2961⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3203,(R (R Z7247 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z996,Z4708,Z996,Z996⟩,⟨Z1882,Z5300,Z1882,Z1882⟩,⟨(R u49 Z2530 49),Z5872,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3756,(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z295 u78 78)⟩,⟨Z1136,Z4843,Z1136,Z1136⟩,⟨Z2052,Z5447,Z2052,Z2052⟩,⟨(R u49 Z2693 49),Z6378,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4174 u78 78),(R Z7533 u30 30),(R u1 Z414 1)⟩,⟨(R Z1305 u93 93),(R Z5085 u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2210 43),Z5639,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2836 u87 87),(R (R Z6771 u16 16) u31 31),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u142 142),Z4493,(R (R Z7732 u64 64) u128 128),(R (R (R Z695 u16 16) u30 30) u142 142)⟩,⟨(R (R (R Z1568 u78 78) u93 93) u96 96),(R Z5189 u78 78),(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R (R Z1568 u78 78) u93 93) u96 96)⟩,⟨(R u45 Z2331 45),Z5806,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2986,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z3260 u128 128),(R Z7296 u16 16),(R Z167 u12 12)⟩,⟨(R u92 Z1024 92),(R Z4761 u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1939,Z5322,Z1939,Z1939⟩,⟨(R u49 Z2579 49),Z6094,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z335,Z3848,(R Z7414 u30 30),Z335⟩,⟨(R u23 Z1155 23),Z4878,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2068,Z5484,Z2068,Z2068⟩,⟨Z2749,Z6514,Z2749,Z2749⟩⟩,⟨⟨(R u76 Z489 76),Z4228,(R Z7569 u30 30),(R u76 Z489 76)⟩,⟨Z1341,(R Z5120 u78 78),Z1341,Z1341⟩,⟨(R u107 Z2233 107),Z5675,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2863 u184 184),(R Z6810 u31 31),(R Z2863 u184 184),(R Z2863 u184 184)⟩⟩,⟨⟨Z775,Z4620,(R (R (R Z7811 u31 31) u64 64) u128 128),Z775⟩,⟨Z1754,Z5215,Z1754,Z1754⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5823,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u43 Z3011 43),Z7083,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u107 Z3031 107),(R Z7109 u30 30),(R u1 Z8 1)⟩,⟨(R u76 Z821 76),Z4631,(R (R Z7826 u64 64) u128 128),(R u76 Z821 76)⟩,⟨Z1771,Z5220,Z1771,Z1771⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5828,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z179,Z3319,(R Z7303 u16 16),Z179⟩,⟨(R u92 Z1029 92),(R Z4766 u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1959,Z5346,Z1959,Z1959⟩,⟨(R u113 Z2605 113),Z6114,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z350 u87 87),(R Z3978 u78 78),(R Z7426 u31 31),(R Z350 u87 87)⟩,⟨(R u23 Z1167 23),Z4883,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2078,Z5490,Z2078,Z2078⟩,⟨Z2757,(R (R Z6572 u30 30) u31 31),Z2757,Z2757⟩⟩,⟨⟨Z505,Z4235,(R (R Z7597 u30 30) u31 31),Z505⟩,⟨(R u92 Z1347 92),(R Z5125 u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2240 107),Z5681,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2870,(R Z6831 u31 31),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u92 Z3087 92),(R Z7175 u16 16),(R u65 Z34 65)⟩,⟨Z920,Z4675,Z920,Z920⟩,⟨(R u107 Z1827 107),Z5254,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2491 49),Z5844,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3378,(R Z7326 u16 16),(R u65 Z233 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z4786,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1989,Z5392,Z1989,Z1989⟩,⟨Z2649,(R Z6238 u16 16),Z2649,Z2649⟩⟩,⟨⟨Z380,Z4032,(R Z7463 u31 31),Z380⟩,⟨(R u32 Z1215 32),Z4899,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2094,Z5506,Z2094,Z2094⟩,⟨Z2777,(R (R Z6652 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R u107 Z558 107),Z4340,(R Z7654 u30 30),(R u107 Z558 107)⟩,⟨(R u92 Z1391 92),(R Z5162 u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2276 107),Z5697,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u113 Z2928 113),(R Z6917 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u109 Z3143 109),Z7210,(R u65 Z66 65)⟩,⟨Z982,Z4696,Z982,Z982⟩,⟨Z1867,Z5289,Z1867,Z1867⟩,⟨(R u113 Z2519 113),Z5861,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z271,Z3561,(R (R (R Z7352 u16 16) u64 64) u128 128),Z271⟩,⟨Z1125,Z4829,Z1125,Z1125⟩,⟨Z2032,Z5415,Z2032,Z2032⟩,⟨Z2675,Z6322,Z2675,Z2675⟩⟩,⟨⟨Z396,(R Z4156 u78 78),(R (R Z7500 u64 64) u128 128),Z396⟩,⟨Z1254,(R Z5071 u78 78),Z1254,Z1254⟩,⟨Z2175,Z5624,Z2175,Z2175⟩,⟨(R u23 Z2807 23),(R (R Z6730 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z618,Z4451,(R Z7703 u30 30),Z618⟩,⟨(R u92 (R u76 Z1459 76) 92),(R Z5178 u78 78),(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨(R u109 Z2320 109),Z5794,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2971,Z6947,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3209,(R Z7267 u31 31),(R u65 Z128 65)⟩,⟨Z1008,Z4724,Z1008,Z1008⟩,⟨Z1887,Z5305,Z1887,Z1887⟩,⟨(R u113 Z2551 113),(R Z5994 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z3795,(R Z7393 u16 16),Z300⟩,⟨Z1141,Z4848,Z1141,Z1141⟩,⟨Z2057,Z5452,Z2057,Z2057⟩,⟨(R u113 Z2714 113),(R (R Z6399 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4184 u78 78),Z7546,(R u65 Z449 65)⟩,⟨Z1317,(R Z5094 u78 78),Z1317,Z1317⟩,⟨(R u43 Z2221 43),Z5644,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2841,Z6781,Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u143 143),Z4508,(R (R (R Z7781 u30 30) u64 64) u128 128),(R (R (R Z747 u16 16) u31 31) u143 143)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),Z5199,(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨(R u45 Z2336 45),Z5812,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z2991,(R (R Z7030 u64 64) u128 128),Z2991,Z2991⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u107 Z3041 107),(R Z7120 u31 31),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4640,Z7834,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1777,Z5239,Z1777,Z1777⟩,⟨(R (R Z2456 u64 64) u176 176),Z5832,(R (R Z2456 u64 64) u176 176),(R (R Z2456 u64 64) u176 176)⟩⟩,⟨⟨Z186,Z3325,(R Z7308 u16 16),Z186⟩,⟨(R u92 Z1033 92),Z4771,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R Z1967 u166 166),Z5358,(R Z1967 u166 166),(R Z1967 u166 166)⟩,⟨(R u113 Z2616 113),Z6158,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z354,Z3984,(R (R Z7433 u64 64) u128 128),Z354⟩,⟨Z1201,Z4887,Z1201,Z1201⟩,⟨Z2082,Z5494,Z2082,Z2082⟩,⟨Z2762,(R Z6586 u30 30),Z2762,Z2762⟩⟩,⟨⟨(R u43 Z528 43),Z4242,(R (R (R Z7611 u31 31) u64 64) u128 128),(R u43 Z528 43)⟩,⟨Z1352,(R Z5131 u78 78),Z1352,Z1352⟩,⟨(R u43 Z2244 43),Z5685,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2878,(R Z6856 u31 31),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3099 u128 128),(R Z7184 u16 16),(R u1 Z38 1)⟩,⟨Z927,Z4680,Z927,Z927⟩,⟨Z1837,Z5277,Z1837,Z1837⟩,⟨(R u113 Z2507 113),Z5848,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z247,Z3417,(R (R (R Z7331 u16 16) u64 64) u128 128),Z247⟩,⟨Z1099,Z4796,Z1099,Z1099⟩,⟨Z1993,Z5402,Z1993,Z1993⟩,⟨Z2659,(R (R Z6262 u16 16) u31 31),Z2659,Z2659⟩⟩,⟨⟨Z384,Z4045,Z7477,Z384⟩,⟨Z1220,Z4903,Z1220,Z1220⟩,⟨Z2098,Z5591,Z2098,Z2098⟩,⟨Z2781,Z6678,Z2781,Z2781⟩⟩,⟨⟨(R u76 Z596 76),Z4351,(R Z7662 u31 31),(R u76 Z596 76)⟩,⟨Z1397,(R Z5166 u78 78),Z1397,Z1397⟩,⟨(R u45 Z2300 45),Z5701,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2946,(R (R Z6923 u16 16) u30 30),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z3181 u30 30) u64 64) u190 190),(R Z7230 u31 31),(R u65 Z70 65)⟩,⟨Z986,Z4700,Z986,Z986⟩,⟨Z1875,Z5293,Z1875,Z1875⟩,⟨(R u49 Z2523 49),Z5865,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z277,Z3635,(R (R Z7367 u16 16) u30 30),Z277⟩,⟨Z1129,Z4833,Z1129,Z1129⟩,⟨Z2044,Z5437,Z2044,Z2044⟩,⟨Z2679,Z6338,Z2679,Z2679⟩⟩,⟨⟨Z400,(R Z4164 u78 78),Z7506,Z400⟩,⟨(R u29 Z1267 29),(R Z5076 u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2180 u170 170),Z5630,(R Z2180 u170 170),(R Z2180 u170 170)⟩,⟨Z2818,Z6750,Z2818,Z2818⟩⟩,⟨⟨(R u109 Z657 109),Z4462,(R (R (R Z7711 u31 31) u64 64) u128 128),(R u109 Z657 109)⟩,⟨(R (R (R (R u29 Z1488 29) u30 30) u31 31) u157 157),(R Z5182 u78 78),(R (R (R (R u29 Z1488 29) u30 30) u31 31) u157 157),(R (R (R (R u29 Z1488 29) u30 30) u31 31) u157 157)⟩,⟨(R u109 Z2324 109),Z5798,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2976,(R (R Z6970 u64 64) u128 128),Z2976,Z2976⟩⟩⟩,⟨⟨⟨Z147,(R (R (R Z3235 u31 31) u64 64) u191 191),(R (R Z7282 u64 64) u128 128),Z147⟩,⟨(R u92 Z1017 92),(R Z4751 u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u45 Z1892 45),Z5309,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2555 113),Z6014,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u23 Z314 23),Z3811,Z7399,(R u23 Z314 23)⟩,⟨Z1145,Z4871,Z1145,Z1145⟩,⟨Z2061,Z5476,Z2061,Z2061⟩,⟨(R u113 Z2725 113),(R Z6458 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z466,Z4194,(R (R Z7556 u64 64) u128 128),Z466⟩,⟨(R (R (R Z1330 u28 28) u30 30) u154 154),(R Z5098 u78 78),(R (R (R Z1330 u28 28) u30 30) u154 154),(R (R (R Z1330 u28 28) u30 30) u154 154)⟩,⟨(R (R u43 Z2225 43) u171 171),Z5648,(R (R u43 Z2225 43) u171 171),(R (R u43 Z2225 43) u171 171)⟩,⟨Z2847,(R (R Z6792 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z756,Z4592,(R (R (R Z7795 u30 30) u64 64) u128 128),Z756⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5205,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2356 109),Z5816,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z2995,(R (R Z7052 u64 64) u128 128),Z2995,Z2995⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3047,(R (R (R Z7151 u31 31) u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4652,(R (R Z7842 u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1781,Z5243,Z1781,Z1781⟩,⟨(R (R (R Z2460 u16 16) u64 64) u176 176),Z5836,(R (R (R Z2460 u16 16) u64 64) u176 176),(R (R (R Z2460 u16 16) u64 64) u176 176)⟩⟩,⟨⟨(R u1 Z195 1),Z3351,(R Z7315 u16 16),(R u1 Z195 1)⟩,⟨Z1042,Z4777,Z1042,Z1042⟩,⟨Z1980,Z5383,Z1980,Z1980⟩,⟨Z2633,(R Z6198 u30 30),Z2633,Z2633⟩⟩,⟨⟨Z360,Z4002,Z7439,Z360⟩,⟨(R u32 (R u23 Z1206 23) 32),Z4891,(R u32 (R u23 Z1206 23) 32),(R u32 (R u23 Z1206 23) 32)⟩,⟨Z2086,Z5498,Z2086,Z2086⟩,⟨Z2769,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4250,(R (R Z7629 u64 64) u128 128),(R u107 (R u76 Z542 76) 107)⟩,⟨(R (R (R Z1381 u28 28) u31 31) u155 155),(R Z5135 u78 78),(R (R (R Z1381 u28 28) u31 31) u155 155),(R (R (R Z1381 u28 28) u31 31) u155 155)⟩,⟨(R u43 Z2250 43),Z5689,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2887 u128 128),(R (R Z6873 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u45 Z3113 45),Z7190,(R u1 Z42 1)⟩,⟨Z933,Z4684,Z933,Z933⟩,⟨Z1856,Z5281,Z1856,Z1856⟩,⟨(R u113 Z2511 113),Z5853,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z261,Z3489,(R Z7338 u16 16),Z261⟩,⟨Z1107,Z4806,Z1107,Z1107⟩,⟨Z2006,Z5406,Z2006,Z2006⟩,⟨Z2665,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨Z388,(R Z4124 u78 78),(R (R Z7482 u64 64) u128 128),Z388⟩,⟨Z1243,(R Z5061 u78 78),Z1243,Z1243⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5597,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2785,Z6694,Z2785,Z2785⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4362,(R (R Z7672 u64 64) u128 128),(R u92 (R u76 Z603 76) 92)⟩,⟨(R u92 (R u76 Z1442 76) 92),(R Z5170 u78 78),(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u45 Z2311 45),Z5705,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2957,(R Z6928 u16 16),Z2957,Z2957⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3191,(R Z7239 u30 30),(R u1 Z89 1)⟩,⟨Z992,Z4705,Z992,Z992⟩,⟨Z1879,Z5297,Z1879,Z1879⟩,⟨(R u49 Z2527 49),Z5869,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z289,Z3670,(R (R Z7375 u16 16) u31 31),Z289⟩,⟨Z1133,Z4837,Z1133,Z1133⟩,⟨Z2049,Z5442,Z2049,Z2049⟩,⟨(R u49 Z2686 49),(R Z6366 u30 30),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z404,(R Z4170 u78 78),Z7517,Z404⟩,⟨(R Z1301 u93 93),(R Z5082 u78 78),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2204,Z5636,Z2204,Z2204⟩,⟨Z2830,(R Z6766 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R (R (R Z692 u16 16) u30 30) u142 142),Z4484,(R (R Z7726 u64 64) u128 128),(R (R (R Z692 u16 16) u30 30) u142 142)⟩,⟨Z1563,(R Z5186 u78 78),Z1563,Z1563⟩,⟨(R u109 Z2328 109),Z5803,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2983,(R Z6984 u31 31),Z2983,Z2983⟩⟩⟩,⟨⟨⟨Z164,Z3252,(R (R Z7292 u64 64) u128 128),Z164⟩,⟨Z1021,(R Z4756 u78 78),Z1021,Z1021⟩,⟨(R u109 Z1925 109),Z5315,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2574,(R (R Z6028 u64 64) u128 128),Z2574,Z2574⟩⟩,⟨⟨Z330,Z3818,Z7409,Z330⟩,⟨(R u23 Z1151 23),Z4875,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2065,Z5480,Z2065,Z2065⟩,⟨Z2736,(R (R Z6492 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨Z478,Z4220,(R (R Z7563 u64 64) u128 128),Z478⟩,⟨(R u92 Z1337 92),(R Z5115 u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2229 107),Z5652,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2856,Z6801,Z2856,Z2856⟩⟩,⟨⟨Z772,Z4608,(R Z7806 u31 31),Z772⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5210,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2361 109),Z5820,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z2999,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z3075 u28 28) u64 64) u188 188),(R (R Z7169 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z905,Z4664,(R (R Z7850 u64 64) u128 128),Z905⟩,⟨(R u43 Z1804 43),Z5249,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R Z2484 u128 128),Z5840,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u65 Z225 65),Z3359,(R Z7321 u16 16),(R u65 Z225 65)⟩,⟨(R (R Z1089 u87 87) u93 93),Z4781,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1985,Z5387,Z1985,Z1985⟩,⟨Z2645,Z6222,Z2645,Z2645⟩⟩,⟨⟨Z369,Z4028,(R Z7459 u30 30),Z369⟩,⟨(R u23 Z1211 23),Z4895,(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z2090,Z5502,Z2090,Z2090⟩,⟨Z2773,(R (R (R Z6626 u31 31) u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u107 Z551 107),Z4282,Z7638,(R u107 Z551 107)⟩,⟨(R u92 Z1387 92),(R Z5158 u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z5693,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R Z2891 u128 128),(R Z6885 u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u45 (R u29 Z3125 29) 45),Z7197,(R u65 Z62 65)⟩,⟨(R u23 Z953 23),Z4690,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R Z1862 u164 164),Z5285,(R Z1862 u164 164),(R Z1862 u164 164)⟩,⟨(R u113 Z2515 113),Z5857,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z267,Z3496,(R (R Z7344 u16 16) u30 30),Z267⟩,⟨(R (R Z1119 u30 30) u150 150),Z4810,(R (R Z1119 u30 30) u150 150),(R (R Z1119 u30 30) u150 150)⟩,⟨(R Z2021 u167 167),Z5411,(R Z2021 u167 167),(R Z2021 u167 167)⟩,⟨Z2671,Z6302,Z2671,Z2671⟩⟩,⟨⟨Z392,(R Z4138 u78 78),Z7489,Z392⟩,⟨(R Z1250 u87 87),(R Z5067 u78 78),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5620,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u23 Z2796 23),(R (R Z6708 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u76 Z609 76),Z4446,(R (R Z7686 u64 64) u128 128),(R u76 Z609 76)⟩,⟨(R u92 (R u76 Z1449 76) 92),(R Z5174 u78 78),(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨(R u109 Z2315 109),Z5790,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2962,(R Z6937 u30 30),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3205 u128 128),(R (R Z7257 u30 30) u31 31),(R u65 Z117 65)⟩,⟨Z999,Z4710,Z999,Z999⟩,⟨Z1883,Z5301,Z1883,Z1883⟩,⟨(R u49 Z2531 49),Z5958,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z296,Z3765,(R Z7383 u16 16),Z296⟩,⟨Z1137,Z4844,Z1137,Z1137⟩,⟨Z2053,Z5448,Z2053,Z2053⟩,⟨(R u49 Z2694 49),Z6382,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4176 u78 78),(R Z7536 u30 30),(R u65 Z437 65)⟩,⟨(R Z1306 u93 93),(R Z5087 u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2212 43),Z5640,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2837 u87 87),(R Z6774 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R (R Z696 u30 30) u142 142),Z4494,(R (R Z7770 u30 30) u31 31),(R (R Z696 u30 30) u142 142)⟩,⟨(R (R (R Z1569 u78 78) u93 93) u96 96),(R Z5190 u78 78),(R (R (R Z1569 u78 78) u93 93) u96 96),(R (R (R Z1569 u78 78) u93 93) u96 96)⟩,⟨(R u45 Z2332 45),Z5807,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2987,(R Z7014 u31 31),Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z3261 u128 128),(R (R Z7298 u16 16) u30 30),(R u76 Z172 76)⟩,⟨Z1025,(R Z4762 u78 78),Z1025,Z1025⟩,⟨Z1943,Z5323,Z1943,Z1943⟩,⟨(R u49 Z2588 49),(R (R Z6098 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z341,Z3849,Z7419,Z341⟩,⟨(R u23 Z1158 23),Z4879,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2069,Z5485,Z2069,Z2069⟩,⟨Z2750,Z6518,Z2750,Z2750⟩⟩,⟨⟨Z495,Z4230,(R Z7570 u31 31),Z495⟩,⟨Z1342,(R Z5121 u78 78),Z1342,Z1342⟩,⟨(R u107 Z2234 107),Z5676,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z2864 u64 64) u184 184),(R (R Z6817 u64 64) u128 128),(R (R Z2864 u64 64) u184 184),(R (R Z2864 u64 64) u184 184)⟩⟩,⟨⟨Z776,Z4624,(R (R (R Z7814 u31 31) u64 64) u128 128),Z776⟩,⟨Z1755,Z5216,Z1755,Z1755⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5824,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u43 Z3016 43),(R Z7086 u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u107 Z3033 107),(R Z7110 u31 31),(R u1 Z18 1)⟩,⟨(R (R Z827 u78 78) u96 96),Z4632,(R (R Z7829 u64 64) u128 128),(R (R Z827 u78 78) u96 96)⟩,⟨Z1772,Z5221,Z1772,Z1772⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5829,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u76 Z182 76),Z3321,(R Z7305 u16 16),(R u76 Z182 76)⟩,⟨(R u92 Z1030 92),(R Z4767 u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1962,Z5347,Z1962,Z1962⟩,⟨(R u113 Z2612 113),(R Z6134 u30 30),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z351 u87 87),(R Z3979 u78 78),Z7429,(R Z351 u87 87)⟩,⟨(R (R (R u23 Z1169 23) u31 31) u151 151),Z4884,(R (R (R u23 Z1169 23) u31 31) u151 151),(R (R (R u23 Z1169 23) u31 31) u151 151)⟩,⟨Z2079,Z5491,Z2079,Z2079⟩,⟨Z2758,(R Z6574 u30 30),Z2758,Z2758⟩⟩,⟨⟨(R Z510 u78 78),Z4236,(R Z7601 u30 30),(R Z510 u78 78)⟩,⟨(R u92 Z1348 92),(R Z5126 u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2241 107),Z5682,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2872,Z6834,Z2872,Z2872⟩⟩⟩,⟨⟨⟨Z35,(R u92 Z3093 92),(R Z7177 u16 16),Z35⟩,⟨Z921,Z4676,Z921,Z921⟩,⟨(R u107 Z1828 107),Z5255,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2495 49),Z5845,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3380,(R Z7327 u16 16),(R u65 Z237 65)⟩,⟨Z1095,Z4793,Z1095,Z1095⟩,⟨Z1990,Z5394,Z1990,Z1990⟩,⟨Z2650,(R Z6250 u16 16),Z2650,Z2650⟩⟩,⟨⟨Z381,Z4038,(R Z7464 u31 31),Z381⟩,⟨(R u32 Z1216 32),Z4900,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2095,Z5507,Z2095,Z2095⟩,⟨Z2778,(R (R Z6669 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u76 Z592 76),Z4346,(R Z7656 u30 30),(R u76 Z592 76)⟩,⟨(R u92 Z1393 92),(R Z5163 u78 78),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z5698,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u113 Z2934 113),(R Z6918 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u109 Z3145 109),(R (R Z7214 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R Z983 u87 87),Z4697,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1869,Z5290,Z1869,Z1869⟩,⟨(R u113 Z2520 113),Z5862,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z272,Z3613,(R (R (R Z7362 u16 16) u30 30) u31 31),Z272⟩,⟨Z1126,Z4830,Z1126,Z1126⟩,⟨Z2038,Z5416,Z2038,Z2038⟩,⟨Z2676,Z6326,Z2676,Z2676⟩⟩,⟨⟨Z397,(R Z4158 u78 78),Z7501,Z397⟩,⟨(R u29 Z1255 29),(R Z5072 u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2176 u170 170),Z5626,(R Z2176 u170 170),(R Z2176 u170 170)⟩,⟨Z2808,(R Z6732 u16 16),Z2808,Z2808⟩⟩,⟨⟨(R u45 Z622 45),Z4452,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u45 Z622 45)⟩,⟨(R (R u92 Z1461 92) u96 96),(R Z5179 u78 78),(R (R u92 Z1461 92) u96 96),(R (R u92 Z1461 92) u96 96)⟩,⟨(R u109 Z2321 109),Z5795,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2972,Z6959,Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3210 u128 128),(R Z7270 u31 31),(R u65 Z130 65)⟩,⟨(R (R Z1010 u28 28) u148 148),Z4726,(R (R Z1010 u28 28) u148 148),(R (R Z1010 u28 28) u148 148)⟩,⟨Z1888,Z5306,Z1888,Z1888⟩,⟨(R u113 Z2552 113),(R Z5998 u31 31),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u23 Z308 23),Z3799,(R (R (R Z7394 u16 16) u64 64) u128 128),(R u23 Z308 23)⟩,⟨Z1142,Z4868,Z1142,Z1142⟩,⟨Z2058,Z5453,Z2058,Z2058⟩,⟨(R u113 Z2718 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z455,(R Z4186 u78 78),(R (R Z7551 u64 64) u128 128),Z455⟩,⟨Z1327,(R Z5095 u78 78),Z1327,Z1327⟩,⟨(R u43 Z2222 43),Z5645,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2843,(R Z6785 u31 31),Z2843,Z2843⟩⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u143 143),Z4510,(R (R (R Z7786 u30 30) u64 64) u128 128),(R (R (R Z748 u16 16) u31 31) u143 143)⟩,⟨(R (R Z1621 u93 93) u96 96),Z5202,(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u45 Z2337 45),Z5813,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2992,(R (R Z7033 u64 64) u128 128),Z2992,Z2992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u107 Z3042 107),(R (R Z7127 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4644,(R (R Z7836 u64 64) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1778,Z5240,Z1778,Z1778⟩,⟨(R (R Z2457 u16 16) u176 176),Z5833,(R (R Z2457 u16 16) u176 176),(R (R Z2457 u16 16) u176 176)⟩⟩,⟨⟨(R u76 Z187 76),Z3326,(R (R Z7311 u16 16) u30 30),(R u76 Z187 76)⟩,⟨Z1034,Z4772,Z1034,Z1034⟩,⟨Z1970,Z5360,Z1970,Z1970⟩,⟨(R u113 Z2617 113),(R (R Z6166 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z356,Z3986,(R Z7435 u30 30),Z356⟩,⟨(R u23 Z1202 23),Z4888,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2083,Z5495,Z2083,Z2083⟩,⟨Z2763,(R Z6590 u30 30),Z2763,Z2763⟩⟩,⟨⟨(R u43 Z530 43),Z4244,(R (R Z7617 u64 64) u128 128),(R u43 Z530 43)⟩,⟨Z1353,(R Z5132 u78 78),Z1353,Z1353⟩,⟨(R u43 Z2245 43),Z5686,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2879,(R Z6859 u31 31),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3105,(R Z7186 u16 16),(R u1 Z39 1)⟩,⟨Z930,Z4681,Z930,Z930⟩,⟨Z1849,Z5278,Z1849,Z1849⟩,⟨(R u113 Z2508 113),Z5849,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z249,Z3418,(R (R Z7334 u16 16) u30 30),Z249⟩,⟨Z1101,Z4797,Z1101,Z1101⟩,⟨Z1994,Z5403,Z1994,Z1994⟩,⟨Z2660,(R (R Z6264 u16 16) u31 31),Z2660,Z2660⟩⟩,⟨⟨Z385,Z4046,(R (R Z7478 u64 64) u128 128),Z385⟩,⟨(R u32 Z1221 32),(R Z5057 u78 78),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2099,Z5593,Z2099,Z2099⟩,⟨Z2782,Z6682,Z2782,Z2782⟩⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4352,(R Z7663 u31 31),(R u92 (R u76 Z597 76) 92)⟩,⟨Z1403,(R Z5167 u78 78),Z1403,Z1403⟩,⟨(R u45 Z2301 45),Z5702,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2947,(R (R Z6924 u16 16) u31 31),Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z3182 u30 30) u64 64) u190 190),Z7233,(R u65 Z71 65)⟩,⟨(R Z988 u87 87),Z4701,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1876,Z5294,Z1876,Z1876⟩,⟨(R u49 Z2524 49),Z5866,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z283,Z3637,(R (R Z7368 u16 16) u30 30),Z283⟩,⟨Z1130,Z4834,Z1130,Z1130⟩,⟨Z2046,Z5438,Z2046,Z2046⟩,⟨Z2680,Z6342,Z2680,Z2680⟩⟩,⟨⟨Z401,(R Z4166 u78 78),Z7507,Z401⟩,⟨Z1278,(R Z5079 u78 78),Z1278,Z1278⟩,⟨Z2201,Z5631,Z2201,Z2201⟩,⟨Z2819,(R Z6756 u31 31),Z2819,Z2819⟩⟩,⟨⟨(R u109 Z659 109),Z4464,(R (R Z7717 u64 64) u128 128),(R u109 Z659 109)⟩,⟨(R (R (R (R u29 Z1489 29) u30 30) u31 31) u157 157),(R Z5183 u78 78),(R (R (R (R u29 Z1489 29) u30 30) u31 31) u157 157),(R (R (R (R u29 Z1489 29) u30 30) u31 31) u157 157)⟩,⟨(R u109 Z2325 109),Z5800,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2978,(R Z6973 u30 30),Z2978,Z2978⟩⟩⟩,⟨⟨⟨Z160,(R (R (R Z3236 u31 31) u64 64) u191 191),(R (R Z7286 u64 64) u128 128),Z160⟩,⟨Z1018,(R Z4752 u78 78),Z1018,Z1018⟩,⟨Z1913,Z5310,Z1913,Z1913⟩,⟨(R u113 Z2556 113),Z6018,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u23 Z317 23),Z3813,Z7400,(R u23 Z317 23)⟩,⟨Z1146,Z4872,Z1146,Z1146⟩,⟨Z2062,Z5477,Z2062,Z2062⟩,⟨(R u113 Z2726 113),(R Z6462 u31 31),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z469,Z4202,Z7558,Z469⟩,⟨(R (R (R Z1333 u28 28) u30 30) u154 154),(R Z5099 u78 78),(R (R (R Z1333 u28 28) u30 30) u154 154),(R (R (R Z1333 u28 28) u30 30) u154 154)⟩,⟨(R u107 Z2226 107),Z5649,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2850,Z6794,Z2850,Z2850⟩⟩,⟨⟨Z758,Z4596,(R (R (R Z7796 u30 30) u64 64) u128 128),Z758⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5206,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 Z2357 109),Z5817,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z2996,(R Z7055 u16 16),Z2996,Z2996⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3052,(R (R Z7157 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4654,(R (R Z7845 u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1782,Z5244,Z1782,Z1782⟩,⟨Z2479,Z5837,Z2479,Z2479⟩⟩,⟨⟨(R u1 Z200 1),Z3352,(R Z7316 u16 16),(R u1 Z200 1)⟩,⟨(R u29 (R u23 Z1044 23) 29),Z4778,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1981,Z5384,Z1981,Z1981⟩,⟨Z2636,Z6206,Z2636,Z2636⟩⟩,⟨⟨Z363,Z4004,(R (R Z7443 u64 64) u128 128),Z363⟩,⟨(R u23 Z1207 23),Z4892,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2087,Z5499,Z2087,Z2087⟩,⟨Z2770,(R Z6618 u31 31),Z2770,Z2770⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4252,(R (R Z7631 u64 64) u128 128),(R u107 (R u76 Z545 76) 107)⟩,⟨(R (R (R Z1382 u28 28) u31 31) u155 155),(R Z5136 u78 78),(R (R (R Z1382 u28 28) u31 31) u155 155),(R (R (R Z1382 u28 28) u31 31) u155 155)⟩,⟨(R u107 Z2269 107),Z5690,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2888 u128 128),Z6875,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u45 (R u29 Z3115 29) 45),(R Z7193 u30 30),(R u1 Z43 1)⟩,⟨Z934,Z4685,Z934,Z934⟩,⟨(R Z1858 u164 164),Z5282,(R Z1858 u164 164),(R Z1858 u164 164)⟩,⟨(R u113 Z2512 113),Z5854,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z262,Z3491,(R Z7339 u16 16),Z262⟩,⟨Z1108,Z4807,Z1108,Z1108⟩,⟨(R Z2017 u167 167),Z5408,(R Z2017 u167 167),(R Z2017 u167 167)⟩,⟨Z2666,(R (R (R Z6291 u16 16) u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨Z389,(R Z4126 u78 78),(R (R Z7485 u64 64) u128 128),Z389⟩,⟨Z1246,(R Z5064 u78 78),Z1246,Z1246⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5617,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2786,(R (R Z6698 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4434,(R (R Z7677 u64 64) u128 128),(R u92 (R u76 Z605 76) 92)⟩,⟨(R u92 Z1443 92),(R Z5171 u78 78),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R (R u45 Z2312 45) u173 173),Z5706,(R (R u45 Z2312 45) u173 173),(R (R u45 Z2312 45) u173 173)⟩,⟨Z2958,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3193,(R Z7240 u31 31),(R u1 Z91 1)⟩,⟨Z993,Z4706,Z993,Z993⟩,⟨Z1880,Z5298,Z1880,Z1880⟩,⟨(R u49 Z2528 49),Z5870,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z292,Z3691,(R (R (R (R Z7376 u16 16) u31 31) u64 64) u128 128),Z292⟩,⟨Z1134,Z4841,Z1134,Z1134⟩,⟨Z2050,Z5445,Z2050,Z2050⟩,⟨(R u49 Z2687 49),(R Z6370 u31 31),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z405,(R Z4171 u78 78),(R (R Z7521 u64 64) u128 128),Z405⟩,⟨(R Z1302 u93 93),(R Z5083 u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2205,Z5637,Z2205,Z2205⟩,⟨Z2834,(R Z6767 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R (R Z693 u16 16) u142 142),Z4488,(R (R Z7729 u64 64) u128 128),(R (R Z693 u16 16) u142 142)⟩,⟨(R (R (R Z1566 u78 78) u93 93) u96 96),(R Z5187 u78 78),(R (R (R Z1566 u78 78) u93 93) u96 96),(R (R (R Z1566 u78 78) u93 93) u96 96)⟩,⟨Z2329,Z5804,Z2329,Z2329⟩,⟨Z2984,(R (R Z6991 u64 64) u128 128),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3255,(R Z7294 u16 16),(R Z165 u12 12)⟩,⟨Z1022,(R Z4759 u78 78),Z1022,Z1022⟩,⟨(R u109 Z1930 109),Z5318,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2575,Z6034,Z2575,Z2575⟩⟩,⟨⟨Z331,Z3823,(R (R Z7410 u64 64) u128 128),Z331⟩,⟨(R u23 Z1152 23),Z4876,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2066,Z5482,Z2066,Z2066⟩,⟨Z2745,(R Z6498 u30 30),Z2745,Z2745⟩⟩,⟨⟨(R Z483 u12 12),Z4222,(R (R Z7565 u64 64) u128 128),(R Z483 u12 12)⟩,⟨Z1338,(R Z5118 u78 78),Z1338,Z1338⟩,⟨(R u107 Z2230 107),Z5672,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2859,Z6803,Z2859,Z2859⟩⟩,⟨⟨Z773,Z4612,(R (R (R Z7807 u31 31) u64 64) u128 128),Z773⟩,⟨Z1731,Z5213,Z1731,Z1731⟩,⟨(R u109 Z2363 109),Z5821,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u43 Z3005 43),(R Z7074 u31 31),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z3077 u28 28) u64 64) u188 188),(R (R Z7171 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z906,Z4668,(R (R Z7851 u64 64) u128 128),Z906⟩,⟨(R u107 Z1815 107),Z5250,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2485 u128 128),Z5841,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u65 Z226 65),Z3372,(R (R Z7323 u16 16) u30 30),(R u65 Z226 65)⟩,⟨(R (R Z1090 u87 87) u93 93),Z4782,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1986,Z5388,Z1986,Z1986⟩,⟨Z2646,(R (R Z6230 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨Z372,Z4029,(R (R (R Z7460 u30 30) u64 64) u128 128),Z372⟩,⟨(R u32 Z1212 32),Z4896,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2091,Z5503,Z2091,Z2091⟩,⟨Z2774,(R (R (R Z6628 u31 31) u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u107 Z554 107),Z4296,Z7641,(R u107 Z554 107)⟩,⟨(R u92 Z1388 92),(R Z5159 u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2273 107),Z5694,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z2892 u128 128),(R (R Z6900 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u109 Z3134 109),(R (R Z7201 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R u23 Z954 23),Z4692,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R Z1863 u164 164),Z5286,(R Z1863 u164 164),(R Z1863 u164 164)⟩,⟨(R u113 Z2516 113),Z5858,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z268,Z3498,(R (R Z7345 u16 16) u31 31),Z268⟩,⟨Z1122,Z4811,Z1122,Z1122⟩,⟨(R Z2022 u167 167),Z5412,(R Z2022 u167 167),(R Z2022 u167 167)⟩,⟨Z2672,Z6306,Z2672,Z2672⟩⟩,⟨⟨Z393,(R Z4140 u78 78),(R Z7493 u31 31),Z393⟩,⟨(R (R Z1251 u87 87) u96 96),(R Z5068 u78 78),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨Z2155,Z5621,Z2155,Z2155⟩,⟨(R u23 Z2797 23),(R (R Z6710 u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z4448,(R (R Z7687 u64 64) u128 128),(R u92 (R u76 Z610 76) 92)⟩,⟨(R u92 (R u76 Z1453 76) 92),(R Z5175 u78 78),(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u109 Z2316 109),Z5791,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2963,(R Z6938 u31 31),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3206 u128 128),(R Z7263 u30 30),(R u65 Z118 65)⟩,⟨Z1001,Z4712,Z1001,Z1001⟩,⟨Z1884,Z5302,Z1884,Z1884⟩,⟨(R u49 Z2532 49),Z5962,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3769,(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z297 u78 78)⟩,⟨Z1138,Z4845,Z1138,Z1138⟩,⟨Z2054,Z5449,Z2054,Z2054⟩,⟨(R u113 Z2708 113),Z6386,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4178 u78 78),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u65 Z440 65)⟩,⟨Z1307,(R Z5089 u78 78),Z1307,Z1307⟩,⟨(R u43 Z2213 43),Z5641,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2838 u87 87),(R Z6775 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R (R (R Z697 u16 16) u30 30) u142 142),Z4495,(R (R Z7772 u30 30) u31 31),(R (R (R Z697 u16 16) u30 30) u142 142)⟩,⟨(R (R Z1571 u78 78) u96 96),(R Z5191 u78 78),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u45 Z2333 45),Z5808,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z2988,(R (R (R Z7015 u31 31) u64 64) u128 128),Z2988,Z2988⟩⟩⟩,⟨⟨⟨Z173,(R Z3262 u128 128),(R (R Z7299 u16 16) u31 31),Z173⟩,⟨(R u92 Z1026 92),(R Z4763 u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1953,Z5324,Z1953,Z1953⟩,⟨(R u113 Z2602 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3854,(R (R Z7422 u64 64) u128 128),(R Z347 u87 87)⟩,⟨(R u23 Z1160 23),Z4880,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2072,Z5486,Z2072,Z2072⟩,⟨Z2754,(R (R Z6530 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R u76 Z499 76),Z4232,Z7574,(R u76 Z499 76)⟩,⟨(R u92 Z1344 92),(R Z5122 u78 78),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u107 Z2235 107),Z5677,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z2865 u64 64) u184 184),(R Z6821 u31 31),(R (R Z2865 u64 64) u184 184),(R (R Z2865 u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z808 76),Z4626,(R (R (R Z7816 u31 31) u64 64) u128 128),(R u76 Z808 76)⟩,⟨Z1756,Z5217,Z1756,Z1756⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5825,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u43 Z3018 43),Z7095,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38493 ok38493)
