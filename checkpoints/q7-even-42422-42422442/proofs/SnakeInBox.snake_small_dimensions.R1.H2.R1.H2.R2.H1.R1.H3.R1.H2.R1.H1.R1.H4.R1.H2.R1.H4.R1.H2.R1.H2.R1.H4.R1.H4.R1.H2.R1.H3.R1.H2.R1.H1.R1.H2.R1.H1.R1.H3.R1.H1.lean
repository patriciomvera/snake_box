import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s35093 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 1098971775351783466) (lf 57349)) (node (lf 10551960982613777399822) (lf 16643981347) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356244535) (lf 100067638165556) (lf 35738356244535) (lf 35738356244535)) (node (lf 1013431976714764496) (lf 7674476113383164837896) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 40134926082057) (lf 3359055) (lf 8707800054874742849596) (lf 40134926082057)) (node (lf 26940786663433) (lf 954846689523630104) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874249) (lf 9372062984415078187066) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 9002749775282748817420) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9731956875) (lf 878288798419763216) (lf 9731956875) (lf 9731956875)) (node (lf 12819194023) (lf 1144008871808172060) (lf 12819194023) (lf 12819194023)) (node (lf 53331750395977) (lf 122604673695752) (lf 53331750395977) (lf 53331750395977)) (node (lf 130857723298000) (lf 7231862348601457147924) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 117108257235077) (lf 900812295390167080) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322573461) (lf 1144001175226941470) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120967257) (lf 122606686961702) (lf 8120967257) (lf 8120967257)) (node (lf 17114816699) (lf 1044938478381236284) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1204363) (lf 3211569) (lf 13959299120) (lf 1204363)) (node (lf 123156108132504) (lf 900799095143366672) (lf 123156108132504) (lf 123156108132504)) (node (lf 140200551866527) (lf 9372062981116543303732) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925351) (lf 8707601867903835865096) (lf 1925351) (lf 1925351))) (node (node (lf 110512261243017) (lf 3539287) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400875) (lf 837753097870065688) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769540) (lf 1117005965339246656) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16712016041) (lf 103363488743436) (lf 16712016041) (lf 16712016041))) (node (node (lf 26939175854089) (lf 89620398735384) (lf 26939175854089) (lf 26939175854089)) (node (lf 26941055115281) (lf 136347495432220) (lf 26941055115281) (lf 26941055115281)) (node (lf 696403) (lf 855760900584882188) (lf 696403) (lf 696403)) (node (lf 64329148440629) (lf 103364025614356) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10268893319) (lf 900827140072210486) (lf 10268893319) (lf 10268893319)) (node (lf 135801968418983) (lf 139648580960286) (lf 135801968418983) (lf 135801968418983)) (node (lf 761931) (lf 1826864) (lf 761931) (lf 761931)) (node (lf 9408965512754617893054) (lf 11006246948) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000343173) (lf 3359035) (lf 1062977062656868400) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 9371756716550672252944) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 9371846809433940754486) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 107761266884616) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476787339) (lf 3178857) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416811) (lf 1116976278525280280) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535388872717) (lf 116561655005256) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 8707745985290935238668) (lf 16040943787) (lf 16040943787))) (node (node (lf 114908697059465) (lf 107213926793244) (lf 114908697059465) (lf 114908697059465)) (node (lf 92487031319406406267060242) (lf 17046683676) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8117540287063797563540) (lf 122606285127700) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1117027413064843444) (lf 765702107344224292) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 84122774184073) (lf 1335360) (lf 84122774184073) (lf 84122774184073)) (node (lf 105016045559987) (lf 954855485616947240) (lf 105016045559987) (lf 105016045559987)) (node (lf 1827019) (lf 12617146428) (lf 1827019) (lf 1827019)) (node (lf 3326217) (lf 8560136017098110894116) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 130854501072956) (lf 10134560903)) (node (lf 30239321546759) (lf 9150485859658302554128) (lf 30239321546759) (lf 30239321546759)) (node (lf 1026937276495052932) (lf 12482773050) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 7231790286609372577804) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017453136398098436) (lf 3424633) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 59927477723149) (lf 1008893184392282140) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912858267791) (lf 136353267253326) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718443) (lf 7674692289463813898254) (lf 17114718443) (lf 17114718443))) (node (node (lf 10403094675) (lf 107212987432990) (lf 10403094675) (lf 10403094675)) (node (lf 33538661834773) (lf 837756396404949022) (lf 33538661834773) (lf 33538661834773)) (node (lf 2023641) (lf 122608298491966) (lf 2023641) (lf 2023641)) (node (lf 8121131113) (lf 103364830920752) (lf 8121131113) (lf 8121131113))) (node (node (lf 10671579283) (lf 139646433067043) (lf 10671579283) (lf 10671579283)) (node (lf 1548349) (lf 136350717116456) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 1098994320172548156) (lf 15101305045) (lf 15101305045)) (node (lf 3424537) (lf 103365233573926) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 155655) (lf 3162407) (lf 7674692304856976687146) (lf 155655)) (node (lf 88521357582479) (lf 1144050657881211000) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823350956087) (lf 954862082686713908) (lf 69823350956087) (lf 69823350956087)) (node (lf 1013431976446263456) (lf 7231790284410349322248) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 79791760605869320014209030) (lf 3539279) (lf 8781713131959281877052) (lf 79791760605869320014209030)) (node (lf 57727649128485) (lf 6715326495137909162008) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485861384) (lf 954873077803057216) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282196222757233557544) (lf 6936741460621285212172) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 113810124972175) (lf 107212048007184) (lf 113810124972175) (lf 113810124972175)) (node (lf 16040583339) (lf 100059853537308) (lf 16040583339) (lf 16040583339)) (node (lf 12396644407632368042000) (lf 1062972116733624328) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 15973810384) (lf 765693303735009300) (lf 15973810384) (lf 15973810384))) (node (node (lf 954846693886673028) (lf 13087604776) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702322458773) (lf 1116979577060163614) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901657) (lf 122606955397162) (lf 8120901657) (lf 8120901657)) (node (lf 2089087) (lf 747687701318516772) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3162419) (lf 16375513136) (lf 1597587)) (node (lf 303139) (lf 9663905808) (lf 303139) (lf 303139)) (node (lf 17114325151) (lf 8264979114614571089974) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 765686706665242632) (lf 1990891) (lf 1990891))) (node (node (lf 7379454317793297612932) (lf 3539291) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10994736881380117200906) (lf 900803493190172696) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560262142083443769480) (lf 1117009263874179136) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925227) (lf 129751768203276) (lf 1925227) (lf 1925227))) (node (node (lf 44531361882121) (lf 89620398833688) (lf 44531361882121) (lf 44531361882121)) (node (lf 1369129474381414440) (lf 1144024264971190300) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1728707) (lf 936825693877698572) (lf 1728707) (lf 1728707)) (node (lf 13724918087124272185396) (lf 134150351650836) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 10671546503) (lf 1008913531129298998) (lf 10671546503) (lf 10671546503)) (node (lf 1107989974220161190) (lf 98967321215016) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 680011) (lf 122608297689136) (lf 680011) (lf 680011)) (node (lf 8120967233) (lf 1044925280483147812) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 11074117765) (lf 3277117) (lf 114361155321906) (lf 11074117765)) (node (lf 125905692598437) (lf 837748699823554576) (lf 125905692598437) (lf 125905692598437)) (node (lf 55530505183301) (lf 113261912113206) (lf 55530505183301) (lf 55530505183301)) (node (lf 7852564517) (lf 7231970428395444469768) (lf 7852564517) (lf 7852564517))) (node (node (lf 7453250302387237781643) (lf 3342697) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538124898317) (lf 9371873814539030609944) (lf 33538124898317) (lf 33538124898317)) (node (lf 100344827939109294114947140) (lf 139651399532616) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 6936642382528994508814) (lf 1941613) (lf 1941613))) (node (node (lf 114909770817677) (lf 109964249595932) (lf 114909770817677) (lf 114909770817677)) (node (lf 102816485367955) (lf 9371702681051725103134) (lf 102816485367955) (lf 102816485367955)) (node (lf 729171) (lf 14966489108) (lf 729171) (lf 729171)) (node (lf 8523800679) (lf 846766900637040676) (lf 8523800679) (lf 8523800679))) (node (node (lf 119307817394313) (lf 927851487487967304) (lf 119307817394313) (lf 119307817394313)) (node (lf 103916399648939) (lf 1144006672785080360) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056403) (lf 14966882372) (lf 2056403) (lf 2056403)) (node (lf 3326221) (lf 9002866882067200196644) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208351879) (lf 3375433) (lf 129755123646526) (lf 11208351879)) (node (lf 12282306727) (lf 9664299024) (lf 12282306727) (lf 12282306727)) (node (lf 13893181639) (lf 109963645616186) (lf 13893181639) (lf 13893181639)) (node (lf 7449927719) (lf 10738565132) (lf 7449927719) (lf 7449927719))) (node (node (lf 79174300680324) (lf 3416479) (lf 79174300680324) (lf 79174300680324)) (node (lf 103915460059277) (lf 837761893560287260) (lf 103915460059277) (lf 103915460059277)) (node (lf 8781650092566125297862) (lf 9371954912317672259668) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911055) (lf 9002947934765865107470) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944596496403) (lf 107212987531294) (lf 15944596496403) (lf 15944596496403)) (node (lf 64324987412501) (lf 7822257243650597011486) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827015) (lf 116009482977316) (lf 1827015) (lf 1827015)) (node (lf 136905641238745) (lf 134151156957232) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12550627467) (lf 1144027568137027662) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504349) (lf 819749695282135084) (lf 33539064504349) (lf 33539064504349)) (node (lf 1040479) (lf 1062972120760156228) (lf 1040479) (lf 1040479)) (node (lf 3391773) (lf 7010609516003201613862) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 9002857878166480322602) (lf 1138821)) (node (lf 8191210140627843104910) (lf 17047249022) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823216705567) (lf 9371846808334429126708) (lf 69823216705567) (lf 69823216705567)) (node (lf 876647) (lf 846764700003172360) (lf 876647) (lf 876647))) (node (node (lf 92919001325703) (lf 3391829) (lf 9002947961154144174142) (lf 92919001325703)) (node (lf 128104447402149) (lf 92369177608216) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147913) (lf 1144024264971190336) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915977) (lf 9002776796880513089548) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10671480967) (lf 13087408144) (lf 10671480967) (lf 10671480967)) (node (lf 16040386703) (lf 1008908577555300380) (lf 16040386703) (lf 16040386703)) (node (lf 15101206735) (lf 122606285062156) (lf 15101206735) (lf 15101206735)) (node (lf 16577896691) (lf 9932505108) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 11544059948) (lf 1237015) (lf 1237015)) (node (lf 1098977826827436180) (lf 113260301500446) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564368537) (lf 1004407181917274154) (lf 14564368537) (lf 14564368537)) (node (lf 115457101795695841518534718) (lf 93469494558756) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483101701) (lf 3309875) (lf 1062952873400696880) (lf 2483101701)) (node (lf 1351843) (lf 9371657637358869921808) (lf 1351843) (lf 1351843)) (node (lf 4362592305) (lf 900819985864589366) (lf 4362592305) (lf 4362592305)) (node (lf 1990819) (lf 855758700152225800) (lf 1990819) (lf 1990819))) (node (node (lf 1006739467) (lf 3440993) (lf 1006739467) (lf 1006739467)) (node (lf 102815948431499) (lf 1116976278525181976) (lf 102815948431499) (lf 102815948431499)) (node (lf 99740291179273090748661770) (lf 1144037459110920256) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960491) (lf 7674692288364302270476) (lf 7449960491) (lf 7449960491))) (node (node (lf 10035389073414974177288) (lf 1008913529116033048) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11215908654132547092496) (lf 13825064988) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 64327135043605) (lf 1099000914021089292) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205973) (lf 8560136008302017871892) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1253401) (lf 1144021519950659638) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 9371765736944066543656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 614427) (lf 127558314950704) (lf 614427) (lf 614427)) (node (lf 3252619) (lf 97867541135396) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 8781496953679609561138) (lf 13221798021)) (node (lf 125906229502117) (lf 9371783738148436525072) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 9371954895824997842998) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 8781496930589865377800) (lf 15638241477) (lf 15638241477))) (node (node (lf 42332338626565) (lf 3342701) (lf 42332338626565) (lf 42332338626565)) (node (lf 26941055082509) (lf 136349643374616) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114897932) (lf 14227767372) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906676909) (lf 6936723447322287325198) (lf 15906676909) (lf 15906676909))) (node (node (lf 936836693155233932) (lf 116561319460892) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 133603213598867) (lf 9371756724247253647390) (lf 133603213598867) (lf 133603213598867)) (node (lf 680007) (lf 122606553661476) (lf 680007) (lf 680007)) (node (lf 16712130791) (lf 1071946882005975076) (lf 16712130791) (lf 16712130791))) (node (node (lf 972861642219094152) (lf 1144024269602144328) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 138001394393259) (lf 11274911784) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956932425629850) (lf 15973736558) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3408145) (lf 9002947946860493013028) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7305658333200028598407) (lf 3539273) (lf 7231979464182001549372) (lf 7305658333200028598407)) (node (lf 12282290311) (lf 116557896908816) (lf 12282290311) (lf 12282290311)) (node (lf 15503777927) (lf 1144016568389828666) (lf 15503777927) (lf 15503777927)) (node (lf 15638257863) (lf 6272631652368769122316) (lf 15638257863) (lf 15638257863))) (node (node (lf 94567664820356) (lf 3473791) (lf 94567664820356) (lf 94567664820356)) (node (lf 130304812884133) (lf 1008898681950502940) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092016033906830) (lf 136354475212896) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958095) (lf 801728704534691860) (lf 1958095) (lf 1958095))) (node (node (lf 46731190542357) (lf 1116979577059827742) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987297813) (lf 9371783745845017919518) (lf 64324987297813) (lf 64324987297813)) (node (lf 1630359) (lf 14966620196) (lf 1630359) (lf 1630359)) (node (lf 1121531563521933528) (lf 12751994942) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10478164980977407000588) (lf 14227767363) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35738221912093) (lf 11543248940) (lf 35738221912093) (lf 35738221912093)) (node (lf 2089183) (lf 1071979320820219984) (lf 2089183) (lf 2089183)) (node (lf 3522845) (lf 8707709970787567370278) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3260715) (lf 882803388063301680) (lf 1138823)) (node (lf 123705863954585) (lf 9371630615761105649680) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015911309471) (lf 116560312827956) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925349) (lf 6272631650169745866760) (lf 1925349) (lf 1925349))) (node (node (lf 110511187370117) (lf 3539285) (lf 110511187370117) (lf 110511187370117)) (node (lf 127554691580068) (lf 98966247473176) (lf 127554691580068) (lf 127554691580068)) (node (lf 128106595131529) (lf 622656) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241449) (lf 936825693676109836) (lf 15638241449) (lf 15638241449))) (node (node (lf 1187857) (lf 878288798956634136) (lf 1187857) (lf 1187857)) (node (lf 130853293572238) (lf 5100797980) (lf 130853293572238) (lf 130853293572238)) (node (lf 123709085524113) (lf 1004400582834143244) (lf 123709085524113) (lf 123709085524113)) (node (lf 16846315699) (lf 1062930883168043028) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691192343) (lf 13087703092) (lf 3691192343) (lf 3691192343)) (node (lf 11437512780695877238806) (lf 123155906297886) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711885001) (lf 1099000916034355242) (lf 16711885001) (lf 16711885001)) (node (lf 1148555360443678942) (lf 8560054952304818077732) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 1098982770468175920) (lf 2483200005)) (node (lf 1351717) (lf 92368640737296) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 1008906378532094006) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 1071931485487235080) (lf 7315726437) (lf 7315726437))) (node (node (lf 9597722763) (lf 3162467) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 8265042148516679974936) (lf 1417261) (lf 1417261)) (node (lf 1053955576127045770) (lf 1117002666804346952) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906726091) (lf 9002857861673805905932) (lf 15906726091) (lf 15906726091))) (node (node (lf 79724190736521) (lf 1144021517937393688) (lf 79724190736521) (lf 79724190736521)) (node (lf 92484965266054652776169490) (lf 1144030862041055260) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 121510330671253) (lf 14966439950) (lf 121510330671253) (lf 121510330671253)) (node (lf 1117027414004498644) (lf 8560172037099036901396) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1261056275853262868) (lf 1144021520219095098) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 34638576115755) (lf 9371783751342576058408) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810643) (lf 14161428530) (lf 1810643) (lf 1810643)) (node (lf 3350935) (lf 127554355527716) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 107764756545596) (lf 2617319431)) (node (lf 8412490009117514285188) (lf 1116971880478670864) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026937276696404162) (lf 927843783054721082) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906676901) (lf 720657313635139596) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143932933) (lf 3342703) (lf 42333143932933) (lf 42333143932933)) (node (lf 59926672416781) (lf 819741997224149020) (lf 59926672416781) (lf 59926672416781)) (node (lf 100948774286038799349235726) (lf 1144050653250650188) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438291535) (lf 6936777490517815869454) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3422724115) (lf 1597468) (lf 3422724115) (lf 3422724115)) (node (lf 8929061900174174208146) (lf 819741998700740638) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 103367511432038938879508502) (lf 1826976) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114783975) (lf 11409817642) (lf 17114783975) (lf 17114783975))) (node (node (lf 1946378259) (lf 123158389325900) (lf 1946378259) (lf 1946378259)) (node (lf 9224227824150620029082) (lf 113260972589096) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321693) (lf 1004417078730031164) (lf 6510321693) (lf 6510321693)) (node (lf 3522833) (lf 6936741474914936373286) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13745036271621) (lf 3440973) (lf 8560172059089269456956) (lf 13745036271621)) (node (lf 1384489) (lf 139647641436176) (lf 1384489) (lf 1384489)) (node (lf 57729796874309) (lf 9371873833230728282170) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 7674584201973245181964) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789811215) (lf 3277185) (lf 43432789811215) (lf 43432789811215)) (node (lf 1062952877763674276) (lf 900814488306286620) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535523155985) (lf 630578720192692232) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040960233) (lf 1071944682177413140) (lf 16040960233) (lf 16040960233))) (node (node (lf 99516071190675) (lf 13087522846) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996995733) (lf 954849988058808350) (lf 103915996995733) (lf 103915996995733)) (node (lf 5973385289) (lf 1004417077119418404) (lf 5973385289) (lf 5973385289)) (node (lf 8523833451) (lf 16375873652) (lf 8523833451) (lf 8523833451))) (node (node (lf 10478164998020038557708) (lf 15033720928) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12685099188) (lf 116559775957036) (lf 12685099188) (lf 12685099188)) (node (lf 12986944728738600517712) (lf 1099008066416705644) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473695) (lf 936842186350526506) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 103365502009386) (lf 90117)) (node (lf 10551960982613777367054) (lf 16644333688) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356244511) (lf 102266661453876) (lf 35738356244511) (lf 35738356244511)) (node (lf 8302034753247350751392) (lf 720654014831771656) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 79790579942186610048679940) (lf 3408207) (lf 8781587031169715273788) (lf 79790579942186610048679940)) (node (lf 57727649128487) (lf 10200776728) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485877828) (lf 139650460008506) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282196222757368004648) (lf 6936723446222775697420) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9731956871) (lf 756694357259911184) (lf 9731956871) (lf 9731956871)) (node (lf 11476983951) (lf 12080021532) (lf 11476983951) (lf 11476983951)) (node (lf 44535388905489) (lf 14966390792) (lf 44535388905489) (lf 44535388905489)) (node (lf 15973843176) (lf 7674584206371291693076) (lf 15973843176) (lf 15973843176))) (node (node (lf 117110136316053) (lf 1008898686447255592) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996881045) (lf 9150485867354883948574) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510288921) (lf 14966636582) (lf 6510288921) (lf 6510288921)) (node (lf 16846315707) (lf 1062952876890751036) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1335435) (lf 3244337) (lf 15570108464) (lf 1335435)) (node (lf 123156108132496) (lf 79169937702928) (lf 123156108132496) (lf 123156108132496)) (node (lf 12819292319) (lf 139650057355316) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 747672308155727880) (lf 1990887) (lf 1990887))) (node (node (lf 6198790635083801870468) (lf 3359067) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10994520700901422022666) (lf 8264979098121896673304) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7969930299079227113608) (lf 13825065024) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638012073) (lf 104463000387596) (lf 15638012073) (lf 15638012073))) (node (node (lf 44531361898505) (lf 107212584779800) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416605713) (lf 524316) (lf 35737416605713) (lf 35737416605713)) (node (lf 942163) (lf 1004407179904008204) (lf 942163) (lf 942163)) (node (lf 66528305913909) (lf 104463537258516) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282175639) (lf 107214598144054) (lf 12282175639) (lf 12282175639)) (node (lf 105015642742935) (lf 94569274638376) (lf 105015642742935) (lf 105015642742935)) (node (lf 1007709) (lf 116011093688368) (lf 1007709) (lf 1007709)) (node (lf 8523817057) (lf 846766893926055972) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 11074084997) (lf 3391803) (lf 1099008059235991600) (lf 11074084997)) (node (lf 88255274414894044026257412) (lf 7379517363785671557136) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 12214435894) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 114358336749576) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624270987) (lf 3211625) (lf 13624270987) (lf 13624270987)) (node (lf 33538124898341) (lf 10201169944) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132727140365) (lf 123158724870216) (lf 51132727140365) (lf 51132727140365)) (node (lf 16846250155) (lf 8560226075896518934540) (lf 16846250155) (lf 16846250155))) (node (node (lf 114909770817679) (lf 100066497314844) (lf 114909770817679) (lf 114909770817679)) (node (lf 102816619602099) (lf 6715371534432717832222) (lf 102816619602099) (lf 102816619602099)) (node (lf 9003002018649834406036) (lf 1004392886789505044) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 90170691289124) (lf 2023543) (lf 2023543))) (node (node (lf 88520954929289) (lf 1597504) (lf 88520954929289) (lf 88520954929289)) (node (lf 105016045559979) (lf 1008898681950699560) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056415) (lf 14161510460) (lf 2056415) (lf 2056415)) (node (lf 3195149) (lf 8707709969688055742500) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 134153036005436) (lf 11208302727)) (node (lf 10846928731713944436742) (lf 109960827043856) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1630279) (lf 1144016568389730362) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 8707529812508821061644) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743115) (lf 3449251) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915460059301) (lf 10603446300) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405666967695) (lf 9372062995410194464846) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943823) (lf 8560136005003482988558) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013707411) (lf 900809546275553310) (lf 12013707411) (lf 12013707411)) (node (lf 64325524299827) (lf 7379535385880762466334) (lf 64325524299827) (lf 64325524299827)) (node (lf 1777815) (lf 129757338665068) (lf 1777815) (lf 1777815)) (node (lf 8121131097) (lf 127554087092272) (lf 8121131097) (lf 8121131097))) (node (node (lf 10671579275) (lf 139646433067075) (lf 10671579275) (lf 10671579275)) (node (lf 35738222026805) (lf 9372062974519473537064) (lf 35738222026805) (lf 35738222026805)) (node (lf 15034196180) (lf 1062972120357503038) (lf 15034196180) (lf 15034196180)) (node (lf 3473689) (lf 104464745218086) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 8560136020396645777450) (lf 155659)) (node (lf 105014166282383) (lf 17046683683) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823350956063) (lf 1116991671687970868) (lf 69823350956063) (lf 69823350956063)) (node (lf 843877) (lf 738678308946083848) (lf 843877) (lf 843877))) (node (node (lf 79791760605869320014209028) (lf 3211601) (lf 9003074060844199149628) (lf 79791760605869320014209028)) (node (lf 57727112224777) (lf 711652308303462424) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614661) (lf 1008916274136809536) (lf 114912455614661) (lf 114912455614661)) (node (lf 16712016103) (lf 7231889365801174908940) (lf 16712016103) (lf 16712016103))) (node (node (lf 13892722831) (lf 1008913528579162128) (lf 13892722831) (lf 13892722831)) (node (lf 16040419471) (lf 12214255644) (lf 16040419471) (lf 16040419471)) (node (lf 123709085573321) (lf 1004380791624548364) (lf 123709085573321) (lf 123709085573321)) (node (lf 15839592656) (lf 6936741465019331723284) (lf 15839592656) (lf 15839592656))) (node (node (lf 954862087250813074) (lf 1144021519011135528) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 846776247694688404) (lf 10603823134) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15101272277) (lf 14161362986) (lf 15101272277) (lf 15101272277)) (node (lf 8523833455) (lf 91270471270436) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 7158066364012550996100) (lf 3195187) (lf 882808885621522480) (lf 7158066364012550996100)) (node (lf 319523) (lf 1143993478645252112) (lf 319523) (lf 319523)) (node (lf 1144019321196298398) (lf 9150422830154240180278) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1925315) (lf 6936741458422261956616) (lf 1925315) (lf 1925315))) (node (node (lf 7379454317793767399558) (lf 3318163) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12550774955) (lf 83567984508952) (lf 12550774955) (lf 12550774955)) (node (lf 8560262142083443753096) (lf 14227767360) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976939) (lf 130851279847436) (lf 7449976939) (lf 7449976939))) (node (node (lf 44533509398541) (lf 107212584878104) (lf 44533509398541) (lf 44533509398541)) (node (lf 1369121227708629008) (lf 123151745384476) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1990867) (lf 1044957718492545036) (lf 1990867) (lf 1990867)) (node (lf 136905641320661) (lf 7010609506107596963860) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282224791) (lf 12215148598) (lf 12282224791) (lf 12282224791)) (node (lf 1107989974220161174) (lf 9371756729744811786280) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1007699) (lf 116011630624816) (lf 1007699) (lf 1007699)) (node (lf 211114286383168) (lf 1062939679261065252) (lf 211114286383168) (lf 211114286383168)))) (node (node (node (lf 13221601413) (lf 3211583) (lf 134152364916786) (lf 13221601413)) (node (lf 99517145063557) (lf 8264979093723850162192) (lf 99517145063557) (lf 99517145063557)) (node (lf 42336097181701) (lf 116560447045686) (lf 42336097181701) (lf 42336097181701)) (node (lf 6778560549) (lf 7674692286165279014920) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 3178861) (lf 1155085) (lf 1155085)) (node (lf 59927477723179) (lf 116558433779736) (lf 59927477723179) (lf 59927477723179)) (node (lf 100344237589254090412032012) (lf 1117005965339246668) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1639370194860933164) (lf 87970460073998) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 114909770817673) (lf 13086851100) (lf 114909770817673) (lf 114909770817673)) (node (lf 133603213615283) (lf 94568603549726) (lf 133603213615283) (lf 133603213615283)) (node (lf 729159) (lf 1004410478975811604) (lf 729159) (lf 729159)) (node (lf 8523800631) (lf 882795697656070180) (lf 8523800631) (lf 8523800631))) (node (node (lf 720660063086346376) (lf 954873085252239432) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103916399648923) (lf 8265042157312772997160) (lf 103916399648923) (lf 103916399648923)) (node (lf 2056395) (lf 14966980688) (lf 2056395) (lf 2056395)) (node (lf 3162383) (lf 8707745998485074772004) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355835527) (lf 3408201) (lf 134153170223166) (lf 13355835527)) (node (lf 11342766215) (lf 1143993478645645328) (lf 11342766215) (lf 11342766215)) (node (lf 15503794375) (lf 9371846811632964010042) (lf 15503794375) (lf 15503794375)) (node (lf 6912794663) (lf 846764700271607820) (lf 6912794663) (lf 6912794663))) (node (node (lf 774698310208405636) (lf 3359103) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304812884139) (lf 92363272028188) (lf 130304812884139) (lf 130304812884139)) (node (lf 8191291231262545068174) (lf 136353669906516) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1958119) (lf 738678309751390228) (lf 1958119) (lf 1958119))) (node (node (lf 46730922074131) (lf 954852741804097566) (lf 46730922074131) (lf 46730922074131)) (node (lf 33538661720085) (lf 8264979101420431556638) (lf 33538661720085) (lf 33538661720085)) (node (lf 2023647) (lf 122606552743972) (lf 2023647) (lf 2023647)) (node (lf 1121531563521933528) (lf 11946688562) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 837756402512576650) (lf 1117009268907638868) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 33539064438813) (lf 100067101294636) (lf 33539064438813) (lf 33539064438813)) (node (lf 778271) (lf 1071979320014913604) (lf 778271) (lf 778271)) (node (lf 3440925) (lf 7231970444888118886438) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 7674728333653995716650) (lf 1204357)) (node (lf 8191210140627843072142) (lf 684626312492679184) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823216672799) (lf 12080218164) (lf 69823216672799) (lf 69823216672799)) (node (lf 942183) (lf 1044923083607834632) (lf 942183) (lf 942183))) (node (node (lf 84122371432581) (lf 3424597) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447402121) (lf 9371702677753190219800) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035269) (lf 113254932774976) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915945) (lf 9395634188) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13892706439) (lf 1144021517400522768) (lf 13892706439) (lf 13892706439)) (node (lf 16040583311) (lf 12482723868) (lf 16040583311) (lf 16040583311)) (node (lf 123709085573265) (lf 1004392886252634124) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846332147) (lf 846758097833033748) (lf 16846332147) (lf 16846332147))) (node (node (lf 1677910035) (lf 13087637548) (lf 1677910035) (lf 1677910035)) (node (lf 1098981675319459988) (lf 9371873817837565493278) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15101272265) (lf 1004410480452206634) (lf 15101272265) (lf 15101272265)) (node (lf 140204578889919) (lf 6936741473815424745508) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 4630585349) (lf 3424565) (lf 1071960072789655600) (lf 4630585349)) (node (lf 1368227) (lf 6715371526736136437776) (lf 1368227) (lf 1368227)) (node (lf 4362575921) (lf 100060658925622) (lf 4362575921) (lf 4362575921)) (node (lf 1597603) (lf 882780298319101960) (lf 1597603) (lf 1597603))) (node (node (lf 2885787659) (lf 3473761) (lf 2885787659) (lf 2885787659)) (node (lf 129205167038635) (lf 10201071640) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772278987) (lf 16643981376) (lf 15772278987) (lf 15772278987)) (node (lf 7181262891) (lf 8560136003903971360780) (lf 7181262891) (lf 7181262891))) (node (node (lf 10035389090457605750796) (lf 1116999920173121560) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1466419) (lf 1144027563506122780) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 122606285078542) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641205941) (lf 8707709960891962720276) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13745439023113) (lf 107214866579514) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 837761893963087912) (lf 1531963) (lf 1531963)) (node (lf 1007643) (lf 129757338239024) (lf 1007643) (lf 1007643)) (node (lf 3285391) (lf 103365099356196) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7231862348606289805445) (lf 3408193) (lf 8560172053591711318066) (lf 7231862348606289805445)) (node (lf 125906229436549) (lf 900799095143661584) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115943859833552900) (lf 136351656640566) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 7674728314962298044424) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957921293) (lf 3211631) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926672416805) (lf 9372062965723380514840) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695823) (lf 1144030862041055308) (lf 1695823) (lf 1695823)) (node (lf 130307833233580) (lf 6936741461720796839950) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 936836693155233928) (lf 286748) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 6863008549520194945170) (lf 6863008537417445982238) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 679959) (lf 122606687879206) (lf 679959) (lf 679959)) (node (lf 16712130743) (lf 11141382182) (lf 16712130743) (lf 16712130743))) (node (node (lf 972865490711134344) (lf 113262784528460) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015911276715) (lf 1144006672785178664) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810525) (lf 16376291444) (lf 1810525) (lf 1810525)) (node (lf 3440913) (lf 8707908128071660404772) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1122313) (lf 3342667) (lf 7674701321951836094524) (lf 1122313)) (node (lf 15503646887) (lf 123154966773776) (lf 15503646887) (lf 15503646887)) (node (lf 8486430125394151096454) (lf 7822347331036307374138) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 738667307924226060) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 130303739076749) (lf 11274616860) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 9372063005305799114848) (lf 1712209) (lf 1712209)) (node (lf 17114718443) (lf 10738630676) (lf 17114718443) (lf 17114718443))) (node (node (lf 46732801155093) (lf 1116979577060089886) (lf 46732801155093) (lf 46732801155093)) (node (lf 11363716799950764785684) (lf 900806791725056030) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 2023575) (lf 950362886474530852) (lf 2023575) (lf 2023575)) (node (lf 136905708339416) (lf 13154648132) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10478164998020038606868) (lf 14228676692) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 33538661785629) (lf 109962706092076) (lf 33538661785629) (lf 33538661785629)) (node (lf 1826975) (lf 1099000918584492112) (lf 1826975) (lf 1826975)) (node (lf 3359007) (lf 11408900138) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3309867) (lf 1044932977064558640) (lf 1204359)) (node (lf 123705863954577) (lf 756683904920027152) (lf 123705863954577) (lf 123705863954577)) (node (lf 140200551866551) (lf 123157382692916) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990885) (lf 738665108900970504) (lf 1990885) (lf 1990885))) (node (node (lf 92919001391241) (lf 3359063) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044928033423917192) (lf 9371756720948718764056) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107668971721) (lf 139646433067072) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835899593) (lf 1044912086343614476) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9346855575561) (lf 819744752580083736) (lf 9346855575561) (lf 9346855575561)) (node (lf 130854635782286) (lf 113254932676636) (lf 130854635782286) (lf 130854635782286)) (node (lf 14027399313) (lf 9395920908) (lf 14027399313) (lf 14027399313)) (node (lf 9224480056519836713138) (lf 1098959680723877908) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691241495) (lf 1144021519816441908) (lf 3691241495) (lf 3691241495)) (node (lf 11437512784544503480342) (lf 9371954882630858309662) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564270233) (lf 122607492284464) (lf 14564270233) (lf 14564270233)) (node (lf 1148555360443547838) (lf 8707628904894762926116) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 936856480001851440) (lf 4630683653)) (node (lf 29140078370853) (lf 6715389541134645952528) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 12214337590) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 6936777487219280986120) (lf 7852597349) (lf 7852597349))) (node (node (lf 10403029131) (lf 3260771) (lf 10403029131) (lf 10403029131)) (node (lf 26941055131685) (lf 9150485864056349065240) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 13422395464) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726059) (lf 7674701295563557027852) (lf 15906726059) (lf 15906726059))) (node (node (lf 88520417992845) (lf 107212987154460) (lf 88520417992845) (lf 88520417992845)) (node (lf 92487031319406406334308386) (lf 15033171996) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 134705007206549) (lf 1004417075643023374) (lf 134705007206549) (lf 134705007206549)) (node (lf 1117027414004498612) (lf 8781532965983954173972) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1261056275853262856) (lf 13086851136) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 94905178124558541550665754) (lf 900812289283194920) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810635) (lf 14966734898) (lf 1810635) (lf 1810635)) (node (lf 3547567) (lf 134151425392676) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 3522881) (lf 114361826410556) (lf 2617368583)) (node (lf 8412526037914533249156) (lf 9664200720) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 954873085387358340) (lf 954865381221597242) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443547845) (lf 6272559594774731063308) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217805837) (lf 3482023) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538124849165) (lf 86865713807388) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644900102929465358) (lf 17046683724) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1648386740300103782) (lf 103363622961166) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 3422740499) (lf 756694358199435294) (lf 3422740499) (lf 3422740499)) (node (lf 8929061901273685835922) (lf 9150404802561591132190) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777875) (lf 103364831109180) (lf 1777875) (lf 1777875)) (node (lf 17114783927) (lf 846770199171924010) (lf 17114783927) (lf 17114783927))) (node (node (lf 1946378251) (lf 136352529055820) (lf 1946378251) (lf 1946378251)) (node (lf 9224227824150619963546) (lf 8265096200508301541416) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241820749) (lf 1044951124644003900) (lf 6241820749) (lf 6241820749)) (node (lf 3178773) (lf 11140464678) (lf 3178773) (lf 3178773)))) (node (node (node (lf 22541666230281) (lf 3457357) (lf 8707746011679214305340) (lf 22541666230281)) (node (lf 26940786663461) (lf 756688302966538264) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120437257) (lf 116560715481146) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 8560027917512914272268) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961376916589078724614) (lf 136352529055779) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1062944631225090188) (lf 94563100622876) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412361) (lf 1004379691844468744) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040960209) (lf 738671705970737172) (lf 16040960209) (lf 16040960209))) (node (node (lf 117108257235091) (lf 1144003926154002462) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702859460787) (lf 1008893184392560670) (lf 134702859460787) (lf 134702859460787)) (node (lf 8120901717) (lf 1062972118612672548) (lf 8120901717) (lf 8120901717)) (node (lf 8523833403) (lf 855787294031331388) (lf 8523833403) (lf 8523833403))) (node (node (lf 1302559) (lf 15033172035) (lf 1302559) (lf 1302559)) (node (lf 12685099180) (lf 123156845821996) (lf 12685099180) (lf 12685099180)) (node (lf 123709890961569) (lf 720652915320127496) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490079) (lf 1044928579018031146) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 114360618450986) (lf 155653)) (node (lf 86441664369572064459407374) (lf 16643981379) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823350956091) (lf 9371783757939645825076) (lf 69823350956091) (lf 69823350956091)) (node (lf 1013431976714764448) (lf 6936615357632695353352) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 79791760533807327459983364) (lf 3440975) (lf 9002947960054632546364) (lf 79791760533807327459983364)) (node (lf 57727112241161) (lf 1143997876691763224) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135164195684672269221896) (lf 109956263641152) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282128667113555558440) (lf 765688905688498188) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 113809185431687) (lf 878301992559493136) (lf 113809185431687) (lf 113809185431687)) (node (lf 16040419495) (lf 1144013269854748700) (lf 16040419495) (lf 16040419495)) (node (lf 53331750395921) (lf 855758701561626632) (lf 53331750395921) (lf 53331750395921)) (node (lf 130857723298000) (lf 8560027921910960783380) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 117110136283269) (lf 1008913530189774888) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702859460773) (lf 109961766567966) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120901705) (lf 1004410480183771174) (lf 8120901705) (lf 8120901705)) (node (lf 16846250171) (lf 1098981673909780540) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597579) (lf 3260721) (lf 15838576688) (lf 1597579)) (node (lf 1008894837821472912) (lf 1008885487810871312) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 17114325175) (lf 837769590544482358) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 91268592222216) (lf 1892547) (lf 1892547))) (node (node (lf 7379382255801213173892) (lf 3391835) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736881380184383522) (lf 102264782405656) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8560226109437932765320) (lf 1144027563506122816) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835670185) (lf 107761535320076) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 44533509398543) (lf 900809545872900120) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416572945) (lf 139646432968732) (lf 35737416572945) (lf 35737416572945)) (node (lf 679955) (lf 882782498349154316) (lf 679955) (lf 679955)) (node (lf 64328208916533) (lf 107762072190996) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 10671546515) (lf 954870335600754742) (lf 10671546515) (lf 10671546515)) (node (lf 135802505322663) (lf 6862999535715749363752) (lf 135802505322663) (lf 135802505322663)) (node (lf 761883) (lf 122608163455024) (lf 761883) (lf 761883)) (node (lf 8523817025) (lf 882795691481890852) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 13221568645) (lf 3440955) (lf 103366038880306) (lf 13221568645)) (node (lf 99517413531813) (lf 100065222246416) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 1144014369366573110) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 127552476479496) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476885643) (lf 3228009) (lf 11476885643) (lf 11476885643)) (node (lf 24741897609229) (lf 1143997876692156440) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162573) (lf 136352864600136) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 8707800028486463782924) (lf 15772246187) (lf 15772246187))) (node (node (lf 88520417976457) (lf 107214597963804) (lf 88520417976457) (lf 88520417976457)) (node (lf 100617462112403) (lf 756691603112132638) (lf 100617462112403) (lf 100617462112403)) (node (lf 9002984002601856041108) (lf 1004396185324437524) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523817079) (lf 801730904363253796) (lf 8523817079) (lf 8523817079))) (node (node (lf 88520954912905) (lf 139651063988288) (lf 88520954912905) (lf 88520954912905)) (node (lf 105016045559963) (lf 1116985074618204200) (lf 105016045559963) (lf 105016045559963)) (node (lf 1826971) (lf 14966816828) (lf 1826971) (lf 1826971)) (node (lf 3244301) (lf 8781496945983028166692) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 107764890763326) (lf 13355786375)) (node (lf 10847144912192706764834) (lf 9371846788543219826704) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 5302198343) (lf 7822320309438543102010) (lf 5302198343) (lf 5302198343)) (node (lf 7047274535) (lf 738678309214519308) (lf 7047274535) (lf 7047274535))) (node (node (lf 95117487743109) (lf 3187075) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119232770189) (lf 1144001175226662940) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532717199) (lf 139651802185806) (lf 131405532717199) (lf 131405532717199)) (node (lf 1958123) (lf 8707709957593427836942) (lf 1958123) (lf 1958123))) (node (node (lf 7748434236364146507923) (lf 900827138461597726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 837756397210255390) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728711) (lf 130856850292846) (lf 1728711) (lf 1728711)) (node (lf 13872496543863466164312) (lf 129753110380592) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12550660251) (lf 139651063988300) (lf 12550660251) (lf 12550660251)) (node (lf 35738222026797) (lf 139649252048936) (lf 35738222026797) (lf 35738222026797)) (node (lf 794719) (lf 1004417079266902084) (lf 794719) (lf 794719)) (node (lf 3522841) (lf 114360350015526) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 8707709972986590625834) (lf 77978150488493595035746308)) (node (lf 8191075032088930599054) (lf 17046986878) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 34638576148511) (lf 12080119860) (lf 34638576148511) (lf 34638576148511)) (node (lf 876645) (lf 87970057420808) (lf 876645) (lf 876645))) (node (node (lf 84122371432583) (lf 3293521) (lf 7674728344649111994430) (lf 84122371432583)) (node (lf 57727649128457) (lf 86871619387416) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035271) (lf 1117002666804314176) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 8560054939110678544396) (lf 15638257865) (lf 15638257865))) (node (node (lf 10671480971) (lf 1116999919636250640) (lf 10671480971) (lf 10671480971)) (node (lf 12819161231) (lf 1144014369366392860) (lf 12819161231) (lf 12819161231)) (node (lf 14027448521) (lf 1004384090159480844) (lf 14027448521) (lf 14027448521)) (node (lf 1990771) (lf 7231889370199221420052) (lf 1990771) (lf 1990771))) (node (node (lf 954862087049461892) (lf 954857689941966892) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098981675319574692) (lf 1144001175227039774) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14564368585) (lf 14966669354) (lf 14564368585) (lf 14564368585)) (node (lf 8523800639) (lf 6936723459416915230756) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 1089541) (lf 3227955) (lf 936852081955274800) (lf 1089541)) (node (lf 352291) (lf 9150296708473952649232) (lf 352291) (lf 352291)) (node (lf 35738356260913) (lf 102266795671606) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925283) (lf 9127198728) (lf 1925283) (lf 1925283))) (node (node (lf 7379454317793767399556) (lf 3375457) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11611234443) (lf 927825091357048856) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 1144030862041055296) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 7010609501709550452748) (lf 7315742763) (lf 7315742763))) (node (node (lf 44533509398537) (lf 927831143637172248) (lf 44533509398537) (lf 44533509398537)) (node (lf 1369129474381414416) (lf 622620) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1728659) (lf 1062926485121818636) (lf 1728659) (lf 1728659)) (node (lf 136905641320629) (lf 7231970434992514236436) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12282159239) (lf 13087719478) (lf 12282159239) (lf 12282159239)) (node (lf 1107986125593821334) (lf 7379517376979811090472) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 679963) (lf 122608700391472) (lf 679963) (lf 679963)) (node (lf 3162371) (lf 1071946878650023972) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3277119) (lf 7010609522600271380530) (lf 11074183301)) (node (lf 125906229469349) (lf 9150422809263519252496) (lf 125906229469349) (lf 125906229469349)) (node (lf 46734412128261) (lf 9371900852629469298742) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906709733) (lf 8560136001704948105224) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143932939) (lf 3195245) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926403964941) (lf 9371900836136794882072) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827885064449117683724) (lf 13825065036) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13429720636300764741676) (lf 846764700405825550) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 720655664502898824) (lf 113260637044764) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 102816619585683) (lf 6862999530218191224862) (lf 102816619585683) (lf 102816619585683)) (node (lf 974937) (lf 1004417076045676564) (lf 974937) (lf 974937)) (node (lf 16712130803) (lf 1044925284241702948) (lf 16712130803) (lf 16712130803))) (node (node (lf 7969714099905612644488) (lf 13423108168) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 138001394393267) (lf 109962437656616) (lf 138001394393267) (lf 138001394393267)) (node (lf 1663131) (lf 15571083368) (lf 1663131) (lf 1663131)) (node (lf 3293455) (lf 8781532974780047196196) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208417415) (lf 3424585) (lf 114362363281476) (lf 11208417415)) (node (lf 15503532199) (lf 9150512881256066826256) (lf 15503532199) (lf 15503532199)) (node (lf 15503843527) (lf 1116994970222952506) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 882793497290637324) (lf 16040927463) (lf 16040927463))) (node (node (lf 94567664820362) (lf 3383707) (lf 94567664820362) (lf 94567664820362)) (node (lf 130303739125901) (lf 900812289282998300) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125297806) (lf 9372062998708729348180) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718415) (lf 765699907515662356) (lf 17114718415) (lf 17114718415))) (node (node (lf 15944596496389) (lf 954870333990141982) (lf 15944596496389) (lf 15944596496389)) (node (lf 64325524299813) (lf 9150422816960100646942) (lf 64325524299813) (lf 64325524299813)) (node (lf 1826967) (lf 1004400584444756004) (lf 1826967) (lf 1826967)) (node (lf 136905708437736) (lf 846774597218435122) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 33537050976269) (lf 14227767331) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221977645) (lf 9371765739143089799212) (lf 35738221977645) (lf 35738221977645)) (node (lf 1843423) (lf 1099000917779185732) (lf 1843423) (lf 1843423)) (node (lf 3473693) (lf 7674692302657953431590) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 11945787440) (lf 1335429)) (node (lf 8191210140077751713934) (lf 9150269686876188377104) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11732696719070832541726) (lf 1144013269854945332) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 106994141370981130044981282) (lf 1098966279136378888) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92918464454789) (lf 3473749) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447385737) (lf 94568200896536) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455598217) (lf 123151745384512) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712016101) (lf 846753699786522636) (lf 16712016101) (lf 16712016101))) (node (node (lf 13892837519) (lf 89620398440472) (lf 13892837519) (lf 13892837519)) (node (lf 104465014505614) (lf 1144016568389681180) (lf 104465014505614) (lf 104465014505614)) (node (lf 14027448465) (lf 1004396184787566604) (lf 14027448465) (lf 14027448465)) (node (lf 16443662515) (lf 882786895388868628) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080579607) (lf 1116999922052169780) (lf 2080579607) (lf 2080579607)) (node (lf 1499191) (lf 116558836432926) (lf 1499191) (lf 1499191)) (node (lf 16711950553) (lf 1044957720505810986) (lf 16711950553) (lf 16711950553)) (node (lf 140204578824383) (lf 7231889378995314442276) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2483134469) (lf 3506485) (lf 1098981670956531760) (lf 2483134469)) (node (lf 1400995) (lf 756683906530738192) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702576) (lf 927841584031465526) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8929278100447367282850) (lf 936823494652854280) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885804043) (lf 3514795) (lf 2885804043) (lf 2885804043)) (node (lf 15772115115) (lf 1143997876692058136) (lf 15772115115) (lf 15772115115)) (node (lf 13893197963) (lf 1144050653250650176) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 8707709956493916209164) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389090457605750792) (lf 10939990040) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 32439284441139) (lf 1117009263874179100) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762089264516544363790356) (lf 1004392886386851854) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641074869) (lf 8781496937186935144468) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1261021641035644936) (lf 12483584058) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 34638710399019) (lf 8264979106917989695528) (lf 34638710399019) (lf 34638710399019)) (node (lf 104576584825608356753915930) (lf 130856849883184) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3293443) (lf 104464611000356) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3440961) (lf 8781532982476628590642) (lf 1105927)) (node (lf 6641602578041397330052) (lf 79169937997840) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377215173) (lf 139650191573046) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 720654015100207116) (lf 16443613413) (lf 16443613413))) (node (node (lf 42333143965709) (lf 3244399) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538393350157) (lf 139648178307096) (lf 33538393350157) (lf 33538393350157)) (node (lf 61028331806735) (lf 15033172044) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 9529851918) (lf 1957999) (lf 1957999))) (node (node (lf 936836693155217544) (lf 1335324) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 8929061901273753084066) (lf 819741997895434270) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 581655) (lf 122606956314666) (lf 581655) (lf 581655)) (node (lf 17114783987) (lf 846768000148668454) (lf 17114783987) (lf 17114783987))) (node (node (lf 972865490711117960) (lf 116559171977292) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 7010609527555859234970) (lf 8265069178910537269288) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510321749) (lf 16376389748) (lf 6510321749) (lf 6510321749)) (node (lf 3457297) (lf 8781695104366632828964) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13745036271623) (lf 3375437) (lf 8781505966376422457404) (lf 13745036271623)) (node (lf 15503515783) (lf 136349106503696) (lf 15503515783) (lf 15503515783)) (node (lf 1646665) (lf 9150512904345811009594) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 90169349013516) (lf 16040911047) (lf 16040911047))) (node (node (lf 43431850270731) (lf 3539327) (lf 43431850270731) (lf 43431850270731)) (node (lf 130304812884109) (lf 1144006672784883740) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523156041) (lf 139653010145376) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911055) (lf 846764700808478740) (lf 16040911055) (lf 16040911055))) (node (node (lf 46732801187861) (lf 1116999920575774750) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363716799950764670996) (lf 86866519392286) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 9076798002143725928598) (lf 1004406082002976804) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905574121688) (lf 13959954512) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10478164998020038606860) (lf 1144030866671910996) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11658630518499585720364) (lf 11543347244) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1843297) (lf 1062977070374420584) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 846770192460939306) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335431) (lf 3326251) (lf 12616958000) (lf 1335431)) (node (lf 123705863905425) (lf 837748699420655632) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819325087) (lf 9371954894725486215220) (lf 12819325087) (lf 12819325087)) (node (lf 1876163) (lf 90169080578056) (lf 1876163) (lf 1876163))) (node (node (lf 110511187435657) (lf 3424599) (lf 110511187435657) (lf 110511187435657)) (node (lf 127554691580040) (lf 819738699360550936) (lf 127554691580040) (lf 127554691580040)) (node (lf 128107132035209) (lf 954876376337989696) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899561) (lf 1062926485121531916) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 26939175854093) (lf 878301993096364056) (lf 26939175854093) (lf 26939175854093)) (node (lf 130854635749518) (lf 116553870213148) (lf 130854635749518) (lf 130854635749518)) (node (lf 15101206673) (lf 14966423564) (lf 15101206673) (lf 15101206673)) (node (lf 2007157) (lf 97866467393556) (lf 2007157) (lf 2007157))) (node (node (lf 10268893331) (lf 878304194132918326) (lf 10268893331) (lf 10268893331)) (node (lf 93696104730988573316399126) (lf 136350046027806) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711884953) (lf 679984) (lf 16711884953) (lf 16711884953)) (node (lf 1148555359906676926) (lf 8781415881189735350308) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 1062957271447273520) (lf 4630814725)) (node (lf 88253503491431971867082756) (lf 94567664025616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 614467) (lf 1144014369366474806) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 103363220307976) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476770955) (lf 3309923) (lf 11476770955) (lf 11476770955)) (node (lf 33538393350187) (lf 109961363914776) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535388921869) (lf 9150512912042392404040) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846282987) (lf 9002866868873060663308) (lf 16846282987) (lf 16846282987))) (node (node (lf 114908697059469) (lf 92369915805724) (lf 114908697059469) (lf 114908697059469)) (node (lf 92487031301390908245950482) (lf 16643981340) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470204565) (lf 1044957718626762766) (lf 134704470204565) (lf 134704470204565)) (node (lf 1117027414004367540) (lf 9002893894868871446548) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1261056275853246472) (lf 116559171977280) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 94905178124558541550600218) (lf 92364077531176) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056413) (lf 1004410480989077554) (lf 2056413) (lf 2056413)) (node (lf 3227913) (lf 7231970443788607258660) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 127555966140476) (lf 4765048839)) (node (lf 8412526040113556504708) (lf 1143993478645547024) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026930679425286276) (lf 1008908577555349562) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547813) (lf 666609713886167052) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000834017446539126980612) (lf 3178869) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59927477723173) (lf 900806791724777500) (lf 59927477723173) (lf 59927477723173)) (node (lf 100949364644900102929432590) (lf 116562057658446) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1648378493627318350) (lf 7010609502809062080526) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 3422773267) (lf 819744752982736926) (lf 3422773267) (lf 3422773267)) (node (lf 1482805) (lf 100066161770526) (lf 1482805) (lf 1482805)) (node (lf 1827033) (lf 116011094507580) (lf 1827033) (lf 1827033)) (node (lf 16577781943) (lf 882798996190953514) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959660571) (lf 1335372) (lf 3959660571) (lf 3959660571)) (node (lf 9224218816401005428890) (lf 116559507521576) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241820701) (lf 1044957721713770556) (lf 6241820701) (lf 6241820701)) (node (lf 3375385) (lf 846767993437683750) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40133852274697) (lf 3490125) (lf 8781532987974186729532) (lf 40133852274697)) (node (lf 22542605918217) (lf 83567178907672) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 123157785346106) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 8707601870102859120652) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961593089371192508422) (lf 878285499884830736) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1062952877763674252) (lf 927836086473162780) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535523123217) (lf 122606285029384) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040927441) (lf 90169885884436) (lf 16040927441) (lf 16040927441))) (node (node (lf 117110136283283) (lf 1144021518340046878) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 1116979577060065310) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385241) (lf 1071979317867429924) (lf 5973385241) (lf 5973385241)) (node (lf 17114816755) (lf 882808891795603516) (lf 17114816755) (lf 17114816755))) (node (node (lf 10551960965571011592206) (lf 15033983072) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685050028) (lf 136350985551916) (lf 12685050028) (lf 12685050028)) (node (lf 123709890896033) (lf 6936606350433440595976) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522847) (lf 1062942977795948586) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 7231970447087142141994) (lf 90119)) (node (lf 88521357615247) (lf 16644595832) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738356211743) (lf 900818886352961588) (lf 35738356211743) (lf 35738356211743)) (node (lf 1013431976714698912) (lf 6936642379230459625480) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 79791760605864921497911300) (lf 3457359) (lf 8707908141265799938108) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 6641539518842936737816) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485877768) (lf 927851479636181056) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282196222757367775272) (lf 93467883945996) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10671497359) (lf 900827137522073616) (lf 10671497359) (lf 10671497359)) (node (lf 12819193999) (lf 837769590141796380) (lf 12819193999) (lf 12819193999)) (node (lf 53331750363153) (lf 1044957718224109576) (lf 53331750363153) (lf 53331750363153)) (node (lf 15973843152) (lf 7231871355800711905300) (lf 15973843152) (lf 15973843152))) (node (node (lf 810731505810817156) (lf 11275624488) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702859460757) (lf 9371846796239801221150) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973286937) (lf 1004417077253636134) (lf 5973286937) (lf 5973286937)) (node (lf 1144052310303654074) (lf 936856485370658884) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 1335443) (lf 3309873) (lf 15972810800) (lf 1335443)) (node (lf 123156108083344) (lf 1116971880478375952) (lf 123156108083344) (lf 123156108083344)) (node (lf 140200551833759) (lf 7822257256844736544822) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892515) (lf 6936723444023752441864) (lf 1892515) (lf 1892515))) (node (node (lf 7379454313395251101828) (lf 3440987) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10994736873683535806474) (lf 9371783742546483036184) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560262138234951729288) (lf 1008922871206674496) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150634525732254580904) (lf 114358605185036) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 26939175837705) (lf 900827138058944536) (lf 26939175837705) (lf 26939175837705)) (node (lf 11215908654132547092496) (lf 13422362652) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1745107) (lf 1004410478438940684) (lf 1745107) (lf 1745107)) (node (lf 13724918087124272316468) (lf 114359142055956) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12282159251) (lf 1008906383028650038) (lf 12282159251) (lf 12282159251)) (node (lf 855784546461073558) (lf 810740296198815784) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778267) (lf 116011227922480) (lf 778267) (lf 778267)) (node (lf 8523620417) (lf 936838887815643172) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 10000375941) (lf 3506491) (lf 104465550524466) (lf 10000375941)) (node (lf 95119098552453) (lf 9371765723749927010320) (lf 95119098552453) (lf 95119098552453)) (node (lf 46734412161093) (lf 7822347328837284118582) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 7010609499510527197192) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624500363) (lf 3309929) (lf 13624500363) (lf 13624500363)) (node (lf 59926403964965) (lf 113259898847256) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551661581) (lf 9372062992111659581512) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 9003074034455920082956) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114908697043081) (lf 109962102112284) (lf 114908697043081) (lf 114908697043081)) (node (lf 133602945179827) (lf 92369580261406) (lf 133602945179827) (lf 133602945179827)) (node (lf 9003002017000365523092) (lf 122605479002132) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147447) (lf 11007164452) (lf 8121147447) (lf 8121147447))) (node (node (lf 119307817394325) (lf 109964249628744) (lf 119307817394325) (lf 119307817394325)) (node (lf 138001528627387) (lf 11274813480) (lf 138001528627387) (lf 138001528627387)) (node (lf 1728715) (lf 14966833214) (lf 1728715) (lf 1728715)) (node (lf 3293453) (lf 9002857874867945439268) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10134610055) (lf 3342663) (lf 114361960628286) (lf 10134610055)) (node (lf 10847144904496058220550) (lf 1116971880478769168) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98531217785703672605851654) (lf 9150485882748046737466) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927751) (lf 87970325856268) (lf 7449927751) (lf 7449927751))) (node (node (lf 774698310208405636) (lf 3219847) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739125925) (lf 810740295393411100) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405532684431) (lf 123159530176596) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718439) (lf 8781496933888400261134) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220629) (lf 89620801486878) (lf 1220629) (lf 1220629)) (node (lf 64324987412517) (lf 7600896314765679738910) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023635) (lf 1004396186398179364) (lf 2023635) (lf 2023635)) (node (lf 136905775554793) (lf 130852622024752) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12550627475) (lf 13826023502) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026781) (lf 98967589650476) (lf 35738222026781) (lf 35738222026781)) (node (lf 778319) (lf 1044957722250641476) (lf 778319) (lf 778319)) (node (lf 3375389) (lf 127554489745446) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 8781496949281563050026) (lf 1106053)) (node (lf 8191210140627843104918) (lf 17046683715) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216705591) (lf 109963242962996) (lf 69823216705591) (lf 69823216705591)) (node (lf 942181) (lf 10738532360) (lf 942181) (lf 942181))) (node (node (lf 92918464454791) (lf 3375445) (lf 9002893917958615629886) (lf 92918464454791)) (node (lf 92919941079177) (lf 756688304577249304) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614601) (lf 13422362688) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257833) (lf 8707628891700623392780) (lf 15638257833) (lf 15638257833))) (node (node (lf 13892706443) (lf 10939924496) (lf 13892706443) (lf 13892706443)) (node (lf 16040583335) (lf 102258876825628) (lf 16040583335) (lf 16040583335)) (node (lf 114912858284177) (lf 87970326142988) (lf 114912858284177) (lf 114912858284177)) (node (lf 7852679219) (lf 801722100888240148) (lf 7852679219) (lf 7852679219))) (node (node (lf 954862087250813060) (lf 954870334929666092) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1098981675319574676) (lf 9150512888952648220702) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16711885013) (lf 1004406082405629994) (lf 16711885013) (lf 16711885013)) (node (lf 8523735103) (lf 765702099828031524) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 872488965) (lf 3277107) (lf 1044938474622779440) (lf 872488965)) (node (lf 417827) (lf 86871082516496) (lf 417827) (lf 417827)) (node (lf 4362592317) (lf 9371783759039157452854) (lf 4362592317) (lf 4362592317)) (node (lf 1990851) (lf 846751500763267080) (lf 1990851) (lf 1990851))) (node (node (lf 1138699) (lf 3408225) (lf 1138699) (lf 1138699)) (node (lf 15772000427) (lf 954846689523925016) (lf 15772000427) (lf 15772000427)) (node (lf 5302231115) (lf 15033172032) (lf 5302231115) (lf 5302231115)) (node (lf 7449960523) (lf 7231970430594467725324) (lf 7449960523) (lf 7449960523))) (node (node (lf 10035244958226898321416) (lf 954870333587488792) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1369129474381381648) (lf 139646433067036) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1744981) (lf 1071979316256817164) (lf 1744981) (lf 1744981)) (node (lf 134706483601589) (lf 7674692292762348781588) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 6715326495144419672198) (lf 1144014371850010678) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1107989974220062870) (lf 100066832859176) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1007691) (lf 122609505796144) (lf 1007691) (lf 1007691)) (node (lf 3187075) (lf 1098968476816900132) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 8560136024794692288562) (lf 13221666949)) (node (lf 99517413499013) (lf 102264245534736) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 123157516910646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 8707709954294892953608) (lf 16443580645) (lf 16443580645))) (node (node (lf 15944059559941) (lf 3244397) (lf 15944059559941) (lf 15944059559941)) (node (lf 33538393350181) (lf 123155503644696) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114947084) (lf 1144027563506122828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726061) (lf 6936714440123032567822) (lf 15906726061) (lf 15906726061))) (node (node (lf 936828446616682632) (lf 116559171977244) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 133603213631667) (lf 98966650126366) (lf 133603213631667) (lf 133603213631667)) (node (lf 729111) (lf 1062972117538930708) (lf 729111) (lf 729111)) (node (lf 17114800375) (lf 1062939682751217700) (lf 17114800375) (lf 17114800375))) (node (node (lf 972865490711134356) (lf 13423370312) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 103916399583387) (lf 1008898681950797864) (lf 103916399583387) (lf 103916399583387)) (node (lf 2056347) (lf 15839518828) (lf 2056347) (lf 2056347)) (node (lf 3375377) (lf 8707800041680603316260) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13356032135) (lf 3457353) (lf 129756331606096) (lf 13356032135)) (node (lf 127005875314855) (lf 113259361976336) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893165191) (lf 12482871354) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 1098966279404814348) (lf 16577798375) (lf 16577798375))) (node (node (lf 94567463469188) (lf 3441023) (lf 94567463469188) (lf 94567463469188)) (node (lf 103915460010125) (lf 92364077334556) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125265038) (lf 139652204838996) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2089199) (lf 87970862727188) (lf 2089199) (lf 2089199))) (node (node (lf 29139004497941) (lf 1008913529518686238) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325524299797) (lf 102265185058846) (lf 64325524299797) (lf 64325524299797)) (node (lf 2023623) (lf 14161313828) (lf 2023623) (lf 2023623)) (node (lf 136905708437720) (lf 12617777212) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10478020865789331144716) (lf 14228414548) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35738221977629) (lf 102266124582956) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827023) (lf 1044957723055947856) (lf 1827023) (lf 1827023)) (node (lf 3490077) (lf 8560136018197622521894) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 846774590507466800) (lf 1597573)) (node (lf 88521357598865) (lf 83572547584016) (lf 88521357598865) (lf 88521357598865)) (node (lf 12819325111) (lf 113261777895476) (lf 12819325111) (lf 12819325111)) (node (lf 1892581) (lf 6125057697579801018376) (lf 1892581) (lf 1892581))) (node (node (lf 92919001325701) (lf 3490133) (lf 92919001325701) (lf 92919001325701)) (node (lf 92919873962120) (lf 810731500105793560) (lf 92919873962120) (lf 92919873962120)) (node (lf 119310502109321) (lf 136347495530560) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241481) (lf 882782497342357516) (lf 15638241481) (lf 15638241481))) (node (node (lf 7600770206283894702214) (lf 107212584484888) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 130854635782310) (lf 109955995140124) (lf 130854635782310) (lf 130854635782310)) (node (lf 15101206729) (lf 122604942131212) (lf 15101206729) (lf 15101206729)) (node (lf 16577880243) (lf 1044916484390125588) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910023) (lf 12080930868) (lf 1677910023) (lf 1677910023)) (node (lf 11437512784544503578646) (lf 9371900839435329765406) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101272217) (lf 1062972119015325738) (lf 15101272217) (lf 15101272217)) (node (lf 140204310388927) (lf 7674611236765148987428) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4630618117) (lf 3522869) (lf 882809985133166640) (lf 4630618117)) (node (lf 1466531) (lf 756683907336044560) (lf 1466531) (lf 1466531)) (node (lf 1597507) (lf 954863182198341686) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1062924286098276360) (lf 1876069) (lf 1876069))) (node (node (lf 5033517067) (lf 3539297) (lf 5033517067) (lf 5033517067)) (node (lf 8633913990596238000266) (lf 7822320290746845429784) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15772246155) (lf 17046683712) (lf 15772246155) (lf 15772246155)) (node (lf 16846266603) (lf 8781496932788888633356) (lf 16846266603) (lf 16846266603))) (node (node (lf 10035389090457605734408) (lf 13087473688) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 32439284424723) (lf 14227767324) (lf 32439284424723) (lf 32439284424723)) (node (lf 102762974726248130400632852) (lf 122605076348942) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134705544077493) (lf 9002857866071852417044) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10330573011789929414664) (lf 13087752250) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 33539064487979) (lf 102265856147496) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827037) (lf 134155384815664) (lf 1827037) (lf 1827037)) (node (lf 3326211) (lf 114360215797796) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1006706695) (lf 3473729) (lf 104466221613116) (lf 1006706695)) (node (lf 8412526040113757855906) (lf 1008885487811166224) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117111478853765) (lf 102259682181178) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 6936615359831718608908) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217707533) (lf 3285391) (lf 42334217707533) (lf 42334217707533)) (node (lf 59927477755949) (lf 756691601501437980) (lf 59927477755949) (lf 59927477755949)) (node (lf 100949364644900102929465414) (lf 16643981388) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438324303) (lf 846754799298150414) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1204243) (lf 548892) (lf 1204243) (lf 1204243)) (node (lf 8929043885775664726162) (lf 7379517371482252951582) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 974871) (lf 14966587440) (lf 974871) (lf 974871)) (node (lf 16577880247) (lf 93469226172458) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080612379) (lf 116561319460940) (lf 2080612379) (lf 2080612379)) (node (lf 9224227824150620029098) (lf 9150512894450206359592) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321741) (lf 1004407183125233724) (lf 6510321741) (lf 6510321741)) (node (lf 3490065) (lf 765703199339659302) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40134925950983) (lf 3391821) (lf 7674728343549600366652) (lf 40134925950983)) (node (lf 8486322021408760414342) (lf 9372062961325334003728) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 40136939708425) (lf 113262180548666) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 6936714439023520940044) (lf 16040911015) (lf 16040911015))) (node (node (lf 43431850270727) (lf 3178881) (lf 43431850270727) (lf 43431850270727)) (node (lf 846771849111306380) (lf 819749693805658140) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412365) (lf 139654620758136) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718415) (lf 1044923084413141012) (lf 17114718415) (lf 17114718415))) (node (node (lf 83418980840614172431630340) (lf 10940039198) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996995749) (lf 927828389891932190) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510288981) (lf 1004407181514620964) (lf 6510288981) (lf 6510288981)) (node (lf 2056315) (lf 15570567272) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663780156267462668) (lf 15033172003) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 103916399665325) (lf 113261241024556) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510288977) (lf 1071986468652433516) (lf 6510288977) (lf 6510288977)) (node (lf 3440927) (lf 882798990016774186) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597575) (lf 3178801) (lf 12751192112) (lf 1597575)) (node (lf 88521290481808) (lf 79169132396560) (lf 88521290481808) (lf 88521290481808)) (node (lf 17114325179) (lf 136351522422836) (lf 17114325179) (lf 17114325179)) (node (lf 1876131) (lf 6936714436824497684488) (lf 1876131) (lf 1876131))) (node (node (lf 110512261177481) (lf 3473751) (lf 110512261177481) (lf 110512261177481)) (node (lf 127554691563656) (lf 100065759117336) (lf 127554691563656) (lf 127554691563656)) (node (lf 128107668906121) (lf 1008919572671742016) (lf 128107668906121) (lf 128107668906121)) (node (lf 16712016073) (lf 1098955282677366796) (lf 16712016073) (lf 16712016073))) (node (node (lf 44531361898509) (lf 878304192119652376) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416605737) (lf 123151745286172) (lf 35737416605737) (lf 35737416605737)) (node (lf 1008921229322158224) (lf 1004406080392364044) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 66528306159701) (lf 7231925398996240449556) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10671562903) (lf 107214598045750) (lf 10671562903) (lf 10671562903)) (node (lf 105015642841255) (lf 9372062969021915398174) (lf 105015642841255) (lf 105015642841255)) (node (lf 761939) (lf 778288) (lf 761939) (lf 761939)) (node (lf 1148553160883421374) (lf 801730896981262372) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 9463472261) (lf 3506487) (lf 1062963868517138480) (lf 9463472261)) (node (lf 88255274414894044227608610) (lf 98965710602256) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1614019) (lf 109963377180726) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 104462731952136) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 3342691) (lf 13624254603) (lf 13624254603)) (node (lf 26941055131661) (lf 9371846792941266337816) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928820162629) (lf 113263120072776) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 7674728317161321299980) (lf 16040943819) (lf 16040943819))) (node (node (lf 88520417992841) (lf 94568939094044) (lf 88520417992841) (lf 88520417992841)) (node (lf 92487031319405306755432466) (lf 1144050653250650140) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9003002018649834406084) (lf 1062972117136277518) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1103514964915290292) (lf 9002947938064399990804) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 88520954929301) (lf 116561319460928) (lf 88520954929301) (lf 88520954929301)) (node (lf 94905178124557991190806554) (lf 927833887450071080) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810587) (lf 1062972119552196658) (lf 1810587) (lf 1810587)) (node (lf 3293449) (lf 7674692301558441803812) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 129754989428796) (lf 9597689991)) (node (lf 1368103) (lf 900799095412162576) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 1116994970222854202) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 6936642381429482881036) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017453136398098442) (lf 3252619) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 59926403915789) (lf 954849988058529820) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644899552838074382) (lf 123159127523406) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1648386740300103758) (lf 7231970431693979353102) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 10134659219) (lf 878301993499017246) (lf 10134659219) (lf 10134659219)) (node (lf 33538661834789) (lf 9371765731446508404766) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777863) (lf 122608164274236) (lf 1777863) (lf 1777863)) (node (lf 2039929) (lf 1310768) (lf 2039929) (lf 2039929))) (node (node (lf 3959676955) (lf 1597516) (lf 3959676955) (lf 3959676955)) (node (lf 9224227823600260169882) (lf 123156577386536) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241755165) (lf 1062972120223285308) (lf 6241755165) (lf 6241755165)) (node (lf 3408153) (lf 6936777503711955402790) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40134926016521) (lf 3539277) (lf 8560226102284798001212) (lf 40134926016521)) (node (lf 57727112241189) (lf 900803493189877784) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933703852041) (lf 136351925076026) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908841) (lf 8781388846397831544844) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365067) (lf 107212047613968) (lf 87420906365067) (lf 87420906365067)) (node (lf 1062952877763625100) (lf 11543085084) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750412305) (lf 1004396184519131144) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906709713) (lf 6936714443421567451156) (lf 15906709713) (lf 15906709713))) (node (node (lf 99516071190661) (lf 107213658521640) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322573477) (lf 10603724830) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288969) (lf 1099000915631702052) (lf 6510288969) (lf 6510288969)) (node (lf 17114816747) (lf 936852087324147772) (lf 17114816747) (lf 17114816747))) (node (node (lf 10551960982613777399830) (lf 1144037463741677664) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564735) (lf 139649520484396) (lf 1564735) (lf 1564735)) (node (lf 123709622460577) (lf 7010393326728413020168) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178789) (lf 1071950177184907306) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p35093 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c42b783aa875303540f843a7874e15cc1d45221834616440e7521f8b7a16fc1ec51978be6465a90ec5ed241946b62df85b72359486e04e90d0a433024c046802aa42f077c90ac39724270eec41dc83b108723a442152118a42111c299520f807e03aa41cc8ed107148362cb86048de71bcc904520b88ca226e476889b0ab148263aa87590c69481e1998396a40b17b428b85930c01216e42e885a91e323c4443c8db110d480e03e81baa40305c40dc50a38e8e428a8ffc51d0c0d47f619a888aa3f717cc21090a68a87060c2a151f7a1b247da8fcc52b0ba147de20b83d907b60d3c8cc51f58a2a13ba8f9c7530edd47c62aa81b6a3df01f40db51ed8ca6095a8f5c57f0a0e17e289bc527226d1ff642e87fca3d3108c1d551e78fee0e5c41ec8e31079479645891e391c61f828f0c76b23bf1d443a68634a3bb03542c3807d08ca33e40dd91db8ab21f74476889aa3b31bb427451afa35e1fca8ebc77f0efa18d28eac02101dd474e295877d0e3547462f285010bf1441e2939106a39f149c2a151cd819607d229fc5270a7d472e0ee83e703e547260f991c78fd21f7a8b6c1d7032a45b40ff51c5a16606e28e1c195231d02b62f884290dde1e7a055c0ab001e02b28bcc69522f1470639687330c6946fe0b8917f8a4245fa8dec3350ff6222c45a8846a3770d0c1ea51b9866a41328dbc34307b146d637091b38dce18d28d8c59d039d46be47688aca35b06ac10751ab8b3a45da8d4c1e301fe08328c2c57d0a4246128d3c8b510b12246290857d032a05cc0dc87dd0fbe23b447487f3112207fc2d28536a34b1d4c8d1c59923431a7c3b948eb91da23aa8cfc11b03e146763a981ab23370d0c1d55199856a18d28cbc4190356429a8cac2730761464e34f8708a2b7106c8ad519188d212a28c7c5eb0806077c0ff518d8912462e448918991d221aa8c3c3350775224e4718892a30b14dc0dc9183912223a43ef5181912223a43fa517f8a6e45f644988e30fd607ca8bdc66d0f3145e63a785f10d1618d43bf86e10f3145de0d181cea2eb22d43fd47e991d21fa28b9c7f311da21428b8c1a30eb60eaa8b7c1d7215245b60f9916b8fe623b43f35169833e429a879c5ed21e5459e3a791658e6a458e2c7876ea2c3160c2fc515f83c6083a120c03d048145762c481ba8cf719ec33c8574a2b71e048acc75b0f3501be119867b00dd455e32686d2a2ab011c0775153855e18d28a8c0bd01cd453e2188328902b20544738821065945362cc876ea2971aec05e82ed056d4526193881390262002078c6550da503b6076801101e1451e2ce81d0a28b1c5c2ba51438ae607428a0c4c70d9944ee11b913aa27f196c39d513d8d6244e22ffc55f0ac217fa424c8d7109144ee0b1838121f544e605a82a6a26f17842a14ba7a20a1ffa5d2c8090ffd2b9e5d38ba507ce2b9a89ac163008e061a899c78f0db544c63378634a25f1aac365512d8b1a15d2895c04f0a7a063286ac6cf0c6901be03782768eeb013c86a476d8eda15843ba51299046231646f88c483d307a40f3802a8f87239c3e15127902e1ec487847ad8f5a0032892c04901dd448e15c86d29053239441447e583761eee3dd87e4a24320b446f881691971aac33186cb0c2a232c47288b880d701ac2ba511f80de15d2230c43f08c1447636583292237204c46648d18cb222fe35d86d284ab08c402482ef04a91ebe356822d0f5d204e47388208f5f02cc26386cd11961ebc40982a68f731ee4468480991ca2022406c23100a2197c12d47b18f62203233ac6150f7222fa273c44100d6139c33a8472a2331adc35c85d0a22f0ca488ac80911ca207a889c2310cba1c5412e801306ad444638a873aa21f10cc194510d81660afc151482f91ce20523d9c7b3105d442e21f80510cbe1172884c43f00a2197c22f51078b1e1512882c8e51025440e33286829057239c4155101845e002402a833d072a09da87fc8090f5e230434150fd8ac60eba3e3c8ab0f8d1f163e2886391be218a87dc71506b143e611880510cbe0962401c8df100543de3228039048543d63318682a1e717842c58602a1e308b402d8266a1df1f3c876c8ed0fe543ae2ac87f711c62272874c0590cca099a873c0c70ba1439638a864f0e7117fe2f685ff0f32172c274486f91b621ba871c5ed0b26146430150e18bda149c2c58574a1bf17b42ca8604a1bb17bc85d4dab9b5a36ac2ba50db87ba43663c287830c69435e85582150957078c01544a58956157c25250d5887e14f432d84608d7f1afc35e85d0a1a7166c0e850d18b36074a867c8af0d1323a444846878d12182c34350cd83c60322865c5dd0a6a07c4864c893218f238c3f550c58bb207c42fc90c38fd223a445750c1895e132a85fc4b509e11e4e2f885750f26174285cc5930bda142c85c85bb0c0142f6155831aa17711a427750b988d217b428584eaa16f1e043ce50b5837642ce3f988ed0fb942c62ce81d2a15f1fec45a88f2911707741f483ba83ab1b142e841cb83aa158c0e543cf879e031415b43d788f6113c284886111ce222a1eac3d70b9e0f52856c6ad0d9542ae0d281e1042942a62f581d72135429e0f2820ea14b1004851c335072d42862b78561213f0284253509d866a0f8c1b9509b880e42660cd81fe817f02ec05f85d0a12f058c1ab509584520902849c04701d1) (ReplayFast.packedGroup 6 0x4b162f0858b0c011f6e3d687daa587014432f825c89af12bc26b52c18bb24aea95fc343074d4ad629f91cf030a1172955d25d0a7d4a8e2b78772a4bb013c22e5255a30649b28fac269074d47ae3648702a3b3194422c51bf8ea61dc28b6c469094144e62f08604a26716ec275510d8152440602080450a8143de0d690e980ca15d286bc6550cae1dac2b784a0a197069c01550c58bce4ad247cc59125450f5e21c83d691db167494a48e989fa4972473c5dd24a923962f5916c91c717748df48e18466440246fc5f321ad236e29090ca8bcb179486246818af21a02448c5eb1121236633191328f5f0b343d748d786de4aaa466c50d23b123262f791f4917b17948f542418c96090245dc22b227122e614290e8916b08b4886485d845243da100c5eb0401098e1158262868308bc1a0433d845e0cf219dc22f06750cfe117833e867308bc19c42678456099a132c22b04c90a9e11682a6854708b415142a5845a0a92154c22d0551113e21c844e88a310e422844538872114a11fc229047d090e114824289b3179c26c45378a4214da299c5210a6508162f5820483fb17ac0fe42038bd6080a3c8c5e90f21137e2f384de89bb179c26e44d78bce135a26dc5e709b508f6114823c906f217441b47d7916a1f5a3f7c8b50fdd1ef646f87bc90c3239c430480191ce2002455c8e7119921ee46d887a8fab236c3ea47b791c61eda44ec8e311c120ce471883290e723a4439487791d221da427c8ed1139210647688408963213c2584467909e119a454c84f11b1229e42788c890cb213c432488d915622323e6c8ab0f991efe45587be914b235c47c484d91ae2132451c8e511451eb647287ac8f9723943e5461591761852451c8b90c29228645e86148b6b22a42da489f914e16d244ec8a30b6921ce45285b48ab3227c2ac4867914215623dbc89d0ab112c643984b088cf219c233400d8f6e003295ec19b03ff17ac0ff52bb8b0617e62f285f8a13717ac84d517b8be245ea939c59d24e542ee28690baa2bf17cc8af513d845a44f287dc23721f5444e1bf9112a16f17c485b50bf8bde42fa12ec23104b9096e118825a88b310fc22c445f887e117a38dc52b0e350f3e11a83ce82cb14b40b242578462095a12cc23104b109de11982768c0f17b430346058bda1812301c5ed0c0518062f686008a8f149c2a345418a4e15022a2c5270a8912e622184b888b710fc22d445d887e1172275c5ef09d518262f6860888e7110423942b7846a0ada276c5ef09d913a62f784e889df17bc27744f18bde13c23d0c5f10f411e662f887988f3b17c43ce4359846e0d621adc23706b50d5e11b835686a708dc1a94355846e0d5284bc237212d4ae60d190b0842717cc109420d8be60832853c5f3214d083e2f9820e842317cc108479b8be21e6a3cfc5f10f3d489e20c9226a3a71d548e9514b846a452a855c5f321551a062818680842b17cc10a52b788d615d295ac1fd0b6213628f2c19922c3160c2f281bb23ca4582959c69f0ed54ac601f80a2a2f71d648bd466f8cde1a9a957c5e124094ab633f8488a5570dc47d952a98ede1dcc3959178a54f210c3fa52a58e9e02b2951c1cf03a605ec90c51a98be646a2950c4910ae94a7e20c81ab07554a763a7877290fb22d443e529b8e3a1db294cc465218212148c4d18910ed4a5e0d181d0a52b1d3c3b787730e5a45e2949c71d0edd4a468c58482a51f067c8fd528da39206d2945c2b50da54a2610c81cea2d317b410c9168a443060c91052878bd606540ff52858bba05c48e5528389f6496a8f6c23123d942d62c3808121694a068f181ba90db238c43645358a4205c48e590c90a6949fe0409278a34f10d492081ba9c8f020472347fb8ff6469c21a527d84be1b5418b527ba4be10d23f8c85d0fe149e62ee8171036a471c8e547f38fe623b41928851086942ee37890baa46f10a491b5277870e073a416c8df105949d63f591e3036949ce3a98772a3fb1dec20791fca3ff17b410d91fea4bb01fc92e52718be21bb43cc856f021647d2340c68100fe111c24451598be6109c8ac526f837a21a285dc5f3022a42ea936c5210a6949ae06a81f4a4d305bc2ee87232309499e2f686050c02499628e821ea4c705c48c2526180fe04da92fc7e910a5497691c813510da238c3e9525b88ca121a92cc1bd0f9d0ea62ef83a8a2ff17748bf52578b3a1dba92ac17522fd494e3a7876ea4a305d40f9483190621ed600688ab0f6948be20d922ea49f193431a524d832a06e25f4c09d0a36054a51dca3b01aa2fa284cc5eb082642628adc5f122b5492e29081670a6d476623491d8a4931fa43e84897916a225a3ecc85d0fb1491e0da8881a3c61f4a0dec8ed110106d60de854f036948362f68219241949163b591d322f148de2f89236a48716cc2d181f2a483478c42a523f89fe17642f284af24761f3c3ea88ed11b6220445984d90a9617e291ec5210af605d439185dd0a6d48ee06a84f9026548e6340858500fe119427e8486a46f1bbc3ce52358ac615cc3b752338ea21a2c3b552318aea1dac34f8472a45f0d0c8b8522d820e089a900c57d240103fe0cf85f3042e08340e981cf01fe05e490c522b82e207ca2a1c5270a85431e8e381b88fc3177c06a87e1218e07c2914c18502fa00aa913c5f30356079410a522583ba0fa40b781f2a447)) (q (ReplayFast.packedGroup 6 0x5176904879ea8b70404081802aa8b30254047802aa8230124a0846f38f361bcc3ce449b8a0e126aa2bc50d0dda1c22a2ac68528a7229c4035437888e11942ea9436a8a31a8c384544f83ca0842a14c5630ae2129aa12c0f304be0c627a2c09f28493bc6778942906ca0d847a44ef19de23db41b58f44a89b07840d2820ea8974ec422752db83c24b6a8c2c16f230951262bb85d90fea43b43f48689115a07c493684c10bf10dce91e817507d20cd41b954478d0a021c463c7bf118d51160b785d9218f431c9125443807e03a2a20c4f7095e136aa15c0d5088e3982a13d42728564d32a1fc2ab07a94e4e2c99392a87b079c1ab51858bba4612975c1a925d550ee06a8e58a38b05c42be81d72389484e19a840d2426509a55bc57b0b0a2ada56cc199032a2b62a1cc1070425482e2f3920aa86f43049d08879286b21b43b08482a867164c28c86088ab321bc2ac52638bba0664931543183ae4a1aa17c58900fa4bf2a13c19b284d50b625c85d0a85745d441f52ed8bb6111c97654299dea0d7c7755427881a428a8e2c19b238a4af241ac53706e720d41b954258d46146c25254238e8e1d1462a46058ac61812a0ed41d284a508c7fa82db1d09509615d82d1059e3a22a11c2c3058a3a52a0ed41d1f4639cc1648f8ea83b507473882d51f25508615d82d3059e4032a0fc2c3058e40c2a0ec2bf057a39da0afc15f035d400681a8e9f05924002a0dc04d04bb197412e5419832a47149435417809e1182a0ac10b02a5126e03e9160891b126c2468574a827175429b4ab98aee15f42bc8ab8a8231964179825ca81f042410641b9833206e2a06c44724d9502e3918a3ea8131bc427454078a22181a765c2ab07b5225e1598634906b225c41a483b83320cd4207874b23fa20ec1cb4e55905e2082701ce551c06049c765540588d214342545403a7ba1282a00c16f03714ffe3f481f4a67b065499e87f723c648029fec6ef0f3d4fee8d793d4831f01ec0da418b831e004c0c553f98a0a03542f253f78b321a7c25053f5a2f21db29f9c71d27e316548f9519f832a075c2be81710bba4b2c29b888f113243b43f8919f03f94fbe42787e6a5df15e497753ed8092039a33ac11509e101d633a807500194fae28886f10e114fa627493e78b7618029f2c6a30e154f8e0b981b8a7c320e43ee53dfa36a1e629eec04508c14f6e37790b6a7b301fc09a53d78e9e468a9eac5d50bf14f4e37684e8a7a3157c27453cf888e41da9e6c66d23ad4f2e2b98214a7931e6c3cf92530ee61dfc3be866d0c9e18d29e3d1d70f314f1632c804904b94f0e1348298a78309ac14b53bf8caa1ad431a53bd8f020f629a5c0f92696136a9ddc6a50ee54ee615a83daa76f03e409853b581f207f299ec1df26794ece03d91e4a763219440353af8cae11729d6c7470ec94eae223817511b54e7e3cc879b0daa0ffc9cf84dca753075c84c53a783ae07fa9d2c4730ae94e8e07c92faa5db14cc97684d0a743176c86092ed0a654e7e44487fd04014e763f390ed037a4d469a881fca73721a42415399a1da08029cbc6230e754e5632d8458a7271a8c28b84a8a7230684053538f8f021e829c6c1a303a54e2e23484e8a71346a447c53878b5e133a9c2c1d703e54e0e04881a1228d4e06257884ea6ff1d3438d537d8096116a9bdc59d26e64de62b981cea6ef03e4100537588ca135a9b9c59d26e31a843b9536f842a4db608681110055447636b911ca6d746bc2fc53698136072a9b3c74f0f314d961a7871aa6c7157c2b881d08d3b1a7431a53618d46146c252829f009e4d7e32f8460a6bb14142fc535b871643941c953598ae6074a459c88711654d5e0cf81d2a6a74d4c29b5355a4da4d4e34488af0bf14d462aa84d8a69f1114253534d881a077c95e534b8b6207f28edd1db21a544e62c59138a693018c14c53478b26145c30453458fd207c29a1c19924014d06213820ea67f1114265518d888e176c8c6926ca67b1044943533b8096117299cd101053d4cde8f190c4a66b02e407553338ae6083a97ac6a10ed94b2e9658536a3e31224243853123e1476e2cc85710ae6129c97a87709a3706643a392fd1a36476a998c445265f059c2a0532d8aaa06ea137c26f0eba19f2995c04501494ca63ad84270f41209e3da8826a64f133c992c87b0fd94c8e02f80a4a643108498e531f814a006c0c3531d8f021e6a98dc8870ff1492e38e924aa63303cc09853178b62132a98ad18303694c4e21192c6a6231d5c1a3871aa61f18d4986c4b30dc613a2985c1e504294c2602080a4a60f00840c353058dee13b2981c4892317462c29952e7834e4b9a862c7f7110a4312980d2090f314bfe2aa848489cb1afc27284b8a5eb1c7497a52fd833206ea97dc46509b14be6022845aa5ef19543b852f5888a14ca865c0b901dd06b60d690caa5e7165430052f1832a075c0fe52ef888e49b426492ed90f62252948c5db088e4a4493651898906462426452eb834a00aa974c5cd09e14b9e1a28164a5cb201c45386828e83196c22e473d8e82186c39e52e38b2a18228a4d14921294b8625784d8a5bf16c426c52dd8c7e425296dc1a502c94b6644d888ea5af03cc26c52d588464b22969c5df02e24804223925491431ed445052d18b261802967c65108b94b3635184a4a597460c0db52c984d20c72963c269075d) (q (ReplayFast.packedGroup 6 0xd74a738801104216dc2ae84c5098e35846f2843f296a01146f78d6308ea116c22e865b239e48a4195805f023a34ea6b1d4d928aa37c433283051b0d3586263950f08ea127424a8de729b251546f58665060a36126a9c23d006a0d7415c94e7100a1f1c6848d610ffe20242f785690ad617b42b6855d1a0236246b18d53098a131c6d78dab092a147c0a58d569aa717b42f98d5301b9358e00380b11a6e0c2c18195051b69358636482391a57032c15082fa9a1334246d9823d1a1234ac059835d0572539c40287c7006a15a42b585ed0ada17cc2ae8d011ac203746ab82210446024c04e814b1b5e13049d78daa9ac317b42f98d538232088c6ab4d2b9b660bac6c44d0986ba0ae411e94e7100220842f685f304ca08fc30681190446358a306c80110420ae4195423f85720bac11f426586ba0ae411e94e710022084132914f0572539c40088211ac1099611e80b306ba0ae4a73880110421ffc882880907ee17c42f685f308560e54a7482a70c220994195811929ca088c1878d52847b0ae41ae94fd0c1a359469582f505d208f211fc5ed0be6342211ec35d047a200441085ed0be6546411f8d09865604641118d54847f0d7411e87ff220a08fca0b8d02847f545469c423d8452090411e823f007218fc3248d08aa2b54543568dceaa3334046d98d89282e19143568d37047e2e9ca8a4d2b8572345c695880110425462a8ac0b5054d35966d0835d29fa0ae4018823d100220843ff88092a3254546b0832b0bde17b42f981190242088c69980b906260c3408b8d651aa60154a7f4d618bda17cc195811904463582a8ac35d006208f440088212a3617b42f981192a29546e2188326aa330ae419585ed0be604641118d10aa2f17c42f687a52a0f1ea467a55038866375aa0bc5ef0be602e4a83460d857253f46d0950306ba1834a0b95169a13191468455178bda17cca8ac2231ab1544e2168dc4aa23201c3dc86caaa1f17bc2f694170a3d543635882a6aa17128ca84c6ff094d541e09c94eaa82f046419546858cc61a12306c2290572208c40f8803220a090411e823f000600c401c86370c1a18fc32486451a120bb41538d931a8a366429e94169a1334246fa55039b4253f415c95029a5708f4695823eaa07347c1ae95091a56541c11e4d2b8c9234c431f8d2b0c96349c018803919f6540c68655099a3e0d7411f9507900220848875505a9fe36026f4c05b29fd098e13282630cd2016c6da830b1a6d34266848d4f1bf237a4a81c53d2985540637f8d78a9ff19a413354fda9e235c2a7dc669222953e60eb85d903e153ce0e88220a9db17142e194eca9e30914a7894f329ed53d6a7a8772a9ef17b45ef54f58ede1a2c8e054f38f4e2f1aa5cc735297153c62f88be4a7ab15dc9ea54ef8dca1b1aa76c34307b953ae02f8116a9d31ac41ae82b90bde17b42b685f30aba53440598119023a049c15382231a6633f440b805f1006045c00894e71aa20e0c12281cf0145539e01a823ca9cb17b42f9811904463592a71cdcd1b420a246b854e18b3a1dcaa6fc289051638b2a6ec5990b3a02a20afc1c102bd536e0189094a9b3198ca2a54d181665342a2ac63f28aa535e01a9094a9ab442c22e8045053d534e24a910aa9a31ac41958e55054d533e02d8665222b0cac88a82668c17182c30886cca99b21943e04f1da99a3c741b58fb0a99b0d841af8efca997119427d84d893ab275c4ea802aa993045491354c78ae61e64187879aa0931c541ab4f279e4e3edc1b29048a98b00fc09c94868dd31ba423684e8a9871264328804508bd52e62ce8183297215129dbc4f9276d530629b90c907514bb62bc92eca5ef193497b48cb8c72232aa5fc5150e0946be2a585550bf246bc0ff54bd8b22024c0c081cca9773a547d182df206152e63a981a3296f1dc40e894b5808a194424c845ca24b0b9489254b385ce5242a1bcfb91c8a09f47f34f89802a008c0734e238a0250da70bce2305120a0c1468e169c473e24145827f1c453e267c48e1aa9633ebc16d8e9e9cf739ec7e08eb305a240ba73dd4b11d360b3c73d54b185b60b547d454af8a3e1c2aa56c041015152ae0088021031152a6007801b0311529e13f82831f4552960e280a2a947196412c53538aee4d4a51dca3b15ed4fee2bb93faa9430fa4473549f81aa04daa4ec65d04ad20de3918836a9373efc75882d120594ffe9ff87f48773405480f83b91fe5526686181f4906f48f40ba8899106e0dd27c4c2851f1151160cc85832889525e010818ca92b17640b7928ca927412c78e83711f61524632c82568b4b011c0c641f98bbe036c0fb41ef83de16940fc548f89b616842fc548d8f3a1e7c3ac91d6a9171a8ca0254898096521e05c80e8a90b02f407444e38a3e1c2c2718702a90701340288540a9031bb428a8708873308ac1178398a8ff1bac384547d817e03a2a3dc7f9110e1fdc2f580f908ca1edc2d4c5a909b14d163fa80d50bbe4d12a3cc4650f6d51de2c585e128ea1c5484b9476a8e714fca3991cea8ef1cec32d8540a8eb473c29f816328e7013c0c354718b7a16fc1ed546f85560be2a36c51b0d4612a2a35c26d0cf951a6377879f0f3a15843ac85bd0a82473c32d91d6a8cf12d4015546589de13b42b885cd0429518e35c84b8a8c3011c0258540a8bf193414d44aba89a084c10881a90955) (ReplayFast.packedGroup 6 0x15b42f9855d0f7e0dfc1be81cf03a2088c684813f06ee051431282fd04ee0c6437c877107e91efe2e180050b8a0aac1ee834b046e53b4041827929c60be469f864d0ce609dc00f90d48b6f00142e285c307fe3b2c0028cfd0be62dfc2db841118c104062e285c10bda15b42f9855d0442088c1bb81d102fe00ac156810101c603221bbc5c50b820dda2dbc5f1196d0dde0a287be800b020c2b585f10ada16dc2ae83f7000a0ffc307885d06ee0eac1bd8379239e073c5b18aa1164a32b44708ab496c717cc56d8b7911c22a2a550c411161e316c55088e182e235021bbc60f07fe15ac2f885ed0ada17cc2db855d0442088c1d5837706f60de4a7191cf03a2530c0a581451b92238462b8b750822326a470cd1d0982372a42ec60f07fe17bc2b585ed0ada17cc2db855d11c208841d5837706f60de4a7191cf03a2530c42e822302960274205840516d62d9c5b48b6316ca13ec2238de490bb15742b685ed0be608840e885b7239e17c442e814b028a34746ea8d491b92372c29884c119a523862188d5690bb17c42f685f30446355c1928a3108062942307c5f10be6361c30780fb0c93318c5c0460f9b0e17c42f98b55187a090e2088c24800b0fdc2f985f11b8e10ac04182b906ba343447082431ad6345c17a82e91b663624322860f1a7e0e54186830f073e34dc6da80051b35183e4708d1705d2362417a8db31a1a35ac1fb85f30be210ac15c835d1a2a36dc186830f070e34dc6da8d470c9244f2121cdc711c20fdc2f985f108560ae41ae860f048634541868301061e36346ea8d1d1a7237441c382f5227a35246e78649902e200c42e4243810634341fb85f30be210ac15c835d1a6219241ca830d06020c3c1cf8d8d1b7634e46e880058e1e44f440b8803105a090c002833c8c1f371c4708d0d01060ae468982f505d235ec6b3860f0c8234c4186830f1a6a35f489e881d0f7242b2307cdc71a1a0fdc4708d1305ea35ec1748d670be617c4215839505720d7468a8d7f061a0c3c1cf83871a6a35f46b68d43227a056440b881d105a1ee419e860f2159238668683f70be617c4215839511c234541868301061e0e7c6b882b906ba00d46dd8dd51a7237446c68387227a352440b8159100620b4121860f0679238668683f70be617c4215808306ba032c13c82b929c634fc1868301061e0e7c13982fb174e34cc6a28d351afa35b46b380b50e1e44f440b881b105a1f3447080fd09aa54026a2c0350c92090c6c68d391ba21ffc882913c974f35ac6c48d371b6a00d4324913d174e090a69fcda11a63360c13d8d709a331dbc1fa4d158ad615b41d6837b1ba934361fb85f30be210ac1ca82b906ba17142e0856b0ada16dc2ae8231049e0b8c1788377070a0e0c17783ad047e05948e7830f04e20324015843f1a1a36cc6a38db71a2e34646d64d0d8b6e15748e78d0d1a6236646fc8ded0f5f190c3d74d0d8b821714064856d02ca34346a28d971a2a364c68cc531098e2752686cd3f1a9634646868d2f1ac2342a69fcdbf1bee353c69f8d618e1e056489e91210679352e05986ad054e205c40d882d0f8e352c01b84c71ac1352e6de8d4b0e1e056419e51b78ce637c6031827690931ab415343f58be217b41fa951719ee1e9c67843f58be217b465b8caf0f4632ca1dad13d103221241fa83b5076e36a41cf8d9a9bdf37c46f78d069be30a346e64def851a340a6f5c5ed0be608826f3c5c50b8646da6c2c041014d35965f087a317bd34ee8578790864f016ca7d423d8b6e15741be837f239d020e041832719fa53c4041823d01960ae41ae82f71a760c0418483071ba235c469c8d8329ce2e946f44d3b9b0a0c9a67ed5131b410c9e5e38d3b29e2020c11e80cb05720d742f685f305ee0aac15683271aa6088411b856d0aba026c0e8829702c605fc134826b06b618bc01543278bde17cc6a88d5729ce200441083270232049c69994eb19f934ee69d8bc71a7617b46578d3b0be2359465b4d818afe32226b2cd3b0f4632cc2b5855d26e134ee04185c50b86359469d83d91b02361e2f98d8716a7102c204840516a5361e2f885f31b0e30bc2018b5e9b0f17c42f98401080e2dc26c2c0831b03540c6d44d65a9e2020c11e80cb0ad615b41d583ad06020bda6b1c4331b41354e2f685f3044534ee2e285c30be217cc3e5842a9a1317b42b685f30aba0884111808d03a12bc600f86348f970aac1ee47bf827e486415680c88c1b1e9c5ef426595e21e9c57a423f8ad617c42b685f308560c341d640fb8826103c5b04083810609141c294f7178e15742b587a90ede2f82041cd7101060d7415c823d29ce2004410823901960bec6d08265047d020e684835d057208f4a7388050f7e1ffc3e58809006a0fdc30680fb1b6a098c6c08083060634da041c5ed0be6015c08d8083036208846ab426380b253fa07dc0fb061236a207dc5f106160c1469b8d810162015c08d80fb04c6104c2038c63881a318a306cd0906ba0ae411e94e7024e1832684c35d057208f4a738801104217bc2f98d531a763424057832b023253ac6994d3b8c1a33f62f685f30232088c67e4d09847a032c11c8d090d920ae417d8d53055a34ea699c5ed0be634ca6b0c5ed0be60374699c119023a088c6994d3b86ba539c40287c7006a17bc2f685f31a76037408c811d044653ac6994d3b846a)))) (q (q (ReplayFast.packedGroup 6 0x12c221dc43b08cd357e2f88d5e907f196c41f415f80c2057a55bc589156d35fe2ca9252919b06ac9a042418be22332114c229048135f62bb85d526a925862c589609af70e24a0d4d77a1c24b1428b84e69ae313bc276846f28cd35b63ac875523ae46d43ce4d6b8a4e44b2272c5d1018613926b3c39307161c5439c4d6583ca08326b1c217033e074c8d492189ac3270c3d48a069abf14a4220859d0e9e15d2216cf71085a3d7a6abd05f1d42131c82c4d5581f23ba26a9c58b0bc214fa6a7c43f0c5e18742c885410a7e060c39d4d4b8f0e17424f5c5790b0a27aa6a1c51b1a85352670b94369a8f50a48684d458b3610fc22086a3213d342606a8e6093a71d6c68449c988224dda4e3c9c709ee14044e449c793a613ec4e34d43887e110404e859b0945350628a8d389a7f13d49e74d39888611049e94d35887e11049fb4d1f8baa52649ea4d1d83ba157268cc58f0a8134562ce852908821d4c684c1a30ae933f60cf91b099a70fa40ee81f2995b4b04861922499374fec0ff4bc587de2f1261ac1ab075d2f262cc93ba978b05d42ee916e96d727944e8844713e92d8e1fb824507192716286916c933f1b5433f870292c317842a048e384d2105c1d7483f8a7a117a34ec3f70556094417b4625883e4c722b4c6930d3915762be88e287eb16543a793c8873b19541c94095812a0e746c782cf1acd0e7615e8cd2812b36946b582c31b11023e080800517e22d8c1fa808f1a6a34240a2823e811f00140808bf116c617b42f9808f04463422047c00502022fc45b183f5073a023c2f68bc30bde2efc2f88bc90ad215743128cfd09f62eec04a809d09521e8c34f8bc48c4b00140808bf116c60fd40a48d088adb012c2b5c65708c10e76002810117e22d8c1fa856b1b4a35ac16182dd1b120e746d9456b800a04045f88b6307ea15ac6ba82bd05ae359c1ce8d7a8ad700140808bf116c60fd416782bb195a363c1ced14b082e379a047c00502022fc45b18d09000a04045f88b63073a023c2b58b6b0ad917162818c8a8adb15b42ae8d5303a515ae2f685f3044a34221cec5f10be610ac3078d1e811f023c1ff8b63000a04045f88095013604040028bf116c6025431283330bde15ac2f6856d0aba0a5c12f81d303a205241c08cfd1936347461a874b03360e7441f876f22ea34649d48b1e812b17b42f982211a11023e312834b0692023c11b8b63000a04045f885c50b86347c1ed80bd056a25840158d15012a09b414b49618be217cc4e289610826267a68ac02b0c6a011c04a83930c9e0a7a047cb63011e4f02312cb63000a04045f88d150c4a0c0414b8d35028a342269acb63000a04045f88d531a11347e6bb8dd7059e36a261ac5ef0bda30d461c84f7186534762f785ed0be62ddc5bd84f716e9326e2f785f10bda32c465284f7193534663d18ca109ee325a67eccfd1af1344637586e50c692d8e68e8d111a322dac5b14d15800a04045f885c50b8615ac2b683dd1a3e34d41d5860f1bae34546c84d358ad617c42b685f3085634ce13483ac9a3f170c2e283dd000a04045f8856b0be215b42f986251a3e34c61d6842a9a330e242b5855d1a3134466ab800502022fc46af8d11057a3554691c0bd224918962e285c307b2189268fc00502022fc42e285c30be217cc1ee862504d210aa312c56b0ada0eac3078da90c4a375a68ec00502022fc468e8259009201340218b631a23355c6af82d51a2134762b5855d0cba346268ac2c91a45344e6b28be49a1b1b1c31a4d099aae357c1678d509173016c88a422b845622e2681c063014533f66d782cf1bb1334e15d8d74995b377c6d282d31ae9318e02494a28c4b0b5c15e862498b7194c612c04904b118966f1914b1b21170635882a487eb0fd468b8d1f059e344a1fac3f51ad60b546ba43f585a20b6c6d2438397f61e9c5ff41019ab204041c185c10ad617b42b685f30aba08845b583f48b8317c4a7b87a717c90fd62e081d0870704042f685f307ea08843128005070634fc11f87bf082e0fea1c1c0050ada15741c18af103a10fd62b5855d0ee60fd25d3c1df250d2dae2f685f304462d9e04d822096cb16147114af18ca62bc25b1c5ed0ada17cc2ae94f295e30a54550c04304b11efe14991b68c4b371c2188da08b830e1c68c45b7857e53421dbc2af055a18945788276876b19dc13b437787121dba11fcda11ae20a1c681423d893a029a041c5c30b8253ba002cd591bd6001404181019ac63712041c35d0572020c00285b70f7e0edc2f885f3047e04042158dc68203040411e8dc6820315ac2b6855d075a08cc138837703a205e408043778ada15ac1d68271046617140e292e70203270c080423d810615b42ae8237073e0d14698823d06fe0df46ea81d11a92530c1bb8dc8847f0d7415c8083000a16dc3df83b70be215b42f9855d1b4a36a4215823f046e0e7c1a28d3f047a0dfc1be8db703a2351ca618dad06ef14c44df8376847f17cc2f88da9085615ac2b683ad047e0c041878d371b120ed46da43b79b4217c42f98def038a371c215839515420c34180830f073e37446e28d491a7236346dd8159227a0edc89083389543360c1418dcc86ef0ddc6a946258c4a09d401548e18ce609da3dfc5ed0be61efc1108d5890bb018c02f83188f7f170c00285c505560f741a4823729da020c13c856b0bda) (ReplayFast.packedGroup 6 0xc945d1558984e60c5aac3c6a30941561607994e6aaeb55d4522558384da0a62ac0c27306394d2e07c934aaaff048476d534ba696155426e557d80fe121aabdc073252d55e627f85d70bf222b487681bd2aed4d762eb935ca3f318d486c91f8aaef12bc9a8c0f926a1523e3fc90ed110e22b4a475575947e509c52753d38a2a4f4a038c27100e142be36a8318840b42bc1025573809e128a9acc56126b155c61f58bf0aadf059c9365195882e465229bc1710a6d49a60ca9268aadb00540138186aad702fc0774547a39e151c2c6910aaad3058cab3c04d03195596183813905ed20fe027883e902322a440847cb8b7e1f2a3a0c5410e82473aab1c4172179558645588d2869305e41a4555f8666479aaaec19b080e080aaadc23704660ec25afc40b16bd547e1a1951eaab3075c0b79418aaaf0a041315555a1da463a234c4691b6d554e58281731671554611b823507a9553e1f89526aa9b042c37888c8aa97119427a8484820b04146f755498636551e0348276aa8b195c32a853eaa87011c0c4554191121ff40fe553fa38e4932a9ec44b114154ee377879882ab032c0398154a67f12bc99f5539813605521e7c6bb079d4c463979310a54f4a9c1de553780be00aa92fd25f03e954d60ca819b153d54ce15582f6aa63035422388daaa5f075c46d552d966e2c9c2238b2ca8ab31a4a2a8c6eaa5729c4531844714d10d260f38348aa53025c0bf81ca9147228c46e55278bbe036c0fa50efa1de0802a92c08d1bde0542a91c41f2a3527260ef89c8aa43034c0fa551f882e546aa8ec09f02a9546e1fb943ea75b111c9d69374aa335184074551788ae4404a30948300a554562ff86ed0a2216ec2de84e90ade1e629bac4f526e9544e8da941ea64b12bc99284caaa1f1bbca0f550587de2c4a9ccd39910a11afe2e886bf097123a619288e8a27f150489f91ceaa07146c385550181e60c6a9cec0f9095e4e740fa534f88c64d3aa7ec2ab05f553ee28e8608a9df15ec39194eea9ef03549938da8a9df075c0ba83ef22fd4b8627b92e08487104c12153ada75a53baa79c44729dd53c63ec8898a9b312bca6c54ef8af6176c299542585565092a76c0a129154ade3ae92b6a63703e4257931aa9d70b948a8441b8eb6106c9c754e98cae1162a06c5932819539e37884eca637080c98d94d88d8b1b1425c54e589f24302a71d077098e3ac28c4c4652311536627c84d8a747140c25793a2a9a3159c3cc53db883e4f6a89bc58b226d533e2c984690a16128aa61c503026d52961348e9ea94711144b054998b1651849a054038a1611a42c99403214d519e32b864d0941515e15786c6a8ab111c63d54378eb610949fe5429912614caa03c269052d43be87781328bff1bb428894070bfe1802a0dc5eb2835507e3ad8798a83712bc07c84f9213e07f42a8941590e61fd2a06c50b0c01500628b86a30e094fee3778318a7ef12bc4a853c98816101c6284d67872619546b353ad910e22528dbc4af037a213c2a884d68e771bb48db46318c3e18c439d5397810206ea9c3c6d10cba0bea9c2c04924254de630b9396a6ef418c1b58fba9e3b3c747d9904506ca3c826a5c67b04ed18ae317862b0886352a9b0c1a3075d4d7e028935e877f1bec3cc416b82d62282117c04d04b508b6116822f077d4d561228392a6a7193414f534982c60d629a0c58b226e1d044b05319892a440422e53018d760ada268c231046a0bda266c4cd0b42134297ec24505ed4b3e24992cea5cf196412d52c78ac2158c1d547878e261e1a95fc6190c521cea948c0f909b14a1e02f80a2959b2b342238abe834f0e9c1d781a706b149ae3ad879ea44b027c9b052138cba096a8dbc51509d9463632a8738a3170e5c38e8333071d09063768240976b01ec5da516d8de2042c2764d6b8bde11a46b5515d88ca427a896c2ab062d090612094570b9612cc34b9300a243448414f4dbf987e01f4522450d8a1a36fa892cd11063927a6220844309d227a287ec56121f944869a480a4a22b1a8c86ec2452785435e03993189b9f14346e750c381f24e7a85fc063014d42ce118838aa15b15842b188e2985f44040e64b5f880e100c6174b5396a62d7c5b850a78b26142c8c8509f895e03e40fe931b09b1409e2d193869dd3100c0ca8ba72166457274fc417257d3976347869923ad388e7d58d871ff9385e6068723195537e612282969bef110429485749bdf038c072802a86930d246f34ded9d3e14c472e4deba0423b5426a90269bcf06740b24de5a0563e9416e903c9bc715849bc4071834201c26efc5152829376611b82330759375681590350a623c4a5afc40316bd374602f803f014d254629085db10e5250e4a789510055022e4a28943005502268c5848280030224000808a9b9f1bc49c54dcd884a1d6c0d192c69b970e4c1c5871506b5257e08790be92bb25744af802a9b9325dc4bc802a9b8f1074a274dc5883a429a302c211042616fc3024dbf8de243726dec40508022c326ddc1ab0846084a6dbc10b0dee13ba6dac5130c06157c2b184eb0b9a08326d9c5db28192d7e200840516bd36be14194ce9b5b077c9094da98bbe49aa6d0c1992801366e2bc918c9b3315e49484d918c9a435a6c7c589275903ee20480fa9b1b0104a524d898baa4d4a6c3c2bb283d360e2c492fc896317649c24467887a)) (q (ReplayFast.packedGroup 6 0x48a48e7567da1da4e9ab3dc59d01fd59e610e9604aaef13e4abb565f8eda495c33f965ea4c30c849305677812e0742afdc167075148660cf8217235257ec90c567580e6451a9cec1d701aa13e49ce5673a64a1f9a3edc2d91c9d05de3ed8176ace3026c0e84859820e371a3ebc7d710b159be2cc8772acdb19443b5566b833a46c2b34c56f094512a62cc84a89fc73ed47f1827b203d08be32e822e874f08dc11983a6a1e307943c0842107b522ee404910521e2184445d50ffa1fe099ab33c40b032a4c6aae8c4af2ba21362380d62b0e011e8621481150f42172c2e784f10ae20852b32c50127a9598e3a9859d24e61dbc32795baa1a302848685661833a05e48d8565f9bc64d640b380731b3559760b880812629596e08d81b6acb30ffc9fe40bb817603a2b2bc407080630aab2ac237046a0f7ab29c19f04192196733811b1c191f0643287c10109274e2f889d2a1d306848745651859a3e3a247c48f0ae9502e53a940b14e1385e70b8cb2891f123c0328472ac9f08cc11a8318aaf7059cabd564d8dda4d9a8cec4192339592e3a991648b3f06646d0816f07de1f743ef889b0fd216b42cf81f2ac93148494287f110cd591e2188f7a91674dd42bf85d71165361eb2394211b0e3fd2b23cfa31f860b047c956458afa075c0ba9418ab8f4ea48b59250a6ef004c1ad48d7ab8e235c9bb4fb186da3ec21b1c3632095590e7d98367208959062818447260558fe0d181d1075e023404e95daaaab153caaa87e6a4a31774928563d8b3a1d3c0cf85f3043248742dc85bd0b7e15d49b384e7041958ee10c9604a77716749dd56398dfa58aab1bc3c906b135960cf82191ac958d6232858910ce1eec90156338ea60eaab18d1ab257201040c6562f8e7e1dc29f0c5110e0d429641e90a4916722cc2fc50a3a1464f846d0519b8ea6466ab16c595253958ae8bc877d26cd431e0b790c6a57b1fec95e5629a2021d02b13c5e122024d02b12c64d0ed9588e0d5922cac43574c456522d841e48b410a561f885a3dbaab8c3e72ae1449e89388baac3b1d3c3cf4d0d8f521e9c5fe936717fd171e294852b0b8e1724686445f8ca2117ab0dc4bf08f6113ab02c5970c113586037827700da15d252bcd6113f9126624c96048b8b171452b5619991613f464f5617803200440535615a0563ef413d8feaac271c3c19e5611816a44f407e87cd1035583ea4494c5094558360d58db52c17173c10a560988521bdc08a9464ac0f102c47256058ca21a9a968c51925a1580e10e921ca407161c90156018bae141495d55ff82ce504aafec6f10e0d57ee0a081e104194c5698a8db2a64b06f487681d72aed23c62ef91371aa6059c222932503dd144e28988f0a723073c9c881caabf30e0484b416182c207aaafbc2312beb08cc14b55f38bbe3352af8c1d70bc9438e10d90e2abbb57747a354cd8842079498e90b70ae60c2c10a40018c7a11f400094cd089d26566af8994abdf010c12dc65304b557b62968527031930be2c88181185d57ae38a8354845f0e2411748618c7a08ac2278861101557a60938e10abcf48a489b55a9a47a05d444c87f103dd52eea5d95a8a79713949e555e580fe140c721551784364d1a2a1c5910a851b0e2c69516856f1b0c15b504ba096418c1af8fbaabc7041c91340dd898e02c406e55e180b6099aaefc063051e02a277ecfa11f720a0c7c543699dfa0da47dd54bbabbe52ec16782d11d6952eeaef8e9d05b652eaaefc2dd05be0b4c74a55a9abbe56a473982e1297556a616b95a8abbf3eac73e82d51f8557767af82891eed576e33d93a4abb31d2c1cd55d79a221c0aaeac16f11c9574e2f385d72701574692c923a959b2b3456255cf8a4e14ac39f55cd820e08540a790ab035237ba6dac75b0f4123c60848db5043616ec2df84eb09bf15c41064203840608042aa85570b6216cc26f88f10f21572e0cf821904255726009800f06ae188c13b55c79e423ca41b68efca9430774a5055c58a3a4b8a07fc0ff03c2358aae1c74f26e5544e0b89418a3b705c44724dd983be100c1004ca583461d4c6ec4c79a3ae544a34dc1c3037e476a348c69b0d22475a62ccc590822100c6524c5998b2102c63c55c199561e9c677548f837a43b49a553d9864a4f625afc7f9291e221c2a584dc96a72d7c5a94db5843636d26c8c5991b21504e2bb9412ab1b079cac645338aee14ca9b2c75726c936ce2bc8db29ba304e46e85231a46648c21dbc233076d47c62c391f09a37162468d54c18bba5302a3dc4fd28f54c0e2bc9302a5a715f496953ab8af24eaa965c57d25954a6627a929887af00cc1eb55bf8dca4702adec37f2b771c5439f52a38abe4a8aadcc40708163132aa0c3d9060e0f7226dc0f92a82136aadbc78126cd56d634a87708deb1bd427855b3991e1e9c66455b1996656be3d38cf6a71f107c9c755ad8dde4d9aad5c65d0e7d56a616c8e76ab4f1d443b955a587820ebaad1c6550e7d568615582fcab3f1a8414f559d8a5a14ac1ab48a391461c9aacdc7dd037542b63a986a1215a1dc2accc69f0949479604091e4ab2f1a543b65595837a43b407c92df840608042aa92deab03051425251f7882e56048fb450f8ae20eba234c50f08d1564e34b868d0c6956461918132ab1f13fc6434d33834634caac6c34d1bcd42ce11b90b28a671754299558b8646) (q (ReplayFast.packedGroup 6 0x3a82989c71d088e15e49d04b4b83561d4c989465b97fa2d2c32d8bf4aabb075c4734af7a8f61edc2d693b48cb72bdc5f8955d152a196c1c1926515fe2fac5fc555d87065b6c51e54f38e6a013e027876c8f1705cc92644db8bbe075c2f484af09f2427c9da84db0aa21fd43c5887295ef0e0c2508af6a7ff075cb3983a88943165490285170d3e468c2f0876d0ade128257bcbf302320e0c2818af701da2bfc06a8bf70a223a9a99bc3832d8a4b8a8f7c51125c52bde28193a311121ff43ec8bf101f2196c1c18595081655749ec82011746075c57b91a18ea64dc27b9c58723dd3d66232966697d7102ca894afd8dde2bf45f58a3c95fb0e0c7b98afd0c0215849c78bf123fe5b2c5a54beb87063dcc57e86010b2e15843cf860702323d6257ec3831ee64814a8a8bf70bce13cc28e8a3d17ea2bf48d08bf308ca4cdc54a807d16022d2c0768aff01aa346c5f593dd884e49aa99bcbf1070654545fb821915fe2d2c2ef939d01f210ccae8527581aa49d257ec7890cb60e0c7b9920517fa0e0c89c8afc9ee70e0c2de941f0f3215847b985170bfa0e0c2f087890cb62ff457ecbf515fa2fe42238bf29ee70e0c5fa85e12a2a2fdc3048f7301da28f427c8bf515fe035475351a18f12196c5fe4f7397e20e0cb3c821b2d7e2bfa7acc429043d2ffe44d888f29e52c0607c84fd08ca065499b920295fb3dcc9ca84590ca23d6257dd48304b924fe3a3893f2ab92be621790ee932708cc1188298931b177491549418bbe03540eb93ff213524fe0cd947a8cb7196c4c683831afe16543a787730c9e17b44a0893f0d3e17fc3509179252a2bec57c8afd1746527429584f52bb5264600e8023022e593a4c6cb010cb72fd44c68bfe89431284254865b27b9263e2b7874d261d26361c185ff070616543a787731afe2fdcb7f91a117e613d44c891670e5a263c4c6917893230e0c2ca874f0ee61a845d18d7f0c9e17b4ae7949d13262644aedd31f0e9e1dcc8eb96391fca531c88fd11f2bb546861c185950e9e4682b7fcbf7070635fc2ca874f0ee619fc38e85df01121a7c5f940898af2111c27a846501115bf62238f7cadf71c7493154f182e201f46d994f1293d5be60eb855caadb0054ab69340809f4b1489b8d53009e4b3ab7bc1d7096245ac0ff55f983ae03543a593a90336104c3fa87f70fd220f4a7c8da906c20e5a0eac1d507bd4efe38a95f88bab16f436343838baa0e0c5f8531f8ea21a2c3b952a98ea21d348cc4fe5a0423f9413d8fb6a42b15cc85080a10eea434a8ccc70b277e1c220dbd1c7036d34368cc831a97f7010498f4bef8172424a1b9c72306e517565fd92a90baa264c4c88bf1242a1d3c8d18bf32dee343451e88bd115a43b437796df271e2a545f791c3015a2d2ab7bc99113265bdc3b64d0d97e248544c889931a1a5bde377962a9a1b2fec9548bf1242a5bd41ff874f29c22a54b7b8d0d17dd5bde38e874f1322264c9c793210dce1b845a591c111222f9a686cbf10e9e538454a87730abe1c748d18bf31322264c2bb96f70e5a1ccc8da8d0d0b964f4c5fb84fb1b1205c457f56f797ce528457f56f58e9e4ff2954cbf117f226444c992150e9e163c9545435a86a2212b79c1992de34a14b77d1c724015bb604d8222add71cd40c356e9803e00a40d78df6adcf163c3b956e5a482480a348c74f0b321a443b956e39fce0a247ed56e183fa22b42a785f8a79b1d3cb0e93cd0f355b7e3a7962b29c145ce21a917321515b76223929888b7013c22d56db843a57123ebd49f0fae10d2b6cc173262950ee0b7943aadaf01ec93a551383ae15f4a895175a2ea4d32b6ad1fd03ba0fa442387ef24a15b4e04081711b355b4603f9640ad9f14149d956418bb65902b66c07b25194e669cc8434ad9714749629679152a2fbc57f969517f15b265ff87a517f9476e2ee91daad8f177c9ce51b9880246e2b62c51117ed485e3a5819b080e0f8c3bd8335242d5b0e2798708ad83075ca0c56bf952a2fac5a591c517f1499689c926525895af62f39634ad771614a3d521597f61ea45fe454d8a9a4852b5cc72b236917fe2ff86ed2d6f16f49b356b580fa4c52b59c5d70bf15ac62c384650b3d5abe23a94e91a7d5ab602b847d010e231c34356ab8ca24cea3e0c0570066190c23d961b02461f02b54c5910a7d43fe33290fea75f01149d74a5f898204a452f56a78ed61d4c7bcc74d06ad3dde314873e9eb33de43b08f769cd35a7c7ac8e68ad4b0ae4b51c6590da53d667af82bf1eb15a8631486d2ad3f0ae4076569d813642c29d8c21b2d31237e9b688dea717086c8cb48e38346238a96fc183226d490692084348a17164c28593e72715114644187f525bd01e63258451276208a203ac07900e95a6e8d18d84ad1f5a3c6d948cd919a173c8ac5699820e36eab4bc2270446067c98551c5880e4712b4ac5dd02e2100c1f388e4ad2701f427e8130ad234bac2ba47fb88061fec9a644dd88ca13f426e52458e9e49128b4c41d22d149b60b8926cad1f223c0de9374ad1b1d3c98e568b83ca1742b44c5dd0a6d4ede0b79275a4ea07ba42fc0d50bc2162c6d487eb23c606dc0b39627293237f23d6c0d5264a1f3c9db44538f5a217c2295687883a4c2ab42c01901d15a0e2ee817103e15a062ef80d529c959fe3a79320a7df17a42ee852103ba4a143bd93eea453) (ReplayFast.packedGroup 6 0x1b6436b80a5126603d4321807519f124660ee83e70d9224642798d0f13b624342578d198bbe53da687c7a51421336625784f50bbe549c06d93269233005c01280e903ba0f9c48c891119b2277a679c7a5122533662ef84af0bce13f46d480d50fce34a44274cad8a5211042c889d2984307ac52b4beb8146128a5f1c51d043643ca59fc9611af6354a4f4c4272c19275607a80f7089254f24cac43f0882164c28b958692f3158c9b8496f926e01f44e745c3874226a220ac43f02ce05c42e189f486d31054a49836706d125a6456884c92bb1a7c0534951824e16da4a5d04b1f62590a228c5d7095e13fc2f381df01f21144abc854910e523669b593a6905b005c0148025003e37220f5c1eb138518ae0ca941a83d720b449b81eb11b217b468a89ac83d7279c416862b03d6236449b89df03be426c4a587772b5a24624a5d6db11a612bc0ef85e70fea1fe44a889cf110e25649d183e70bbe29c421f89610bc2059cb01916f11fd236646c89fc92870c9421a462b91b220b44f3862b13fa256444682191232250caed8910928707741f38017004a277c49dc1190bce12bc2ef8da901aa03a43f38d0f109d24663bd8a108c5724c4aed88d31032245c47e892b124e24bc1f381dd1b52111c3f6887b2d0107ae4f388d912de20b448c8029002e007c01285ed1a2a25743af83b3087e14a446996db12d2259448081eb1276177c06a83e703ba07d43f587ed106621ecb40844712da25846a991390bc2059c0c1871d037e18ac84e899491b323644bc89430806077c3d3894b13d2275450849e9993606446af8a1093ab357c0c8874f080610fca9d89f30b7a34644ac816707ce5bda4a1c82d126d23663d38a11105a24dc446c19f1abd20b64f3888d11b227f4446882d12b206443d38943250a1fa445793d51297279c27d84f31a6a273a4a1c5f314221d3c6fb858f13e520b64ac882d13ce223446c89fd0b061e9c2ec8a11218e250c4f949498fd2553a4a1c74f22ca266246cc1b1103216541d095db11a6022c46c89cb2de6268246cc943033223624a1c9a5120a236c4d148d983ba0f9c00b8029004a007cb788a7113aa36a48e392028117005c0148025003e022c4a188ff129625240cc857d240601f422387e311ab21bcaa548d38a2e34d2446c1b112f2223440c89592d2a27ca446d1c321da22b44f389fd0b06277c426c4f72d65212e0d8884b103225645f589f290971e9c4fe482f8a3634d2416d6f112b120ae38e8d7e903310fc00b802912c25bac6a946df83ae472492643cf8ea60f3a309c31f203917de2c787531bed170e2c787350a8911fe39a847e8a1317846a744c381a639aa23fc5911b891056a498f2906ca3eea1e7c5ed0b2a37da1dcc2952bdd0e863a983418be606ac6fb42e983ae4d149d342a98b92170c2ba415b8afe4a0a004c78f0eb62d04004878f02b60e843ad8753074a0e540ac851d0a2e14443c78cb719b629e41548ce5085e10c406a85df10324e747af901d1d26213405782e907721052154c4f30f1e32dc53c8cdb19923394217843101aa11947af8e93204a4074ae880af05d21aac07a83b905523fca19dcb9f19b25b1c671433981024a3211dc0f90f9e48ea0fec5d9195905660ac95b119e5056e00486d50e0d0566a838cb682af520c12d40af829203b2004c0090f1e1d6c65b40858da24352004c3a10eb61d5c3a98679001210c4217878f0daa08cc7af901d1fe60bac35d8383060602bc8118709010a282431a86550cb23e84138826917c6537c11d814b184236341c840858ec2021481440af8c9a1bfc31a8deb13d1021632a8a110c69002615086d5074a0c6c21883cf1ebe10bc80e88d920461bfc81083a1202a36746cf86b10f1e1d6c3a983950e8603cc03483390db61b7c309866709a602bc08c813b027e3a4c71680b3005e0aa440b881b103220b43de888d109a0d0420a800902b205740ad81fd0fea1fdc3f487b70bee11fc2848085098616240f98b3e815f02bc1548817103220b44268341067610540ab815906ba07ec78881170022088c962818c815f02bc0058117068207ec415884b08290ce646a88d3105a20bc15482a500160ae419c48d98d622364469882f05520a9405a80b305723b54749813b01d90ce619c835d07f90f3e218842f0f1e100c1d0875b074a15cc1dc901d05d60f3c1818215174156f632e95bc9d0f12bc42787e71b5137ee08e8dfa9ceb3a4c73a82bb1d0d49be2328447095e552c93784d8ad9721ec265455988ca1564aa548db83ba161c22380d502e2236ab64ce1f05023e32b62c04301515afe350870aace703549765667a1ee4404051565f80fa5b62451d68924da191c45153378ea62fe2989c427035648b42e7950ea3ab1114b404dc5830615125fec19f042e37125fcc59526e12fd639a91368f5b13e43d64bf390ea133a5f3c19f1b892bfe5d294da95fb011c8ea818887070e0c3af8afd2d922fc254ac51d2cf128f643887bb0369196e97c8ebe8707196c5fe83832bb62f9cb33838325c613cc89c84a117ea2bfc5f98a3d17f24cdc54a965f01aa4c4ab33c3832bb62f9c10c8a94abb7086cae24be797ce0e0c2508bf515fe2fcc51e8bf917ef01f40b8931497cf0e0c2509139258a086c2888bf101da2fd457f8bf3147a2fdc2ef80d50b0e01f494c84451aa61cd45f383fd07de))))) (q (q (q (ReplayFast.packedGroup 6 0x350e74e8ffd059240c26a0cd4105a20b6415f8f9a9a83350473e82bb1d1d350616082d31ce11e8e885822f0a7d05663af81591a1e1e8c6574d3b8a22088a69cc579242134d60b38db29a5b343c6594d29acbe31b23cbc56f0f2e13a2692c5bb09d1297e23d8a5e9a1f05643d387a519e1342660f87a51845252e753894b1d5133ce67987a519f3323c2238caa99e733cc2238ce72a2a33ba679ccc32a2a3322631c7a516810d8e1b196432095252e25f8ea486c70d8c4a54c219832111c60749178452245c83d4bff8eae44c25f5cded1d2d2dae73a8b6b1f420afc7c84b6b85a20b147f94b5f83ca4ef2582c459272a59b248ec1c52d0a4c22430c03310c100060198000807b00f448e4a9b8b1206e2044c5db011128262eb96ce80f300f403c4a078afa49b24ffc58b2c4d27d6321961a93d710ccb2340b5858202d24f4c57d2d11279e02195de93cb1764af946c585e6318a063c0c70d89276e69c802893af350401449d1805248c24e5d64f23ed271e2c494189377179c8db49b989f2427a4d9c5db25dd027e04f946c934b1d748ca49a38bc25262121c40b048526868b58da893371d4433994e093175b9c39f48d98bb223624b7c273075d25161f89520927300fc99a492f953605c4582492b8f064d9248fd4bb05fe0e0a48ec64b289608a248bc645212902d605a88489227244c7128fdb051a3f9a489c91305020a0c72249139c5a0a14811490d9226243477e4913adc63e2a486c27b04fe408a485c6191eed242632294da920f0d947b549058136451a3d0c6f7033e10a408a87a1042a15bc97445a3831a00ac0d088f88a9b0fa419a840d03be066caea96c10b46153247fcc4f148a24c462540298052266c4e193db1a1d23f62bd85210bce11945ff48d38b2e087a425c573264120be3a38199113520ae29f83890a8118960cf890c887f147c8334415ad2e513a0f5c42103ca18942b9922c805300a441689c303d61054417843f286e26e229bc57d0bba1fd4344882b0a6d10fe4178a07121610544f385ed1a2a10fc00b801f22b624e4469933713ca27444c580a909ea020458089130a3a4b145b58e52905f281c485841513ce17b468a88d3266e20bc28e89df258a256449b89cf131259744f9482f91a6244449b89df1eb2273a20aca07121607ac4f38415133a20bc9ed89b0905f268c46989a1109620bc482484badb6212c48e482f881603e49d188890ffa251421bc1d7040110564858a0713ce256485487f9110e105448896db103224dc8e289f2882b234c4ef93a3139d022e209874b1a764ea2014c82f13fa26cc50381eb13ce005c01485950742271c10c8819031223f421b88ff0b2a0e844f38017004a234c074808b254a10fc4f28b6b082a342247fc9392cfe247a21bc5950742086447e8819086e245c49788d30bba24ac49380d5088e15e44b79298886f20642ca83a1137616541d088fd002e00a440c8189087e009421b89a511a605c407489a32856268221bc595074223f40cc874b1032179c00b8025003e234c07480a5086e275c8ee89ca886f06643a585e70a4215f490087dd086e226a47ec819120a29c447e88ff1212066446992d3120d271e4d98a0703d626dc2ca83a113ce2f9c4d6893711a6437c0cc913913be273c4e392d313e5271e2f089171377234c04549b3940e576c485c82f13f922ce04e90d2905f07ac503890b13d220bc0f589b30f4e26ea417c82f138e279c36a88b3105e273a4b4c1bd12d1242e50381eb1222276c4f486d513ce242c41649e9936e56dc49d49b3936626144f24131916e1f6409849db940e24ecb3f899a93b31664253490b921625624d4c6a12535266e0f589b6932b15cc9b949858e9e189249dc9c30f4e284220ac16f082a266a498c51d2589242e2ec81d709fe03e45af948f2dc114262ec922a886f11944e74341a0123fe41678f9683d724ec21b89c303d6279c3d4895906820f9c0ee899512160d044ca85090bba0f9c00b8029004a007c28b89311a8658ec48889df273a3722498c995126d14264988509255e24ba284c50913e524c60ee83e7121726a449884011a8a350c4c2890b064a10d442987e91b5227624cac99513e64abc4fe4995ade206644d6434193b61ea421f844112b227a42f8875b132a146c4fe8593240a37dc1a084a30bc2064403989372de23ba44b6499593fa10fc00b8441003e164c4ca851717d527a621f80170882007c4f58593132a145c4f48bea93d71e944ff49e98a3610fc2208593094624dc03987a524f23ba44fa897d0bc2438a4edc5290882166c4e98d0e9267085c0cf893292eb085c0cf921a927707ac5034933885250e2486c217287110de4e181eb13ce30844e78959121a10da48cc1072ca5243628e89df258a27acb3c8937258a27cc2ef84470a6910de503843708ca10fc2c289df095e13d42ef890d12c217842c5850902ce499c8e587e70fd606f48f1937509b21b5407989e9123223f40dc89049233177c0ee83e711f624da486c1dd07ce24446d487ed10f627cc2239680886f246421b89df19e6177c0ee83e7087e36a43f6887b0f4a5a045b5896102ce23ec284893891f701f49464437802e009407481dd07ce11942f3843f086e007c47d89db121a282425784f50bbe03546d4939d0ef61f9c4ba893b037a213c8db821909b2148c2928d2d1a4a) (ReplayFast.packedGroup 6 0x10448ed42c5858a0b1c16f9650858f39cc1638e848d4b0284352829ea39b1fa48e651f38b3a1c748f9501582921c1a788cfa11e220d9480a53058022525a977c1c525d301040c352a7834658ca94dc1df254e4d32941c4470a0235f2936c2ab070549ae3a7966ea4c306542c188d8a4bf08bc1dc876ca49f1d3c0d3879aa0470d2c38d4fb9a0460a1c7dc49a193424ea28aec19b22b948c62de8798a45711742a2420589d213ac36a80f3040a1e4290dc3552bd61c5c92b47e182e21f849004ffd81a6498243ec87d228d04c609893d49d3b074443ec1cb033e088a162cd411f563ff41628e9c8fdf03543f7887d262e36a2908d11f075947de92f843496b7595c5ad840116d9477605f9154a37b159c9e551b98b321d3c95951b78356108c9b751b3a5ea4aa43b9519b9aa6497489b4cfd843233f28cac3ef02ea49448bad0c91b6545062c3886d23c64cb42424b5f88422d7a89fc643006e113a84ac63f05164252898c58f0ae939561608121016a395419550ff8b9616f49e88602a1c71cdc8e750d5846608d418b4dcd8efa1dfc6e6454f8fce153cb3e4d2b9a560ef2869c16f2d99427e65289a6a13b05d40b78aaea09700449834ff98cf60ec2794c58f0a7e1cc43b54efd89f647926d6c173163926b60b987231e5115362b18efd2469069e2a681a7164515367fc81a70f023184377854d27ba30ec19a877d06aa0fa41fc90448a9b153437781a7135a270c4e096de935b069c7fc86ef16fe1e0463083e90eee32cc6d68c3b0f2710949354651aa8a1c0c29fc6510c9e14fa2a6c6ef1ff2069c3c0904b213a15342ec8c6116fe0fa4a2295d5135a30ea2a6d09d1ff2412c37781a7195e2dfc2de854d0f2632ca2a6c78118c205bc2a68c3b0b1226b4b60509d8dde3fe40d3878107f231841f493dd0f0231843be83551cfa30ea84dcda919a9412e0d38ab29ff3069c6064ff38026029a47fc5d91179069e0d38b0311fe28fc7f98c1b1ff2412c3ca899713321df43d48c1f22f250dc5a785d9180242a48768709115a13cc28d85f90afe303a825c1a71fe6306c3d496f5183d3fe63d492a5183d3fce0d388ff147e16f48ff81a711fe28fc3c08c0316060f9c5a78403169e2c0c54a8a9924ca476c60c48ff834e1e046018b0303ba0f9c47f8425085230045a790a90fea1fa46d48c1291ff069c58181190f02300c1f383f911fe2d3c2018f7b0446545460996c7182d23fe0d392a5183e23fc3d48c1a91ff16f490281a70f020fe458192a50b7a483454c811918060f9c3be8c0f00fa49e460c88ff17f638f27f3c05b21fd3e2e3be91789dfb193c3b94df78cba475a6e6d1b328b926de932818a935b0ffc93548ff8b1644fa423c19f0432083a2b4c403080e30b20d3c7811ed60fe47b78847034e15a42de82210f2716549334569834e211c3c087930ad20ffc47f8403080e45c461647938b3a1d3c3be87810b9617242f8823706aa4d242128d1503463bf48d581d10446052c09f93052c7d15a63c08f6b07f23dbc3c081a70f2616743a78f6b07f21dcc2ce874f0efa16f46fb82310ca615a40ab873f24ad15a63be877f0f0237342b489b71cfa26b26fbc59d0e9e1df43bf85f11f163c740e281bf1bee57d42b44f8b86c6193c3be8989130e46d4b6f4793834e1674423874f0f023dac1fc877d0b9e172c2e485bd04f23dbc82b84251fce495c327873f02ae3c747d981c5037e38f43c9827d00de3f824e3c04d04b523fe423878116de3dac1fc877d286e0d548dc8b5c834f211c3c081a711fe2dbc2008b5d0eb6596247fc3ff0f02100c2038f8b1859069e42381a70f023dac1fc87771ff223fc63f89c7084a314c8de90a8938f1e041fc8f6b20ad23fe0d3878107f23dac4238ff903ae16f43d494ef138e23fc7f98ace91ff53bc3d4877d0f021ddc2de88ff18fa339c6d68591227e313c9a4842522e123fea7787810eee23fc63d8dad286e312a47fc59729de1ea43be87810eee16f489f816720ae1094a8a88ff22de36b42ef8c6e91ff310c47f9029ad8e31227fcc78116de1df482b842506aa39f45ae4ff39596162c93349c782de271a7f3c77329c216541104fdb85ee3eeea0e83829f631964a2f4f9785f2361c1c14f91864a40727c5c75b27f9211e21487811ed60fe482b84312039069e3c08f6b07f21df458981a706aa2c2c2008335209a211c2148ae2908f1e04589833508023dac3bb81df077645d442341a78eb61e043be84251f16069a142ce2f050a40ba7c5c4250f022c4c7b583f90b9e09a4579905708062b8c0d58215020e40747bbc32514513dae1f195049dfb10941fa4ed58b3a47ca752c417233539f619a90449ceb10749b74e718416050c1114495892a4be2175c2eb0705389635d96a49bdb0b9c1c14deb8d564502294c2350a5614a46f54ddb9ae60a246ed4deb8d76493a6c6c2831b190b8e1718382915304746d7481d8d625434331881d11521b6a6e4c5c929a13716127838285e30bc41c14001898e00026cfc24507053676293852d2acd363633295e08ad701142b54d2d828e0bea0acc1591a59218623e886080af015c09080869abf0bec1c14d4f808e57b21c0c5270a5a01041c0818c9a8b00fc294852d017254da407c8110db91f3610b815081fb203c3e680fc9a870af475a42cd9a860b3474282cb1d290b3617082cd1fe9)) (q (ReplayFast.packedGroup 6 0x59744b34927ad8650dcb70874f130a54ec3be8ab902322674b368f8b233e1d3c8d18119015659b41138e0f15225bc403f8926a33f1d3ca9d877d044e1a843a791a313263dbc1fd83850dde448414c8703002e577a7c5c52f126e4fd24cec74f0a5e5a548e2919f0e3a26140c4876d2a7626747c556e381aa2b0a55ccab92d87069cad64a878a5e062c11096c3150e05d477956c382e23bca55cd6e1286e5bbc38e89852d865b8c396873315721c74b7c81fb04425bc63968f6f070a2a4449a91792bb95bbe3a7852f2a765b8c3be93f583124fd2b75d6b3151a15740ee8b6ead870f9cb368c2d0332498c637871d25a646e46345621810a1c0a107c79b0b9e083a55cc74f23462ae4b7185dd0a421a843b9855f132646d49b387770b965a14b618a17154a4f4c0ee8709158e13cc2fc962115855b0e0b896c31b115b8e4eb8910ad0b5a145674189846e0054013823103120e42b70d437254a4f6c8e1d1c315195b66246911e8a9f075c928854f11cd5b3e51f8bc514891bde37b8029236958f62ce874f0be2067cb1e963b241a16e42ba848d25455b368eb9366ad670f9c5b756ad834e4562b52c429249d5a5e1f7944aad2716fc106555583ae17740f9955522fd0fd61f38c7c874316543a781ab084e0e84aad83f4ad17293cb798a44ad130f9c5275687a4f64942b42cc7d2de6313ab37c5e309c959b61f38aa4acb30fbc5a7555987de306a8e1cb6f2de62d726c7c3ef153133662148c73a41a16fc4234c658da21a643854c2781aa47da09ac07d09fa04d22d4c5e70b1250bc27e84650fba06f42d4882e96d333acb2c966f286e4f6c3778cab184e2b2c5b4951502ee2e5463d8c650a2e1474aac8a7098cb1c2438386c90cfe065401491c308063ba43fb89ef19ba312c44e883d0e8e1fec6c7839707361c74199828123a62f74351868f198202146688cd90705309ea1b93db2a2a10a491b80ad0b7a173c2b9920523fe085453880f319a2177c06a8acb184e594c3f591e3189650bc6604c2798e6309cb368c64acdf59bc675498382de260a8d3c1990812469ab3ec3e703ba06640dd87df0fd236a466850dd84d243748fa868f0d320d1c31a82af273949061f3942f08024902b37ccab0f4a33bab36d42f11025a4ab2cd1fb19cd05de1f38c7a81b3033406c8176acaf067cb43565383ba0f9c0fa565187e20e0ab23c7d5293d590e10385d090b3086c42c563384f63efab13c7e510e112ce25986c6ac371b3c8e05485a90a0be2b06c1a103a558260428706a2db14548b651b38b2a46caafac6d10d2e1c2aaf9c00f2d092fce06a85df095e4c945f955ef89f226ea5b4c1d703ba2da2af0d5152d8e3372aefc26d010956de4f789f30a0213dc660824119b95566aac8cc0aaf31db43a6873eaacf1a843845559960233729cfc1df0ef610441024dcd81f2119427e939e8de73734379553d83de492409b55378be6329468a967a842751349b6821290fb028443e552198964d345ca5507807e0292a82d1a3198153de3bd8cee92db069c9b3424b8496025c14b496b92d625b447654dbacc60eaaa68c3ef1831533636a912ca96313c4014549987ee0aac8785497a3be15d2a49d4cd21e151b68ef91a2a8bf034c0f751fb99d61ea4655484b909647ea8dec781237946ce35091b2a37b07942f98421264246f485b44df842e137a9a7c59525294ce6a6c934f2181151e4158546874b0e8c1d2911e9057442c41547a3a9064ce2318c0c70ba1151ea4187a32426151a30fc61f0c62466a923c5970432067c0e6498380fa491c09b4981936a25541f389c09207240c4c085071305512e6d68c0ca88f17cc1ab83532b3a1c64b45543984f63f825d1d41d05ee2e8aa15c04904b5427628a96089b5b2c0c1f38c0294fb42746d68a7ca843107437894648c1b2f1c3068be4a08f1e9c6114ca7ab82329a7dacf231f6a0d9482350358d42056226fc1090a2a13b446485cd09bd409674285a49faf3f5c13d827d1c513ebe2df83dc9d033a047d782cf05a23ae27d7d4b120693a067e38faf05aa3a027d5cefb06de3eba1a0c341204a0b0c7d55025a04a3efaa0dc1491e915066007801901dd4fde02c8665288d38a671782c31c5118ee31d87611fcd4f462af85610cf94f2e01996ac9ce7110c7394ffb9ff63a6c164902e9d2f40ac74b82c91fed4ef615f82d520154e769838316a04b0d0415e8fa69f57402415d902c9f373e6c7d582c3059e3d5a7d5cf43057a3d027cdcf491eb63aa615d8f609c47110422184e90051361e1c182cb9b0e388c16582bd05ae3e6a165cfab05963e3a711cd8728420b7471142cd859a0e0a749d39d204a3a4c16b8ea8a04b0b8416a9024a73b407475082d920bd4a06220844300521454a044845877a4a0442253718dd61a34384536b860a0a629b2c5db1a714d160a4932da60e1c1a993c5892ab14c5e383866d0e153f5e7eb8fd905763f727ebc2cf05863f5a739c4411ce600a2983c6f100523442808c1d7032a5bbcb41500d93d24604a1850018bce4fda748c50111b13a3e8008e8f1d720afc8084e8f85aa0af47484d43829e0c2c38342cd859a4c1c74782bf1a853a3e983900d05aa3a3a983c2d705b20b047444e858042004c0774e738a2a13aa6a0c01b001e0632255c3a7135d0b7e9b684aa858b3504162425d80862bc412e876c858f) (q (ReplayFast.packedGroup 6 0x3542bc84470a064e845648ac6959b290c1548ad4959314444c74a9395262b1450c80d50bba14bc55f8acd015615e4281807f25322b242888e42948745fc52184a1233a4cdc0b895db27e21c744f488990f761fc4921927b07de2eb40f780d514c549ee5d4965d181d490e5e8818f14d12eb6b2e965f1471290e0b8917f2bb61774521871d24c627a444a886f18861284522857d1b7e30fc96584470a064bfa521c3b322fe0aa42508cd30732290c1f7815d1801290eaed84a108734bd4519439986ba4bd40ae8c43187e59745d7415d8bd215f4290926303324d0c3a5840916ae1f743ef91e3113610e4323883911d61a24aec839902ba0e5a519c1712486310c51980d503de1fac8f188931b66063c5d64a33948659745194a3b82e228ec0f787eb112636cc61f4a3b81b628ea921d343081210ec8f18bd114d221544a14cd3aa623152532ca4729b62992433c3e724f6334a335c69f0b32271221dc57d02e217a42ee852124c606649a1874b0812536c5ab87dd0fbe1eec43384390c8e113441c88eb0fd20e5caec839903e6490c387805d0cd6076c0ec8791001a228436b843aa2ff0aa4a0794cd0f4e0aa4a0794cd07ea5a145678c7d0ea605c42be81dd22fe1c748a68cc324fe4bd45ef54cda99a320c56a8cf518aa07741f387530aba468c38e95b325ea49fc5f254cd872a5334b42c7a72d09533664196f315a9503e154940f03ca5744b5b540f8a5e503c0c582a92dde1d2c20487a72ab22b3c0b8819926861f743ef883911d61fa420e95d924863cac12f8791299a0ff2b77c5dd15aa24bc2be819926862d5c3ef91e30fd222c467a8c230bf20fbc0f784c119b5503e154940ead6f5b8462a540f98ea467491a871d281e5adcb70c7a7189d5ade93196778f4e2b3aa07cc75246a1c748ce8ad524c63152908ca91063e0e0a6bfc2ab07ee093c17c4d63a3e6153a60ec19f0be6167410b8d6324220784a074b9b983a35fc5cd566187de0e0caef83230fd2214cb11415d8cd60572b11c4090869585e0ee92851b522b12602c3e707de3012b05d513085e075c2ee81f30fd6478c2be924c9483290451884030a9d492e5208a47178a28c2628cc1d17362f146285207833e0d1621183ab075e0d1413888dea3e3068404681d29d4b16540cf821919fa48349ab9661008216fc9b6820c96c719fc8f841f183361d2c20581d7048a3f6c06581f102ce481c1c5489f8bba14bc06a8c2109951de61228b6324960e2a357c1a31d490576387857d0bd2177429088a30e4e1de446e879110521abc19f815d113d577eb28945f07053b2e0f2841d1d9554de08a9656925f05d44975211833e16743a99537235658c44ba852d02c64842ae8c4232c4535fe0eb857d07de35fa8bed17d1b6543ae3a585e92752066c875553199b62b5466494db83324b4a8b5c7530346536a63ac1e5083a48b2636c6a32a0525160d3923689bb31d4b638c6c855350dc154446983ae42a48b5894485530aa423493db233d11a61548c5308d20aa4a9884dd14ea2e74aa4c94119ad137666c84dcaa6311a454a84dca51f15e4a98519f87ce31fa743c5e71d0d460e10c928e88d3467c154918318a62e740eb90a90336101c8768c9b115a496453a857719ae59944268cc508d23382a14c31f08694fd68eb953aa74f15842b99670a723552489652778a0a035468f52598a0a335a8cfc2a919e1460e26e82a919e2460c3d08029085224cc50186ef0de61b4438187070d2e147a8c1c4dd0f4224cc154838307e24f6c53a8ce118fe034c27f81dd1a3d366623284f51b3104c60398130a16f05fcb3b4f8b8afa307c5ce83ef03ae35fe3c591c724a11376a1b8d7e826b137492c81349aff0aa46bf8ad09b0f119427e95d09aff0aa49ed8d5d98a65bcc63f4c359ebe10c47b84bf3844e23325abc5dd2402460c5034b438eb6109c61a420f8ac2158c1074ab9844e212a4edc421216d27363cf879d0ae6582a4cec4290635259e99084210ae64c2a2ffc42103ca0f7a29bc71d28521faa154c5370bfe0aa24b2c4f917e5258e01f961701d124a631e8fe68bff17fcb6147c19c7a417c82c905b0f823b6a2ffc5ff00522a543a788ed29c2008c00a8231046a258c49442a9855214da4adc2f928560bf2154c2a92d85249e00d819d2749240617c938505f90aa616282a90e9e495c2ce95c329c2468c0fd953b0b96240447689ab0336249a496c2232721249e3a7859d2b86495ca7091a3055207eca9d85cb120223b4377879f07fe4e9c87688ad13f22734b3289dc9203110400b802913ae276c37682230dfe4ff42789391060e0e1c1c484df85f2361a162c5f1194a345447642a9ab861d3c8d1898505522d1c162897711d90b1600f801713ae24044b28223014e01fc70742a98b3a4c7c3a791a329c2570c44688ed003a008c00a8231046a260415484730dda137c9b3879f014e172c9ab820b09da03a437f82c485532234476823504620054011819f0e9e538492b859d0be215d415493670df224a410b8926925303a4162c2c51abd249e93b8d5c8a6f249c29b96c2924b2d0c5ab965d16b114de2ca874f125207ec93385bd0f360ffc4928537286124a64ad89258bfe00a42ca84a11afe4a7494a871d0cfe24b449480891249258e37f86f92d6e4bca4add2a50bfe00a42ca874f09422fe494a896312b6) (ReplayFast.packedGroup 6 0x16742ee8cf518aa15dc20390a903361fd487688d90fd21a244288a3b17ca299421987f50d1233d42bb85dd1ebe088c66d8501289233240b3869f0d3622ca532ca11141a07d4a1480cb14ca0e0a51dd37325ea15cc38e95ff147529961fb82ab05fa1b3c49794f49487265451dc59d2ce2088c8d8497d971a12845c384470af25b6c51885030b3a4c7c4be897b0d424bd4951871d23824e845c98511261924be3a8874d0109249649283990bba24bc51d840b148659b4532875315121654250933724ce4c7c56287730ede16ec28e867f0e3a153c54c8aa5126e24d455e8ac3238234e4044888f158e43b43718a871bb12a26492892f1476290cb3b4a65873224944978a3b14860aa4297842b2d0a128453293952b2e1162532c40b157a2b0c22390649487102c2ee81710f4e5a548e29607201a30b49f983f4947724bc49282a915aa5a54641492f85520e645d0892f1352128453249a98f4e2e62497c399124a26a4b75492587320aa451d87a705520e644978a3b0bba24943a98a430b2a1284933931f0ee61dbc2dd867f0e3a29940eb840b201a24dc55e8935158634e48ca8089111e2a6456390ed2382144421b86e3150f03cc2764a65951a2e145a3965d1715290e5cc840b2a262b3a492c2a9073224bc51d83b30a42290c2ca84a124ce16ec492840b2a262a7c55e857921d6118c2328ac70a225022492c925151a0f3c5c54925924a2a22521cac906ba2a1a51dcba115aa28660b8960a925f0aa41cc8a19125e1e9c1548399143224bc5ac82a90732286451d892f8232087c297892f14ca290c67a4a1987320aa450c87a70bea0884297892f9526062c4978ef295272a4c5cd8ad52a262e823bcc3f70ef12e6e1a187530d420ffc9638772952717d497a8ad52df65ada50cc399055228645498b598d420ecc2978b59215a105c9e195bd23e92d663508993073214bc543859525ea2fe493393eb263e1d34014873f2332197432a85fd05321c0c1878c34950f2a1c5648acd978a313a549c2a90732286451dc35d0d420ecc1cc94a513262b242ca84a125ea4fac98f871d0e661cb4014930723321c0c28e80851526594493196f914762d62564cc4f02ba2b3a50cca19159a4cdc5644acd97362b52564c6a113263144925859525ea2fe49f5851d263e1d34014919894cb4cdc67a4a198d4252944c992f50e661cb4983870919ea128428e8a1914ca29aa445c0d51c69211e35092148ceb10242028c288873447c08a90aa873b4c1c221867500510e661cc839d043210e45f383f92d2e3dba21cc19f043248342df820d108e4d1caed859d19fa4d5c02f94c51b0a4bd41c38f6f2ca20c1c97e439d87320aa41ce843911162b243d385771846320c0ba81dd27f2336a564c88b0f4e308c53c8175042e041c5f48acd19b5222eb4b819f19ea31f460d81dd0ef61014b6a9251189e1f9c3a9884111160ccc8f4443988720e741cc87a707ea31f44fe89f92cf629cc20281dd0bba2b245ef832523ee035466a4ac993f227f4350937325ea1d3438e873325524c1c27987030d92485466a967319852afe1928a328b670c949248a3288730e641ce82a90872320c1f381dd141a167450880ff14f249dc66d4439855233d21cec3990a5e0e748ce841922d50e7621c839905520e7455f87a714e6556462784090e96306c0ba819f0b3a17cc2978be72cae10740888ac917be0c94b11968710a2214c2d988eb0fd21e44aef86d5225a369c6a54ac98d424dcc97a8f230e9a071439f865d053d2afe67a8a79157e2f9419296572a6e03cc672923f19b52afe3508c2307de05d42bb859d0bba595ca9b80f319ca13fc2fc8d891afa22b4457871d088a06f43f4877124a242842d894cb19910e7621c839905522b24a9b80290b3a2afc1ce87a717590e76b2b8111083a0d240cf85f307ee546c1558ecb2aa20d2c2e4936d1a9605fc1278d7f073a4e725d6c41d14e6313cac58409203d2b26a9b8ac8959b4a0c6644ac999ea2b24b2b80f314f2336c6728be5064a48fa564c029157f0d240f2819f0b3a1a8485b89931ce910ee66d87a719a910e65fe8398879f5bcc21d83ef02b90e668bf95db05520f3c1cc84390942576c55f93370b2a2b163a9876f0ee61c7433f8a1715862af4b688a90957f12845498ac32cda177450b8a9f15222a9406a8409064a2a9e0ee91f695272b248ba4439acda576c21c8aa69467140c03f949e88732864b0b87eb1126128456285dd157e2a4c4d48d38873316541cc933709421d4c94989e911321fc49428c6f18d259745db439989420aa45218acd0e3a0e64b4b843887330e6497a83e714652b3693189e911321fc49428c2c9487128466943cfa2fe576c2ca85f314862b343a981ab233a10641e79227266e2eb428b92050d3e16e43b592b72ab61c248cc8311069e0ec25d6cd8f24862b0a566ca4322fe576c5668bad1b1e2b0c8ba84a12487285c55e8a9115320354281832500fe05d4a9e51759586363c29786a122ea145c50b8a9f153203543a5840902ea59840f787e70fda1c2c38495f511d621ec36486d528061e4456384f9204d45d65618d8f142e2af454c80d502ea38d68ba81ee975b1284aed8ac9158602ac2ee8a17157a2a4406a8579088e140c192807f25322b1c2888e349593165435092f50e3a1ccc3b9931f13262b0c50b8937157a)))) (q (q (ReplayFast.packedGroup 6 0x53c2492cb9d2716314a44fd36902f2026ca9495f71bbe054c3e9c02928b51a6e69a92468b5f179c9c0454f8706034c53a4537880a102c5b6443783ae07745b6415dade605721ccc59b29d908161548d0f01170e64492869b011614dcb6d87d303ae102c10283ef0a9e494438e87e71daa43b421b80f307de075c92887e7037a43b45e296cf188655dc8ca8c49217230fa102c7d32db61674297820518021d4c99b8ac923462c14b4b83f9182628fc5d48c21064a40aa102c40b2db61d2c854819b182628fc25087f510ee1fdc0eb85e90a42303c2bc850328f61edc44f8c1708c616bc256851104091f4e5a783ef02ea5b6c5c58a2f01aa38d42508b848a6f1a6c1cc8925011626a43d3840b2ab214dc6b18c1a8a6f2b3460d44bd8ea616743508d330ee21c549a491ab2dda4a5a247c1a30ea610b620b83aa83e3027428d84a881171a6c2f4892507320aa40f8842d2db6128429b81d70116068c99b8ed524e61c7433f87d312860f9c3bd955502ce451c039848f14d212f4531448fadb63b5439687330b3a040468a8ca50ea653d40d1931f064a4c1c4e78085055e1c1c2e38511091d273e1c183fb01da034c74a4943949e31a4b688c6e8fa7177451c8bb717a22f3406a8d392192594a045c2a90732249434d81f1085a14dc0eb84a12db61774297842b011616cc1f387d313ba1db438e9395139e250a4eec40b0a5e1a5422c89cf148a30fc1928447206d273e20581d7134254ac83247d39886290453445b3985a293c6348c6f21520c9403f85032c8e1fe2045c2a90732249434d81f1085a14dc0eb96db011628e45d78bb717a20f9c4d0408b83ae167498f84a12db617743508bf925ea1d3438e87330b660f9c3bd87d30116250e5228c3f1b52432469c408b83ae252404589a107061b5448789112c411f4e62189dd13be2524045863507061b5436787028b6717746168c6918de42a48c08d388a6f1284b6d8537266e3b54939871d0cfe2d1c5c58a2f2da22e1229bc5dd16a614dc5b78b8b145e07741f38325184d14de25085dd16de2d1c5c58a2f170a07741f392f51b5215e42238536885b07c4492869b0b6610b43d3875303ae068c2f483f518fa1dec76a927323461c7433f8cc32aaa059c8a38073097a33522d9c1f10d360e64154842d16a610acb5b90a903361fdc3d3883d07ea31f43bd929b01160a8493e95d8885b0e644d4869a83e3249434d839903e210b4357859d263e1284b6d85b307c259444598943148a30fc6218baf0af2140c223807f064a1eb4a4f8c490fa621b495693ea9287102c25085dd0e9642a40cd87f50fee1fe443b8689107a221c3ea89431482035417481672166294419283971466136c19989cf197e0e3c28886f10e5a5822528cbcd0a06111c9d184cd15122f62520d0a903361d2c2908cbb0af243aca3d8463199a25f628886f11a4a4bca4a1ca6314d234d44be45b383ae1284b6d88b31286291461f8c430b662eba4a1c40b0bba1d2c854819b22de25243fa87f721da059c1c18689107a21441fb897d1282250c5e8497d94c629a48c58d389293075c85484690fea2524534442d89425b6c2ee852f145e2e2c5c280d50af2111c5c596db145e12845c2850311662d1c03f92991722144472192f920d907c649286af0d360e6449289a90bba25f452087a70446313c53981f117be0c947af41f1a1521fdc41e87f50fd259441f086a1048a10b414c830103e1290649283990d3625f4b2883e113520d243d3840b13f227f462790a903361fdc3fc883d110e5764155825f19aa290418c86d50dca1bac37891c119be4dd43b6869f19852906081945b1bde093ca99497d935217743d3840b03ae16744fc89fd189e1d2c854819b22de1fd43fb90ed02ce1fa441e885103ea032c98f8a4317be50a41cb838306660fdc1c7961b2b41239e49787052b42051c0a493588d3724941cc82a90d3625f46028a8d11ce5b6c25093371daa49cc38e867f14a207745208b510806153c6088bab2da230525a8cb51171a46545c348e791ce2a324bec92505520e6434d859d175a2d64b6d84a112fa2f4c0d193371daa49cc38e867f14a255540b381d100e6332466d964114f112f62ee8521088e34e4981888f1132213c3f884bd03e929465dc8c6b18e25b445284bd3975a2e6e62a8cdb16e3250453c4a6b94d6250c5e9497d89425b6c34d8b71171a28c45c381dd01aa36a44be87ed16921f5455f4b5985520e64492869b175a16742ee8b5917361d4c0d18cf51daa49cc8d18c8319921c7433f955502ce07440398cdb088e14049814bad87ce320a5cdc69b16a610ac2ee8cf50aee24ecb5b8c83141a42a40cd916f0fea43b446c81670fd221444568a432ca62f94a14838319b61314b329069199224bc8d14b5985520e645d04ac587860f241d54a8d951a2e8234dc52f0d362b14564c41722d5239e5d081d719ea308c2bb83ef23e6239a562c6af0d352a4e37f891e8d372e8434d8a8d98aa2f14611469b9742177434d96db0942315466d8a79199242a406a8503088e1fd443b90c1099a3394544c6c914cb1444afe4a4783ae2ec46228a47188216ce2d98da89477477ca7a48b38b3a2fe42b990b725ea1ccc3a685670d424c7cb6d810113264fac98380290e121c0c8e086cf0d760e0c73485fd223207a49c1809107124f0234dcba103ae) (ReplayFast.packedGroup 6 0x4449b691010d660fe47bd8e11080a292c5da8aa28d67163c39a92288ceb0fd41ca840914e619d439a8c7d25ea07745ef8325086a214c3f4909a8ceb19d456742a9832e003408487a70c8e0aa4359909f189e1c9ea9b80290b1e1d4c0cf841907560d341d785270be615d491381e52a6e46dc2a6911f01324d8a359c66713fa27e453995592a6e595c66f80f30a9a1accb1188570faa48ec66a46b393fa27e41928bdf26e621f435092f50a3e4aa2333c19f087d126e0f2841d2caa39d2154c789044e465cb5b8227081210747b841978552042424d858f032e2eb433386b30e4a0fe4b5b8a7923423e445f24725a9725ada359c667033e0aa424d8197175a0e5421f8c8318460fe419ac3352436411221fc735087d199e33385d90552126c0cb8bad0b1e04243598a792d6e2b548d0964b1906308c5f281dd21a51ace33382a90936065c0848a7915aa320ca228c230e6a4bd466d8a0917c9199e154849b032e33d2102c6a12bad065e08481970e9e199c5f99167034e4d9c37680290409199e0cf86672d49065e8b38197034e593401446678b1e1cd40c194b708fd1736a5a87708937003422bd2a519dd10fe0c1847f228e52d43b642a9801a0424154849b2cfe115c2e6866709d65adc21f92268ccf59fc11391972d6d126e0068109055259fc2e68457093613ac333843f81e6283449d8505083a54dc2a68ce5247e10c41928be510fa10fa333d6570937177cb3f858f09d60354282866701e62b540cc92bb1412458424d88ad115e2f9403995b3037a21dc350948b26723392333c2271b8d1736b3f8cda8a9b05ec0c0936c89d759fc53c4457acfe33d221ec4570a890aa6b3f84ea8213576c084800d087a191c2a687890be60aa4b3b819f042e46a42e684672d6d173610b969707f20e5448c85bf0b9a0784a238f6d0f4e31f419a8c1a8553191c15496768a9b1e9c5fe8ace887b0034084854d087a1e9c1fa443d8f4e06c43238667087a19d63c496b718fa20ec60d46678c8e592c32389fd0e6a1e2497a8bdf18fa1decb5b81990e9627e433a858f0be6041c33386d50dca1e4447788f523c620f442d95d9086a0a040dd81b50b0e059c66185450d3e11548f046678e6a4bd45ef8c7d03ba06644fc858f2466149c333874d0d66021438387030a361a5495a91df0b7616f4a2b46b387060fec309466797be48cc3b58d610d3e0c6466182a10b0e0204422454d82121e9c00681092bc6191c4fe81b113f21532323c78903fb57046734109abb64a9400689e509d6042467a893b141a336c641866715aa160c323904703fa511486384f70a025adc0c88ce52b661d4c6b5464795aa283449d858f2c961cd4b5b92f517ca14dc32395b28ccf067c10b93888c8f1a7c28d95030e121dac6c8874d1a2104265fe8cf519b6163c29385f315aa160c32387530356489c2ba80f30212118c672896925c1191e67a8a0d127615362c78107083a31d42b981a90c8e48d43b9854d0e56238489246478b1e1a843b5872b0e62344485e831b25161c0a2a7c69f2a0624bc3b545378a024792275d5c119d1119e6528d1511f110f60d587530b1e041c21195d1215616fca3990fb07550f3e0bd8de6840b163c92987310409065e2c792530e62065a154c19f042e060c8d842a789d600a2116cf5b1e923aa41c14205834e4d9c2c792530e5646d44cb89b5126a51144d54197834e4d9c2c792530e5627e48da4193846608d418a415d83561d4c1a240b787de308a045c5dd22f9003604580b702ba294429b85e9086e08140068a950bba14848cf8b9d14ea31fc66b877b2d8e36a467087e70a2243b44278201095a561205bc205001a58ec288808b02ba467c54a82a90bba148467b8a7518fe335c67081dd0ef63a1a006c15d040a022c32380b7086e087c1e793470a9e003450a8abb158203549d540b78cce153a006c3ef02ea057404585dd0afa1c9c0ee877b080a4a1486393ef0a6a528493c88670fce155c0cb8193087a1c943908033108223ac11683bd0f221acc05b88a10f6a003436c881b08ce0a9c8ca832314c11c9e5268d2918cd199e297835d03160fbc0ba8a5102ba022c63f8ad107f210146ae84231e55153e528815d011631fc5688a01140a153a323c08b0c8e08142aa808b1739191e50c8ad08a9f5bcc2a745558a3a041c8ff821b0b7e18242b1820c8a9f4fbc202877b03ba0f9c94287e710820ef4359855d07761c3c3f5889311d617742be85350c8e17a439388a311ba1d2441487912c26199c0c99648879f022c1548c8115a65a545cf415d840a0f3c54a916902ba0fbc0458b9d14ea335c0eb91952d8e33145448ce0879f05741ae83ef02ea2944102808b15a23e2c42c8a7519ae0f3c06a8c5303de532491387e70fd6338407981bd23c653642aa920082bb08140ae8597152a45a4528808b183e2e7453a8cd70816153c1f096512a3e0aac629874b2152066c3fb84db107a3384aec83970a221bc412f83330c020c642de85bf2a81153e528808b040a45a45ce840b03ae335c54a8a75128236a4b638c530fce33841a1841721da1444378922313ba08020aeca51040a022c60f8ad1139e05c450c815d2a3e529449296510a9e2f84b6b8a7495131bc42854a5181160aa467b4a418af213d493749df8812101461549dd81e613ba4e7c08b15a2057462949438a06)) (q (ReplayFast.packedGroup 6 0x1d4419e87310ece199a19ec0b70d8e1db43a68751016e075c2c786950d3e0cf4506930712765adc86c8635257a2f9415a859f063e24bc1c146c78ae61764482816722de5ada309c0750212002c21c84570b860d6405b86130ceb0fe42158b5320ad199e05b81d7067a24ecb5b92bd17ca283418f93072c420e0a19ec3ff080e26bc19e46138c2a153c8b1872b29c212ae05b81d70d161a7c2558a0d260e17dcb5b95b303364af45f2857f063e23641c184f32c110cf698385f7087e18d486c83fd056a0cf2255c3ff080e184c25589b11a21184e1ff8407087e2ec41fe861317d918562c7852701361a8414f95f7053a153c3b8826b04da1cac98385f721b218d415a8615048e02140418705297e1b1c28d84b7124e00aa30ac3fd22263ebc57d45f78052145471145c386b233d20abc2ab0b1e153ca70931f24ae436439593070c6a0214a7e86c70b76055a273c3af0756587c13983f9069e139a2cfc6c70b764aac8e744858346105c1d783ab04e6121225ec75311c612f22a8c0290bde17da242c1a3069a0d3c24284e68a9f163c39895b489cf4c1c6864485827e516c0c081d088af01d4084835917321e9c03a8ba0887f0aac9c8443986b210e421f87a7087e02dc56a8583208e05bca9f84b0887f33d456783b1881655641d8443986b20b121ddc4f525f50ec660d89e52ba90b161628b9880170424b2581090552002a0f8c09d0d3e4d8c0f842a98e6a0aa2005c1090e6a01d41ac858f00160ec43d396b725ea2f9456a819b2152160c3fb90ed23c622b40dd80730102336cad9884d0d3e501467243b186b20b12005c07502120d645cc93c904421cd41ae800d2d6e066c85487f7107a0ec41f383f107ea59442198cf505563da47ab874b072e1c3c39488dd220a20a4151800b067d0ec61ac8b992d6e42a487688510fee20f48f1873525ea066c9e4858f086a33d456789fd13f22f7caec831f05020e0c0dd85870a9e330a1acd1672d850cf61ea943d07b50ce61f795d4858b1e9c5d042a9a46a10fa0cbc6f7271d0426006810919ce5b0cae0410980ea00340848ce7032e0b14ae0419799ce33440cb81090ea62e5463d8acb080649842809504832f04248ad81fc8213042467385d919a231ecae089f32a4227bc87688ed115a2b2cadb92ba82bb470497a4109930a07f203ac1970212003403a8219227258f453882a902ee08644f989ef18f633bc0ee94f70bd2437c8f78cd11d4a174c66e8da907f212bc3f88d5b0b6901d60068109032e0aa403a88190bc2149c2ca85f3240a0e5419e815d06b20ce41d8966d154a2a7c56181dd1b5253cc3f38a99108247f21d8c15d0b2a0e542f0920507620f9cb4b8c6f18d231dc39a85df01aa01f42c38d53088a4a621d8c35902ba0ce42f092f309e616541ca920507620774a7983f909d620ec0cc8c0f182601f42c3885e876317a46168c6f18d231dc3a580d50b0e11942cf88f10e6a300a19cc5e1240a2eb46418ad518aa336c66481dd033201f42c394f307f2217a0aec595072a17849028359103217cc53c9689149e285c53181dd080a0ce43a993370846057451c83a107f2391a19cca690bbe17849028a63142e121439a913725ea059c19c8a388743149cb3343598bc2481440c85950e9e459c79481a724a655b439593de867b1d4c0d5842302ba3ca488f919b07621cac89d835900261d020aec7530356108caad873502ba061489b4075801a04240cb82a914e231ec565817700ea0fe40c58c1902de0cf4625883b08ad0cf61d0842319de1014795407598f607744f889ed02ee16541ae92a519a20e5467794f70bbe03546d48cdd080a1f9c3f684af09f221040de95ef0b5e21ec26584cf07761b5c36c85490aa2148c29286430c2a53643d980f5067a01d4b3e43958a2204549f394e685530e542f0920d072a0aa4a7988190bc2149c0f285950be6107497992050a2255b42e187530356489c79490e10222466c27384388b8753cc2f092052ada4bcc288841d1032013c3958731260e12142e19651070603b41fe80d31d6e1e3c75645c38e621cac98385e125e6144490290df083a149c0f285950be60aac18b831b00d2082421cc453087113ae6008c431b7e0fbc243c16f24e912162f48a17148a28fc5378a630e965ac221cc4390e05114e2f092f30a2248143b3868b08e6438221cd11923be1b4c88f912c872b45a45388cd101aa2b2c1ca8c4b233a4cdca688c1917ba05bcb6b439585522b2c5388cd101aa10240cc839529a230640b781ef0fce1fac3f481bd23c6214c6d08f73036a10d42a58cc100e60484a6c869f214e33721cac2a908121d2c5658cd1072a12846604395833229c4281807d24061f743f188390faa0e5ca4f833306460e0c20e951a855345a4b3f8ad505524b1427984eb0bc259fc902851119b653cc66485df18460fbc0b780cf80fa49d42c3807d13c627846678465036a4a343ee87df0fc616c40ed81d9037a1fa443792fb03de121424380f7019e18f4229433599b6332467285df01aa01f42c39298855359fc6774197832e1e9c154800d0212065c323858f0a4e17cc2e1819f066a0e54b70875308460eac1d78ed5234610e487d43958f121c9219ac5c307ea0e5433383f918fa0cd460d46678cce170e1fa858f044e19d42e196e10ea606ac2118b4b1b7651348af91ad2ab6) (q (ReplayFast.packedGroup 6 0x429205bc25f054242ba03ac74f0a9e1cd439584388017003403a800b0bda16541ac96db02ee149c2f092c505524814288804f016e1d4c8d081a324e65b641d68547263e114c1d78927001e006487d80e907a60f047ed40b7a58a144427985e1240a0aa405b83b1035e055c0eb845707de304c6008c1722ba303a22bc40b03ae115c4d0902888af310c5e883252579055e027840b03ae1cc439592c50a2200a427985e1240a0aa4b6d8a6f02ae28fc534890f14c628e42578465033642a43a583ef257a485c68887f70ff20c7c2d9883d110e0e0c1cd942509b10ec605b92c509e6178490282a92db659645178b8b035e2d742048b85168e01fc19287d6816f0ec40d785e1240a0aa4b6d96c3016e291c20390a921da21445b88a6a835f4dcc350804f0e621cac96285110052178490282a922721654a6a8993035e25821d8c2a92cb20ec221cc74f034e4f7a1d8d2c50a2213cc2f0920505525b6c1d896c3171a28c45c38b931692035403f8325146654f43e8816710ee47544b043b1a58a144401485e1240a0aa489c85952b861a849b992f512f61e8c3a68731268206be68881c50e060a7c4978afa82ef0d64b6d859514e206bc8d084a1172a0ec4a6886af02ed0ec60eb8cd11b521fb43ea8bdd157e33020d7c1af06b22e541d894d102ee22cc21c43b1adb60ec45384439adb629c46688c4b17ba42a419287f909421f545198cc08763075c66889a1189506be1ac96db14e2334421c83b1172e06bcb614439a9a227bc67789f311d90ec64a096c7189a545462343598b2a49941ac91a108722e5420584a115962f746608195216a50c21acc59524ce16f4ad685bf0b7649940138cd108722e540eb95b908ae0d644f78c4b159627cc85489a12baa1fd45388c190fd21474399872d2a9e34441d8838288af0f84b288177189654d415590a90e96557c1ee43598b2a48ccadc81d70bd233444f78c4b159627cca9a90a90e962684aea87f50fee43b43fe8a7118321fa48f1883d10a245b497a954f03ea0e6c21a8cdd17ba0e0c0658281095e0d640dd8c7b0a9253dc2da44398b2a499c2de95ad24ca33ba1d8c7090e0e1a2c04243598d3a0fdc15595a121b60d2c042433d9256105c19cc9a503ab43640ea863482af1784b018a4482031784b0140278bbe3342005c075001a002c11180270ea6040419c81570a4e163ca1b833d08ae0d648d592b9030246848d180a71ab243da1acc1d70b1e17643d3904715aa468405b90d317c90cf619c94370589055e0ab833982021d4c1118ce70a4e163c5cc943719ea0ec456791ab257246846ac90e92d350406080964b02ad0b163d38a7882af50dcae04101ac96339a013c00b00ea003401382c50672176408083ef29a226644cb8a3f180242a487688ad117a303c823874f12da055c8dc41018672176416281d702025b0c3d396b714f2101c8b792bd02ce0c945218be486730b14aac96c32d6e29cc174c94119a9040608082c5067a17643d382e918aa02dc8238ad5080e5752174d24f05d20ffc4cb833912690cf6539833d2d6e269c174433daab2101c85487f50fee43b43f491e310a22b3c60d843502de07bc09381b485d3163c2f8874f12da494cb748156858b04045cc858f0f4e2e8441689770e9e25b492981578a9e5ae2080d4d108722e52013c0750016088c006802702ae29c41628ce70f4e0402162c359172906be4b58b96804f009c0d78789058a191c2c787350f4e54d40eb840b03fe1fdc41e965107c20fd45398c4f0e960e5c1998cd505d2059c8e785bd0f9506be013833d2a6a04048b38ad518aa33d453c8583080e23642828cda820333bc4c28176804f009c08084390f4e1cd4205878914e65adc97a90a90fe62f7a080c9a9004f0cf421c84850bb22e6c39a858f0a4e04043a796e90a9e48cc9fa801d004e06bc4e886ed26ce58742de83ff239e059c472916f123512168b38cf4887329c41acccd11282312a19ecb9517421cd42c781010e9e5ba42a7923312ee4fd20abc59d0e6a060c23f81cb1bc61732084c40722e5002e03a8109001610e40ab83590f4e55643a9854f03461544652858f097a0cf41fc8ed5263e12145ef435986b202dc3a984390a9e068c2a88ca50b1e12f419e83f91daa4c7c5f284858e5618d480e831f090a0e0a19ec4170679121604282af12010cf60d183ab090a0d34a5e945b09cd055e22b80750212002c21c85c302ae0cf42b9969d0ea2378c9ac808d04ee1e9c7af8f5317be09ec92f8f4682af10e41ac86150956184c3d381d71ede27f462789f907f20ff4854815713ca47343fa44ab86b202dc30a854f19ea3dbca70925707f21cac25546158c2a0fe4215961e8b87115c03a8109001610e41ac833d0b86184c33387a70816075c5ef8c1b13fa313c4fc9217257a066c8548c7d063e1fdc1c1883d055624bcaec825f0cea244c0a5870a8ceb1d343a8858f0ece1a5434f8635260e43642cf46678e9a15cc04d86a1053e264c48281670cce0f841f796972ca226641248d1111cd199eb5b89e522dd170e22b833d081601d4084800b08720d642e183f92d2e10ac82b45c38b86184e1f790472ab1170e3d386150a9e102c0eb858f13fa27e46278bdf257a4c7c92b831f0e560e0c6888157010a405219ec1090b86184c03a810906b2002c05b8457087219d405b86c70e9a) (ReplayFast.packedGroup 6 0x2584b148741067a111494b801500260ffc8da833b06b60ef41e983e107150f4e1d88b9117162dbcb4085df01aa077443f87f103e90ef60068a2f148a29a45378a63149e5a242f581d70e8e42a40cd85df08ca16143fa87f70ff225243db87e91086227444385ab2ca60ef43b284d7019a207219dd143271d058609b833b24c904de962851d255e545400681a7026e08640b093db2d2e0fe4a9d875506aa0f4c10a83b1169e39f45b743d3aaea28ba1d8c00d042a1d1c4a090a903363334b5d8cba842b2d748148c4282c34abca8a858b0bc217b4293915b13a6507c3738473001e00649a081610d7d04de962851d255e54542c585e1001a1d7c9328137042a5a5c1fc947707620f4c20d904b17f6546471e8ea101aa049c5618cbb248231ba20dc9611346442c7508f1d01aa304a1e9c4eb153d0ec65228a3f1cfa293a19ed51500524abc2c585e121c61d0400a86f28677545401483d286731e9400642a1985a42a45b741378a4e17b42f0813703ca1e042e88421018e0a84a3b85fe83774b0c59f413783ca1e0491384e508350036006800b026e33aa0abc19b23ce42a20aac7552a7504de09b800b02aa4b14288913902ae08648cf821d0671055e0058137233e055489c8157067a046410f83b118a60cec66b81bb0416177c06a8cf718fe2b440ee9653033202dc3f343b1867a0ec40aa92c50a2200a489c8119043e0f4e21486ef21aa05f21d8c155067a44e408c8945043d0de621486f282fb10a4377946902fa273209bc33d27b6055489c92c502ae002c2888cd718a604dc10c84ab033633dc26d8ce0826f002c0ab8c53067a05549628cd701aa14442f0920506f210cc6628ce115a204dc0cc888124050de6005815718a6055466b85e1240a0cf41bc85e908ae1d2c6628ad108ca066490185870fba1f7c44d87e90b5a36a21bcc00b02ae4f6c629833d02aa4b1466b80d50bbe14442f092050b162b4c6718cc70332480c2c3807d0fbe4a643f4854e8543178429385ed0ba2031c1ef82a107b50cf61d881548673137425542a186f20dec89b41f387ee3b2a09bc07d09fa04da0ddc40113be32020abc00d001633ac0aa858b0bc2055c9d8833d244e0434a8c81e50c0213cc902800b03e6108c0dd8029286e06ac53a8cd701aa280c15083391a120e0c1918ad11306331219ec1550016055c0f98423286e4ec419dc00b19ae002c53a81550b16178490291390bbe035467b845718fe2b4466281dd0ef61014b29858700fa1f9c94c85af088a3484682854128c2247219cc0290bc2162c29385ed05560ce46a99475067a551432f94fc86734de40149387257e12e48fc42a1a44e044408681e5084606ac2f085270bda0d0caf3872f0e6e0ce20f9c423037600a40d585e10432572c879944d244230bc28b861f26d906ee08a86f10a2251920abc4b3001650dc0ab84ab03760fbcb28951f1a1106ee0aa858b0bc21804288800b09b9055e0aa858b0bc218042889205286e12cc89c821f001610dc0dd83d30aa207cc19d82a11972332c2a9815685431dec201800b2d8e36a465e87e70fda43b442088eb0faa37648c783bd01e6155c15087910daa168451984e68b430c94273c31904d22f5a0f9c1550b1617843008511240a50dc0058a6714ee29b42ef877b09ce1f9c0f9855382ce58a494b4551971225c44b98a2d173e2e0c5c785df1b5217a43bd84af0fce1fb4af7884f037a21ec36c86d70a4614941dd89d52d01153e99881ee8a9305ecac643d387a6293226eca7519ae5b1c67044b392620552213c7f511064d2a10ac1ab0eb6109c8ac93dd0b9e35dc10a43b192620ec222bc5e10b1618042888ce087a713745b64157939203e427e84650fea1fe43f488872396168426c4155801633c4005800d23f6002cad8815702aa002c3d0842900520f4c501946887a7055c0aa818312890ec60058a74841f438c31a415780160f4c0ab820f233e2e74629954914e9083e0ab822302aa488410781a72a1d083e00595ae82af05540ab820f09660ec2107c157001600343d3943719d9055e0aa800b0a9e1544255820f02b2307c0d38c532a76066c0ab90a8841f1524005815507a6467c2a784ab16b617640ac8a570dde314c50190a921da2144456820f17c250a41c18457198a146cafa93710e0e475c36792092a75115e2bf85f90a02335a107c1590306115c9d38cc52a7615fc2e5820f22da33822a8c00b07a631fa2a7c93302b11526006800b23f5139e87685af0aa6463a259c5910a4e17c43ad84252a1e172c0d3916d030658fa159c6e3056612ca25ed46129060bea255c00b17390eee25783ba890b4f6c0ac4457813a060c2c89363013d0f4e00583d30f1205621e9c00b27b633da0aac1550763002c68740b78e961dec41c884111d60e6c1de80b70f210e7630e862f07390556a1b8154841f213466b41bb8016467a0aac00b041e05541e981ba82ab002c10783d302aa115a107c00d00162da421c8227041d06ee1d8800b173a2b4453a925924c105561d882210bb2002c5ce8ad118a6065485492610b061fd43fb84f30fd2478cb2981550375115e00593db18fd083e21486ef27fa48dc86a820f14ae35b42de8650887310a4377810713990f4e629840717390efe90483be8763002c678435998ca0e0a0bec18502fa4db20bbc441088652c20abc7f70e86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42a40cd89490fea1fdc3db8383200211943bb8a632a76145c9b887552c11033e05680cf067200342bd85dd00122a5453c8a2f2a2a067c10c8a6f241a58ec53493470b7e13cc2578a632a56083407992fb1482220c03986892ade491a056c12f0672286419c8009015a04bc099851d03ae17ac006857b0a422a9456a8935126e59b42019515286e1bbc5639535153e1c1c38481ff0e8e055c3fd867f0fee1edc199889d08ca1d9455e871d0d464dc48e98085242104ce50b9695149d04be0568339025e04cca1b91c2826704cc097821b0852041c3024133825e02b40048339142e50dcb45412f815a002419c8a7917422b546418171250a1fac4499517199236cc66d40ad801202b49ed861c815b0ce40568a1927b62b52056c00927b629e442c8ba080bb086c425400980ba00249ed80ad064a10cc0fd9515286e1bbc10a83b11282145ca288bd0815b07eca8a9437015a0f9c1508c770ff203e43ea923b18dd02b62b4951503ae02b407c9398815b31dc3fd8c488013017419c800d03ae15ec11c80cf0bea308c66d8009064a0c8c2198be5070636a4b638941048a02b43f387eb19ca3154a038c8321da21b488a80731bb2463c6648cf3024a4bfa004c05d0672336c06a81d70bba00245d68c83080647da004c05d0672286456a8cdb01aa08e461181d702321774097951f0686105c0d18e9f2ca203b41d596c719ca47dc37880091d5504be006805d0672336c11c8c23142228342ee8c55284642a4203815708d225043fb833307060f8443680ad05562f943408cc90a2e4814afa93710b7e436a056c5dd001a15eca8f8c55284642a420381570fea0ccc344877880bb0ce42ee852100ba02b4a8a93db286e1bbc5c896b316de2d740ee84011716035427c8da923ee1f9c3f683250b5e21ec5a390272d021b242239401170902b608c8cd908524f6c0979515286e1bbc0569237037200a43ac8755064a0c8c86a813307065bcc0428a911cba1c0a0dcccd9023250dc91b85bd240a06e454f8dbf24f106e60ee83e70bba5bcc20096e323ed04ce54f8baf27fa49e42b78073272636fa097c0cf154a50dc91b8c2d0b7a0664902945516ad01765d0812f175a10cc02e8ad5043258ec6b293470a2203cc66d8cc91b0e339202ec12f175a10bc1f383e10472002c684833902e2017420c8343243e481466496b519b5017619c8171001a283c505857b0a4208e462a942324c606640dc871f16ae1f7441c839b072e336c3f0844d0b4e07640ed889b067e0174418412f801a0ce42ee857b025e2b5410c963b268e144466d8cc919ca0354445844702ce12b494c412f867217740b8812f1906077493c83d311f601cc03d844519922f9428b92cc825f0ce40998c550472002c6848419244e0cf40798cdb067204cc62a817101aa250c0f785ff0fd61fb42c991e30faa063c09786a317c904ce00681710af606e43ef87e903de035466d412f81aa48ec099812f19ca13cc281807323223322259c167095b01cc9234339819e002c5b48339152a29c219cc0cf0672075c6778cd12a2a035466e96c701f213e42198af887df12b45434339819e002c5b48615172908e60678239096600340058b69152a29c43d280cf047212cc1f78cef2bc2334211cc3390471184eb49920c8473002c0678613047219441ae873d07de191c10c861f07f23e12328c35d152a502a323c2390c262a54517461fa306187654a8a788c2700343d28239001a0fbc1ae80cf00161cf430983f90c3a1c8c831461d819e2e54067861599b233ba309c3ef001a184cad480d519b6460c5c54613819e2e54067918319dd08e600683ef019e002c5b4857b0bba05d43918837106a0ccc11c835d03161cf41b445ffa2b63322109c19f0846084a2e6d33f12c1170e5fd89fe8b67162c2f0946101d2412c4d145a189f24ffa2abc1d71371154e33486dc8aa3388c6b8454f822a50822a1cf6b1b590f4e2ee83d28a8313e4992439d88820e7229ac031212913ae263913e89cf1e0c81144e5827224e226ec5dd140d136e01989f4896753bc00644ab80964b3a22bc7a90019002e3af800a88ab1d444c744379c461c0220dc589105d0f4e2be8534819f033c89c43bd9c0621940908dfa85f317842c582ff05f2075605e9518819f00343d280ce826f1d740ea40cf826e033c10c8ba103ae040453c92c5077a13cc2888cdb085e10cc67280d501f243ba1dec137019e08645d0810114f24b142888cdb2d8e3392067c00d0f4a033a19ac42321b9033e93280cf026e320c0ee8bad15aa17842c5821b14f24b14902851119b6332419a85df088a4cbc47d433d942228341918325070643745f240cf801a1e94932833d026e17842c5800d043629e4067942318aa066496292050a22336c664833519ca50bc22285e72c6a1f7c2a085ad0fd257ea067c137043629e4508833d019e17842c5922702c21cdc8718d53030a336ca44844508aa03546648335264601f428185111c010cf60068137067905860f285e10b1617b42938343035610641d381610f064c4219ec7a515a9033e932821b026e1784297800d0ebe34243d292c5240a0fbc56a8a7919b613cc2888cc902de177c067433b8cf64e720eac56f0eae4c3a0b0c1d50eba3fe209bc5e10b161e24a8a92af258a00a4279851d026e20ac0b082190a86060c38e87370e5e) (ReplayFast.packedGroup 6 0xb41438e3c889f5b24143827b1c4d00b6383891f089e00b4717803f1f2e02f42b4402d8e0e113c7cb891f017a00b4728803f0ad3051c074402d889e247c0168149028e3842016c44f1f2e247c05e8569057203a4016803f0096387c72789170d561914a8845698706454401f85519c3e0b4c727454fa2520ca2275cde9174a08a2272c6ab2a21138e22094b080af11f402b444f8e06247c2278706806342047e1812d0062021c23a847b2d5641ea256c12d02423b8224fc4ab095a127a227c44f09ca127c24842638cd2203c131449f893e0e0c16984e287eb1aac1fa44e580b212ac15c84ad1f4640cc01889170ffe2024a7f44ad8572139425684eb1dce3f1407e80311026245a275d55710162024400881f121203f476744e5a1123f0caab8031174a245a256c2b9095a3ef47e286430d56555c40588ab0d9512b615c8f970062245c3ff880110122084aab914f060e41d2227c44f095a138ea0d80ec895b113c248838305a6127e07681491f0512460578f60889f0ae424f84911fba3e347f88ed1089e2422248c2b909563e5c1808fb309c641643258229100e1ee424884ac89c73b7c76b8edd0452204c8a744ada06244bc819449f85723e5c1818fdd1f1a3fc448488011042453c1838fe8892308a4227c801104203f201dc03b089d1216326823500c61efc181803f229607a44e544698cba4c1a22bc063085e1efc05380a30922127c0d185750eae4cb2226c12511720cac88d860a885f018c149823c884b3a142a844118926442a02bc0330c7a015c4638684847b00fc0a3823c807b12fc01e4407827a138a1fad5571022154a07ec121065502c601b82d9098e13ac3e280e080b702c46c6805b01f90fc632b933a87cf286c53d807d15d90f5e288811687a7231434343cb88521bbc4e643b1807e4a1a1d3c3a71b7a2c542048b06874f2c3c592840f16110e5e2df85bd08524ccc3cd435d833e184a19cd16d02161bc446485bb0abe499a19bca13155201fc5474333965e111c594431f943e03e458d425f895e097a174c4110816318215bc1df2829098600485df193109262cb824884bf17ac43987f511064d42124c19f251107d601f912083d7186cb5041e1ad8e32720edc1630b49076600480d301b629520b6c2ad06360ed418a4157977a5b1c5df415394b6222c6474109ad8e328a066c3c507960eaa038d5e91cd500360068a350102294a006c07d00f62eea005c757069e4a7a004c4570012002c0848c4e8017002c00480cd0706075c85487f50fd2553c66a400b88ae00245cc807103620024005800d2ba2173c8ac8158825f1d744b7400d819a0e0c1f8800d0f5201c40d880090016054c0ab84290f5204bc1fd8c4f087210041138f7a82d33a8480e82d11f65055e0f58b98819b0334084d43702a5033600687a902ae07741f382b900e216240d880090016056452b8c4f13ee27ec4fc874703325bcc2008b6903b2306c0be8b9921523ba408482e92d821fd43fb816902da1fa441e839b13ca3354140805903ea0cac066882683b310040388199001a162485141a5834a07849164157801a002400587a9025f05649ed8c7c80e3115c00687a500e10416717902d08f640aa038c12f00e20adc0ec8105001200341fa95592ca2313ca918747080e0ccc0ab410580120fd4917955881b309241c14071801201c4a1b8cf480e30ce4038812f0012003415b85eb14e604140ec89fd13f2313c3a3819b2152101c3fb889d107a0e6c9ed825f01b2026c14e8df91cba1a8c0ed83fb24e2330c3b18dc128f2337a06cc00d0e8e101c0ab800927b631f419b86ef033642a43fb883d073621b444e833313f227f42f58bdf063e0a0c140838301b2339c290857b0bba1edc3b2916f0e3a14c48e982611986146c9b8960884c3118c232848919be13cc6db40d9833600343a3840721521fdc41e839b00122f7c13087f50fd227ec4fb81d706ba14bc66a85df22de03640fa41058012041219cc153034e543c15b93db0012003419c8c4e820b0adc0848c4e819f1454a9c8105019d0cfe04d829c83b719fc35187650b0a330a038c00903b60fd403880090232088c15b81db19ea31f420182e9189e10947b842e980120ba219ccc7d284e306a15bc00900e22e620edc009001612120bcce2f02363b5a038c457025e054c0388933001229ca038c12f0672054c0058179067e10a41d387a10052067c3ad8345002201c45a1827322e20d1c91782b92a1e0fec0ed91d7056e094c6b382ca867f084c19f832301a60fc40048c4f19ce31f420085dd154d0cfe00487a1005227e40be42138f0248da0bcc12f0672054c06983f1057224cc1fe80ed1d4101c6211819f02fe05e4903821326da237c2b781c500e10cf60f28e748673115c097838302a624cc3d08029085200240068a7313f2337c37786f3139a1b4407987030d321a5c5ef88e919850a86358823980b219a413388110db5085625f83d6841f0ae415d82bf1e924f14735420d89ca02e49f6829683ff091414c41db8efe16f465685910306083a0ecc00919e906e69d6943526e9054e004800b1a1d04ce28a854e825f002400687a9159d009e2ee8026801300343d28008819f54940a940ad84da4e72004c0ad152a00244878911001a02b4067861d03ae17ac19c85dd0af61484a8a94370dde29bc5228a690e8e)) (q (ReplayFast.packedGroup 6 0x7c51d86e5063100ee52d807f191d00164328867007608f480e828320ba010c3298af10772127400280ab014e19bc03284999b8607247b7423d805a002498b870b0932131201dc86510ce00ec80e828320ba316c37e823d05ca217201dc867262e1c1c38584990cda316c23a82b905ca416c801905f20b21ab432184bf1ede1b3411381c5119e3c84431803a90e738bc8168e950252191a433d01d050238f2432cfe11f66217e13d901c84fb113c13e8fa2805f0164017485b8cba1db242cca7d152d215e2638c98898b131464c48539d06389c0948fec908b17c402193d70d39210e329876c907b1834b0e80de9077191c41d850709fa337a41dc83b190e13fc6454829846220a241dccc50f52330a41bc6950b3a525a41ad13d1d9d206640c8e50905f20bc83c84811c9120c63d48cca905f11e423d8e4c903b395c7688ee3103a3b3a40dc81d0cca206c6fe480b9f6641741458e3c898b1314840880b1d6920b62b0966890531d3c9b3876d254619f46fb48278cc6206a40ec6650c7e1a0ca2994d6903718fc14592e50a692066715913d1c09204e293913089e313c44ec851e9023111c0fe480f88d611b428f480b898241ea262d4e3098a12fc75748098092348c07680e91fea0ae405c86ad224e3b5a3ffc58b0a8d1fee6318b3c8fe7296c53a87a514f100b6016901c8fb708847b047d7ab66330a3e2ced71fce3f7213ec27d1c5d05e60bc8e948247048c76b426584ca2baa3d9c91f0e83051c14d4701950a01f459441c98392070c2ba46bd846208d47cb460b9f063df425f8f7e84af1f6c07440b18dfa50ac35e402d805a1bc401486e50dde182c12b80b10e1e2bcc2ca95c50a3a1c2c34a87010e8250ac1dc8d4305991d061188a3a8e033e5c48f83050fad1b7600c801101511af61dc814e8ccf1cac8b1460b84ae02c401696bf0a3a199a12bc60b016200b43338af304ae1af2365cf771645095e37880290dca1654250910b04ae1db43b9874d08d1095e11886fd0d2a477ca7a876f04ae50ac1dc8901042a1c0235ecf97123e0c1405e9443089d199e377870e8c17182c058802d0cce1a84385851100522fe497a87b30ace1d3432e86c10d7a0b3402480ed0fe6091489c873e8ccf02c438795c3044e3dba305c0b10d4200b49b58f96842b1d0436e40b18d9600b43e582150dde2c8c57983250f8a147438592c50cda11d4a19935f01620514333830f0d7d08563e586cb005a2c8c10a82cd06121afa10ac5f50092182c08c851d18da1c2c962845f052a416482f905b1c7a190c10a460b805a1bbc3e2832307060b9413c86bf20be400c18783130d5a3f8476d860b224e0a54332905c8fe717b42fe947c8fb700fc14b47d7828a113a3e8c03f060a0a6a365cf970d9600b23e5cb23167a1ea459d47c9967a2d043d28b228f8b289c51587a5143d1b2e18486ca8f731ee413d82831f811ee67c682891fdd11a611884688f6f3e047aa8daf1d991b6e36d8447194d1ed683c8edf1b5e3faa3d9c2310eda2fe432e91de8f473abc08e8ede858b296c1628a728f3731645bb477f846247049c2477994b6329c36d8503279d1d9665396fd0db51d8e2f996908ebb24ec4fe460f8c1e375a1aac71906a9191e3238a5a8e933acc1418e828e870d1c1d64741825a049c758466d8cda194c35347259d9e3b641b28ec8895b12b472581251c0919463288ecc8c2b3e347678fc10c763f1a0fac1f5053d10ee0218d0281c310ec64c402d805a407206fc615178d01ae06f800301c1019e08b806700d5021e13691d6805b00b4381402f805e021a2a9c55f0ac20c7e33e93c6805b00b418f8553052a1c1c392872982963dba392d4b51aae1c921aec21906b91c965118b19064a2bba36dd5b31915154e38386db005a0c7c28d910b0232154a387cb230dcf2cec3d38b40864f3abc83e8e4920f63b7c16c8281064d154e7508e931c7a418482f8d5720b200bc07086430f921ee46f543f587ea37f47278e510d8e392471386ab0c86154cab08dea8db71c3c34f802d22161b6c18f82cd0dce1c0671e871f0d7e0c043804493a6be124c962470f8db600b418f87070e1e11d424980b10dcf1b9c71e40b19d42417c05890588e3f355c52a470f8ca6442c35386731c7a1b9c380cfe11aae0a0451b46e7824e3a82371cdfd1c9e131c72446dd9bfa04ac72143f5824e3adc75a83f51d0504860908dfd023a381236dc31f005a1a8c8858ea11c7a355c0938a228d971afc59142cd85fa0b32363c7db1bf9048609081271cad089608a82248d7f10c482b431f863e1c0a2b4c76d26ce1d3c3be898a863f0c7c2b4831f005a0a544b1849d0e0d1a7605380ab0b3a43a234bc5950ee50c7e18f87070d0b05247b74675995e32cc6558c8f19462d9464c431f805a0124a75831f01d202e418c4669851a0a047f7406780ce045a333ce3d05023f8230ec7550f31185630a8be0863f00b4024861d01d202ec00c8021004a02e430f8279005a08c447091b71eee287c56d957f0e0e38147088d3b063d19460908e108c8f29d43d48a728c3f41741468e3c8c3b00b402494eb01d202e430546158f522f7a309ce2b1c9e02d4702460b9c7a3b6c82f8e55200518168058e4d210e3954771402d805a40722ffc2d3210d15a60a38706805b00b448f85690bfe50e47d945ff8e0610bc38345699f66) (q (ReplayFast.packedGroup 6 0x8ac12ec305059908ae10686ef041a00141828f972856023c62d82b90092098c002820d06221bf433b802d001208cc37293070de214ac317825d02320564306869f0efe477c99d87d70456018c3df89e729ba068c4e8422b845602043e0425d8a5650ac0478049005a0024002823314b6115c091c4ad024638ba106c02d0012001411987030e0e19cc10682cd123e0a44329830304ce05dc12e851b0d4e104424f82ab000a247c14886730ca61a9c3eb828501c10aae14886730ca61a9c3df83b90296279c8d583891da90a1600282330ce60b3448f82910602194c01680090dc60204559859d05060aac15791df0c6a14ac1428ed5034608bc0e842858c1e3582141c65305220964007804d252e238212ec005059a247c181802d0012097401e8a5a84bb0a4424e8043217d083612e85f70e061c1c0028233050658e428d820d04ce1454065802d00120c043cf879d0ac216f429f867485071c0c81a800504661c0c01680090e0e098c339825d0a361a9c24f820d1a46052421782832d324ae43ed8f49050e3842141c20d000a0c041198703005a002438382630ce6097428d86a7093e348c2fb84f30cfe01bc470800f003601b4a0c83b728de0abc295874d0c1e20dc40987d701c22accb6981fc84bb097410680050e061c1c2178233060605dcb1c86ad0c8d099e181817704660c04379425d8e0640d4381825d04c71a540ac425d841a001401680090e061c1c1818177017a10bc339823301da57cc07482af11c2011c5ff86350a56296c32882270446068c2f9848d228e1a9a106c0050e061c1c2178673005a00241198f970522012462d865304b60ae42e3808f041a04642fb851b029204f4353962b093e1f5c12e8ab3010208aa12ed2b90b3a4d646b0422b9c5e2054309420d9f2e0124a438703000a3e5c1488707085e00b4004831b14b6194411184232be623820bcd4dd0ee5048611e8ed481bb191cb1582c480b31bcc0ac4005800a3f8201ec12102f100de35082988067069c3cc40318afe3a42017ce5d0f31001e06a95a8800b00b40028279000e0b3448f8031023231b4019875f0d425afc381910b005e052c0a08f611d4200dc8438ee5125241ea01bc2d90f6d00be08c8639061600ba019c0310232001c48f800500660a54385814b0282407474987b68067001401e829c805f00cc00480590f6a0cc401b882310421ef43e1820d005e11f484380dd1dc5083672688a91c09016636382d901b6421c430907a80673acc75a8dfd00663aba01ec007000a1a6401882cd0d7a00f437e85f700b2056418386f280b30014003803118da247c885803d0dfa016408c802d001209e4193832f10461ec41068c990dc6131caab9088841b37f4aab8eb680b300b400490311d2a215c815403d98da247c885802d00121312018c0070062016401e40e7a6e6089a02cc703059a1c2c185891f005a0024a69901d0e3e3a8408e8eda807b1da4018c007000a1a84351891f052a00c437e82792216147c269803d07ea191a01ed0311c5e40cc3558262806321cc10a8646800f00b4004800504f2001c08c8c6d01ce0ae401882e5221600f43858407028e18e4302822b1b5e381201ec00701ce00c417280050d42007c383813d063100c60038005041a001c07382b9000a31b408c802d001209e4b55825d027204f401e83311046200c43187bd04ce016401889091f7e136c7de425d800e039c0028c6d2d56039407182b9005a002412e8147028a182c64c425d98da5aac08c802d001209e412e86fd007a0cc441188030f7a099c02c803112123b3c7df8fbd097e1132133c66f1c3d00f68188fa31c5e40b4815847b00790976383825d050a393c2558e1e84bb3e8c1418e2e81cf001c073870b028e1da2073c0e71a46039c02480ef000a1a8405c864481cf001c00280e7041b1ecc38540e7800e3e5c94080bd0d7a00143508e85003e51641c182790aa20a142488706800f00b4004800504f2083427280e705720b9412e94c5203a0ca4411881f0f62441436688bb1dca3b8c4248665000e099a366d00b1b1a3b4a12ec049005a0024a4380490d9a0974115c22b0c09097681888090cca40ba073c20d09ca012438186bd000a039c01287690dca1bac00f815d04b91da614e800489cb0a64002420d89ca0124a4380050092083417286a10c891b367178329103e4414a438612841b1a8410680e7017a19169fd815889cb00143508f97017a139401f80e7003e00143508a570d7a056472e8f970d321e6415792088247048c81644e5852e0012255c6450dfa12ac7288e4909ca08a2356c6510796088a328c6511ec115462a88e2e8d3b451c2b994e08cdf08a4724466d8086484a002c005005a190e0048bc68c7340c4717902f205600ce31c847d00664fda115d1170455127e4bf962b0c190a1648f849f0e0d0a0e818864520661c1c09e80ef1dae0ae457f8de8847b1d9c3b492a10d3902d6142828305023932002c0051fc1007e3778158800b219c002802d0012217c80e828320ba3ecc82f8af1016a007c34f802d0012442c6ab8c98816b0ae408c82e50272400c76d88150169007e394823c800b3f84432802d00120014433801f203a0a0c82e80430d3e029c02f8ea11db6047452d401f800a219443386bd203a0a0c82e804318b6194ca15869f05ca374405580a70b3a) (ReplayFast.packedGroup 6 0x41fc725847d20ed016e15f8eb08067016c0798005004a1bec37c831306161bc401481c90da2056407080b500e6017c019823100860bcc1509307125e05e49b9877323461db423081fd0ac61f5c99195bd04fa29041d5810707aa2d4c3cd40b5800a009437c80b5053a1832131c2631d2909f68398ead098241c212ec29b0c19016e00280250df61be435a811f006608c432c81c905e6056407091df260e05e49af91a30fae016c4088ede8393009400280330d6a5a8a019c005004a1be414c803280b707f43eb88112d5e40ac7578feb20f21e8c02d41798b1e1cac3b5411f8882110c1534033804a001437c83b6804b00cc002841102f200cc0028025018207243688406804b0094002803302f208d435d8177053203f6326802e804b001401286d102f200cc0e48177046a1aec904879923ae0bb43be811f0b961cec12e962b0e12146c3af82b904fa2074330811901fa052c1fa40fd84fa0cbc1c480fd1172208c7c68fef100614d212ec0df04fa099c12e86ff2b2652d41429615098232ec64c8cd509f620c20e4c1c914ae0c1cb0e41c9846a0c1ca46411f800a0094368803302f21aec11a817724121e642e5877d23ae047cb158709101e0c7a08fc17701be09f437f9593050a13b441d4025800a00cc0bc86bb046a0e0c2038025017a030408f81c901be1d7cb1582d0839300946e485f104fa099c32686ff241205443cc877d23ae564c33881c90db9101e9ed9300823f05e49ed81770706001401981790d7608d48a5811f0ebe58ac13e82d185a21b4a08fc0df0c8e09f4190825d0dfe3b5c08f902c85a339ec31b86551d02101c3e282d10c2905e6019800502f2104617388d087eb4ebc3db8fdd1f4640cc76b84eb205505e60bc829907e9101e741863b1cad0fd60bc83b784fa18321c4ce1f1c4e206c726432f84fa3f747d1881b205d08b6173864d0d7608d4350868b23be52cc12c863523820044273930082f300cc002817905ce0cba0bcc15902f2001401986ff045a0a141c482ed296a0384b0a84c104b90e26002832f8d76455a12ece951d0609ec73b417984ce05e4116c6a10c1905e614b82671a2504a63a7825d008605e2019c22d025200cc118832f071217dcb15882887134d9c2e5874f1b92010c42282952b8620a4935932309c50cbe1168129008600cc11880050eba0c6418b805f065e050438486a10d3e1a2c57883b901520214497872d24ad0cbe02f875d008608c411c870905420cbc49791a326e64c8a197c3831ce239a2150c0430cb208c412c94dd125e1dca11cc6a112b904a6019822d025202d414e8238841f1f6c1078f5a84731834579800912fe20a2094c033000a08b432c82310d421bfc3458e232d9a04a430640b5816a08e47ee4263a05613048164239816a08e2122c2bf1c5508e63348e26842b397c75785311d7104a64338fe0820708547178e95025240b2019c005045a196411881590f12040c13c831904c617dc1c483b70e12050411c82450d9e4824019423985420cbc1c186d3057e1aa411c43b784f21e2432c8231052a00bc19786a90d9e0e0c15082bf04733f6480782391c550a8675b8e831d120a846fe4389845a001418c804905e6432a197c32f1fb9098e18c810302b21e24002822d0cb208c41278a570c8e1bcc131870907120e0c3e58e7109850e2632c82310d9e482418f879909c2475c235851e84c709e414a86ff042a0cbc429424f80920bcc99a4103800a08b40ac865914ae08c418c838904c61b3c9048799034e093c8eb85f102060edc0a0870926e219c424c80a8876f037c48980050f96002464c823114ae196490487990efa037c36286ff2b26442c75088671fda13047f54263845a001406f86c50cb20e0c12c804304c50e2611880050cb2295c37980df0d8a191c1c486cf24121e642e5877d0f96002464c80d51d2a1d2437f95931d62095c41d43898d8a19641c182590642010c7ee8e2f1d2a02d409486ff2059098e43390031d420afc7ee425789d21e5c23693c6845b098c7ed8257045a1a843a08708845b095c7ed8263000a056418c813d027604e47d88709000a08b42fb86cf005e1f2c00489c08663322c27a8c9e863f482418f432f9fea40cc1508e2e805f4824017425784c63f6c18c80b904ad0c9e6b98da30576362a17bc6d305571954b1242638632098c5d182ab0bee04f4384860d01be261cb1542ab84c62e8c18b83ff0632001430680df0f124f6c21493670eee0aac07686d105ee2f7c3a78a391312261c5e88bb7168e5b34228867d08da2f6217bc6ff0d3e420c7f690091ba20a8472542aba6ce1df427987091c461a7c481917884c70c5c18c826704c6559409c8fba850b40b4b198fec84fb1ee47ee94a7205d098e13182f704ce531418c426784fa113c7ee426386320e0ca0e893904fa3f5c7c6425d848a15a2115d0331fea3b5c81684d52c2101c60388f6083eb2f240fa420d8cf2551a016c61f2039001610686ef04ba08ac385820d005a002400283051f2e0b3413195030292442c0ac80e125ea11a4395876484c7001412e820d060a3e5c14786f100521b94188822b005a0024119815914b64bd4328865d044e477ca70425d841a1bbc002820d04ba001410683051f2e083437880290dca0014115867702b21dfc3b6422b800a08341158291060a3e5a115c20d000a)))) (q (q (ReplayFast.packedGroup 6 0xcc483b40e7803e00941868055062201a4470802d1079038e2eb8536816b048c0704071905e02d202cc2451c5d015600f8025046600141818311061a09b402a805905260a3c7ed803f017201c40ac8a5701d61b443794071ac3a07d43a6875d010a03aa02cc01f004a0c44186807104660014071829f0c9a1bfc711805881c7009411980050cb2056452b86f280e3567c02a801f000a093c0128291003e0c44384830d00aa038c038961f14b5038e012801f061a0c44b0e800504660a443ae876d01c635ec11393730ae6451a071c6cf125e098c9b982250a3d0156012801f0606038c0858029061a08cc00280550de619649a94055804a007c18180e300aa0562071c139051e3f6a02ac025003e0c34188961d021600a40838119060609e411980050d420a7c3b687090a3604f40a180e12216587c02a82e70db60e0c6bd873526f6083a02ac31f205500be30b83b6803f01540178025000a038c073801f0d8a037c405826b02d2018c01f92b1217e166c0ac93db079650dc6a594c702be06746e581a6803f0094119802f01c6191c073803d00c6295c0ac801f0be250dc6e482770c2e19e437987990602172c2e78fdb019210ec021802b217e06742cd8d4a82d3376c6d140e781c601540178025000a295c0ac801f0e1205a407686d10d9e039a0b4c02501c6007c0ac83cb02ee0a3c52b8233000a3f6c35d830128ba1b440b4838282ef00bc32382230ca1039e1198087077d038e02a802f004a039c071806304564ac40bb422b80c649cc2ce931f04ed05de002802501c6018c073802f00aa08ac0bb82a11fb61aec1198263015509ae6ee8da5051235d2131c2ab28d908e60ee8d188457018c18283b524e64ac421d8fda81c7039c02a800504561b14071422b81ce0154017803d005a28e2094c0e126be098c218827c81cf0154017802504660014073828f025205dc11581f5125e03b20fad37303e908ae0028025046600bc02a80e7025205dc136829d0eda0aac147826b1fb61aec31a91df0e564dcc8d187d703fa4cac115844701c108ae81587a3058904a63b6828f04d608cc37d8305023e4aa47ed93732346541a091c8110fad039e115802f01da0154012826d02460014119802f0e1208e4094865102ee24bc073423982ee56b4b6685cb0cae0a14278422b805e048c01e822b2c3a0b12115c03d000a0094119826d024605dc1808fdb0cb25b340944123805e001437d86ef02460b1202ac02f004a001437c86ff00aa191c09187bf0f26056202ac0050df205dc02a864d004a19cc01782330d3e08ac03180ab0f7e08e476a8043007e3f6c35d83010c6a1c54953422b800a1bfc091802504661be40bb962b025300bc1624055805e009400282930dfe1a84091864680670eac717402f8252001401780330d8a01541158709028e202c06f422b825239cc019802f004a08cc00286730c9a08aca1b91d711c21e6400780190eaa0214077422b82b201560948e73000a00bc01986c5004a08cc02a962b0e12051c071c80b00ef190c57940558252001401780330d8a015438481471016183202ac1291ce6001401780330d8a009411986ff0d3e183402a827100ee121401f814529ba0c6c05483a323563b5441f905901c60e0c04a8327084a0e92071c7d701c6038447c881080ef1bfc34f87d70e1e002403b838322ae1aec35c834101c245b41984077823208ac03b8e3c80ab0464362860d0f7e19cc13b80550dfe1c3c004941904570ae4176822b065a207c8828819050e0cba094c01f004a0c3c18286ef000a1be433b86b51ce600bc01986c5046618344058063007e05141da94dd2d321d4c93992f70ed618d438e91c10e2a1cac1ea81fd03163bc41894033871205dc01780250466001417b9437006604a437983011fb609640078277076f188436941298c2e196413b8fdb0032101a019c389004a0014368817704660bdc36792090f32475c339870904ea1bcc1808fdb079600bc01980df0e5200b2019c1772dbe04a40194245848a37f217bc02f000a0edc1fa84111fb61aec17b81588823001432c8259008600b430643f5876e001432686ff029e2bc445f8fda876f0e240bb802f004a08cc00281590c1a038449791a30fae0fd4a70802d0ee6279c9d7858f10220edc81543f5800a05641c48177004a08cc49791a30fae038433986ff010a053c33394b5102241621dbd07905123ef21c4c02f004a001473986f90df6053c03186ef060a3f6c1508158854f0024373402f854e0e2401786850e1100be01782a71ce6009400282910c9a1a8435188bf0706001437f83410c9a0094339823302b21b4c37991d70f321ae43cb87cb00123264198c3310a0213dc64343ab9c560aec70f4389854e00941d58005054e00bc13c8119029e1bfc14f8659117e0e2218fc31f1d5d00be1538025005e0eae14987290e110b9e0ac80e1125e5b9c36d402f800a1b3c36882a71ce6009411982e705e60a7c017903485cf09e408c814f0dfe0a7c1738389a03a418475085b720050cbe7e288351f250c7e83e85b7200d0c4e5818a992df215740ee8b4c85a3387c70383651c750a9e00286fb0df2009433b86b51ce608cc182801f02ba0a9c14f8fdb028a3dba153c28f2822053a14ec2ab2d990a162af856f25ed00ce110814c804b00943778032839305445b3814e816b) (ReplayFast.packedGroup 6 0x5b920fcc4a1000d064e0d8807b07cd05ce3bd8b1280bf0d74124803300be0e1c97a8d8481170e1c24e876c800f07e43e48009000e296404589311951022e3e4800903f2001c52c8c97152a2ac41f0852f0afa14740458c8d2a2e05cc5be8e172aba302a045c1710012155404581d716f905ce2be852103f21f240048cb50bd2325c0038a5907c2545c2c98b7d03ae476c0ca8243032626343c683f700e61f9c44d8383044a05ca14ec1d7011508e6297800902e22162100c6d523d507e63e48009196e1f2400480070fe62a5428e92c5004a098464c83e1156605c410082e919f236cc44781f917e208e463083f7181a0a0e0c5873d135908e6290800903ba1dec99e85af04722dfa0fcc1711b66225443d800901b607e42d881d709962dfc27a82398a26328a100d51705ed07e6223817382e2137486481f88213176c0b9844724aa1e2a003c007054232ca003c2a1000e32da00fc1c52c51001e150801f07c2001c962913904322c8c64c8b7f0a22042202cc1d71341001e3a285e90542007c1f08059000e0a0c5918027193231846558c8f19f208e43bd81dd0a42140c5bf81772d8e1fbc6d48ca311e61f9c288879121da213c36a83ef04010a0e02c82a1003e165c08c83e107ee2fc40768b2303b232646558c8f19f2140c11c8b7f2d8e075c4d08e35194630ec0b385110cb64a5a11cd63b06ba00cc28880f300e60a72003cb23193232ac0038c0c80b30a8400f83e11646326490285170b7658ec5bf96c71b9e328a00fc2a1047232d402c8c5f0ef62ac464b811907c22c8406a81dd1b521f9c3f587ed0fe2224c3ea8283003e323446d807d004a4b145588587192e2c842ef83e107f2144465088f125320e1ca514283964217a45588283255e0092141c0d50bbe148426e85b50b5e111425d8ca12172435ca67423985422acc150805907c20fec15c8cb7164609846308c990ef6077406a8da90fce1fac3f6886d23c6224c3ea887b07a2009496284f30a2e14441748327050612bcb409239137608e4224911c87a32c8c0ee852102e2137446d85af031e11141748327178e164c35189c4850701f4a6141619aa644dc2228167147a552a02cc2a119660a8455982a107c201645918c99181a03549db95a900fa009495782e880b30a8408c83e11646326406a8161064e1444962802505ee05c4141888b00e601ec1748059178d05861508cb70bd2326459180d502320fdc07689c307c213e4b63831f07a2009496288f10a2e1cdc647816108ca01f468d8c3a87a32c8cb63831f09f2035408c828302e201ec03e81ef178e0ba43f585170d46224c761876113d10efeafa932c876f068cb6c83ac8763077c58743ab88ca16142f5819b0e8e2bdc86243a58b0a03e449f43a380122aca1c4c02516d21fea197cb3d001232ca193cb310012328a18fcb7f00122b8a189cb69166d0bde3e4800902d1021e043855281f72d4c07d42e9991e33243d28cc485cf523c3c7959485bf06648c2419383ae06540c942c583321004b7241b7833206da150c0090ff50a766558c8f1946290464c40618b16440403080a480cb018c054406180c20194870428395662c8c0b88a5b1c6a07bc0db8c8f0fd6066428b859323c6224c61d818f09ba10641a18bc7088a488cac3427d81aa315a0dbc57d02e206dc0f741938afa26340b881b682db064c0b6802a84d72de40048ade84c729240048a1c849f2dcc0048adc848b294c0048a20848732d41638c5e844b1114231847709463232107c1d716c108367068f6305163d0a07dc0fb0c9230f20bbc177196d07d65bf8413187505de1748b7e81f7090c07d4169956604845bf4129a89a0b7a090c19503ae17740b891c9240103ee07d8b54820b0f4431840eb820e0532019c2190065039e1a883de81bb176cb6e40598b26522a02ac1dd18c100ce2cb9356805b180c2b88d24804b2da458e401f94b232342818c96800b00b4012801f00aa01a41198303061a00147ed9417027235141d88dd10b3600cc0ac943727fa15cc6a5403382720ec41198d45007e505c01981a3024249ca019c1390762266caa34005804a007c02a802d061a00140199437041a4ff2019c65915421b3c02192e700d208cc0ac875d29ba28ea016c025003e01541888233000a0c0c186802d0d8a039c3c98159107a1d74405869f0fae01640758383006601fc06e40eb800a007c012830d005a015436280e706221e4c41e805902b2202c34f87d70dfe1d4c3ae82730466021407083f1020a056435f86670ef101660ac880b0d3e1f5c37f813b02164ae407083f1020a27ac1988ab30102392a016c025003e0c341818055062200147ed80e70f26056441e875300b203ac8d29165005a1f5c37f9109020a040c35f8a5a81d701640738025003e0154188879306063f6c13981590ea61d741868233000a524440686cf010a03843ae8055004a007c188883d02b208cc002802d04c6199c37f81290ef101660738025003e0154188879306063f6c13981590ea60c3441e8005021605a48d29165005a1f5c37f9109020a1afc075838300b20204559859d050503ae3ae8025046603ac0024169803e042c073802500aa0c443c983031fb609cc0ac87530eba0c34119800529222034075c6cf010a03843ae8055004a007c188883d02b208cc002802d04c6199c37f80b50252)) (q (ReplayFast.packedGroup 6 0x176c25784f52311062603c81fb25a216f4932851d000e545401493db0dde56b41fd953b0e0e57d43aa86cf0e72062490441b7800e5454014807903f61bbc0db962d132258aa0dbc079036e001ca1b951516462cf45988a29164e0e9458541b780f207ec07692050b7a145c003951500521bbc1fd953b0eb21d544c8960881db4f6c003407981da2b8c9a380072a2a44e4596807903271474045952d16622c9c27a8f8680f301e40a9ccd9000d01e6003839700f103b6076821b15c50426a1b800681db001c571821900f216f491b4079800e2cb44ac895500f205f459b4079950628a4a8a9205064e2c9c1e5807d01e6290202cc8950b625b2a027c19307ce01fc53f400781da00240038cb68067145cb1d400780f203b401983e10012001c0278a9524ca07e402c8caa81174764a74870a80b305cc11c8009063e0a74647404f87fa0fe41f084a102e60164045810900be013c39592c50a22178429385950bda1d4c99b9273034615243ff84530dfe0edcaf9963705f504265648204811714bc564805e80b30f840b98009043e49948f7805904d60784538405987c205cc25080588113225444c887b0fe2132c2d881f680f300cc1fc91690066001caed80ed07c207e40b9805902e60ff415c800907c2022496284f30a2201e452d80091566035403e8009276e303203cc089001209145548c07190e03540b781ef11e24edc3f587ed0e3a01ec419887b06ea01e4b404089801230245578a71191201f424340598472054a019c0ed000e022402c803307c25b6c0b9805f80be075c0048a5b134230ea02fc00916fd00ce003963b06ba00cc045814100bd016604480ed000e076400483e124ca01642508ab3001206dc1358c89137a30dc4df81952752161c08487f71782478c9cb41b782e208941248199036e4b4c127424980122d5414e8c308487002418f81f523b508960048c3316ea06de20991da80b3499400483e1043e4d1c10281b715162a74509805915550816004826b14e2334402c8c3683b3022407682610012001c2ca95db29e607e40ec8aa91242248c5578a131556111c2bc80d50a06081435092f50e3a1ccc3b993a1155a144422a420595522aac5098503155e15e422380ab151e01fc94c8aad0a2238049be8e5283b353ccaed8009195606de0db871d13d222643f8817100120f842ae81ef03ba07645f883f704fa098a0dbc3e125ea0024006817102e64c540048245186203540db41538012054a0b9c0091931022600385950bda1d4c3b9876f0e5a0dec1c2838701122a540d18ca51a2a4a5c95383ad0526266c357830107f64694042896305f5022600380ed040a1d4c2ca876f02e61c743b9867f2c9600248d28225155e2aac554808906722ab2112d64b0b2a1d4c1f0876f0e3a002465580092df22dfa0b9c21f0ea616543b7871d0ee619fcb258009234a4cdc8f7822502e62aba112c0ab043e00240068e0e840b001c3a985950ede0dec3a981ab23d105ce5548aab01122ab2076cb4101da2c8a084c51d236503b60768a9515060424003859501da05cc932851d165a1284a968b27040a2c1411284f520d9081656c851d040a089619c8b30840b1d343a8895512b205840408af30d42466497a4109800e1654102875302e62cb49328a83166e2b8c581840b1122042438e92b3164d08160038173165a1d4c2ca876f0e3a592c99b91a515062cdc2be8b2715c62bcc9b2819501021f9444c4173800e576c07640dd8af20372082c0f92b2a1f3c06b959081db2d045148105165a001c2ca8b2315060814571840b044a2cc428884a1258a18045938b372a5a16ec28180ed07f22c4c0b98b0b08561d2c0cd908d273e15bc58241739daa068c0b983872ce903b61128b3109422c9c2818511258a54b420580ed1606419c83683c108b64d7c79340ed87ee03b41c180d71d763afc1e0845b272a4d7c1c842258816165427c80f905ce1f3c2508b2708ca4f6498d8af3033646845854205ac76145c02f916907f1022eb1d8033011633f20b0c5872c4e552a084c5870211041651481b1165a001c2ca83e1020a0fe41fd94f302c22c7459285210afa17a42508b1700fa111c0b98b090e9606642ac8b1b23de0e5410f41738ea61dcc3b7867f0e3a59020b0c1b1040a05cc0b08b13166e087c57181df0bb647bc3158b30840b06c458a8b3909422ca43808205161a06641629203064a1f7c57a868925ea1c749b2420596720ccc0d885950ea64cdc58280ab1c8105865898b37080a16542508161072a2cc20b0cb2700fa15f44aa895903620374520811d234e2c2c19a8423015638c2082cb23020a2d0209ac41d063504160d88b2d000e041410f8ae3268e47bc5938f59166104165968007044a0ff458181050bc22cdcb2f81f9164d041658181e512aa25640d885950bda0f84300920509e614445938b312cbe161c03e84af08ca2cdc29385c30b6605843958731020a090c09a8249064a08145794249a34e10d45858851244e06f496b413592aa0ffc218878f026a4c1ca8042438a4e1194257807d0a2213cc0d885ed07c21b2436786fb04860924222896102ce412c0da84b90fba478c2e881bd10aa0f1c26c8435023a37fa124c465095e01f48a08855110a21e421a84d9023a1332121c4310f1e38e2112c3e107ee4674250838316162c9c19181990812) (q (ReplayFast.packedGroup 6 0x89c5598a5b070a0384b0080d5115e1a241c389e92b821cd497a8e6f0c1a57cc958807b1c290e1e2fa871d25ea30ec504860c870b17642fa964b234a07f43eb81710a0e01f445e8d8911621c7443691e316c61db2071c43901c617d40ac40e3a54a038a1bdc009195508163a781712506468c0dcc009191d038e1d181b90bea002449d89c1040a570439a858f2c9648cc97a860d01c20dec3eb80e318750dee28d869f02f20214385426b801230ea102c009138224ec2fa817101c24a0c3eb85990a361a7cafa870b0d9e28ea0dcc0170372524c1bd41b98bea05642fa801706f6079400485d9233a0e8c135841d18ea02dcaa885630ae630ec102860d0372296c0998ca31dfa56cc34f851b0ed64dc48e0437b80122fc400b85f5000a0dd600483eb18c1007e2c8801e831313d40c4410589f204121a1cca50e4d05a62b38168866b4c6424a43338bc21ffa02bc28d00ad0c4e249910a85671e1415942fb802e4d520bcc74d02f10bde3a6866685d3005c8dd42c7802e0e3a162c01707250a7600b838c8527005c1c54283802e0ff213ec01707f109ae319839c84ab005c6a74243802e0952047c017011d08e62d18186844b18642cf41ef873a05f20f1c1a308cd077e6528c1c83b314b449341698ab61dca098c01726b500a608a802926d902de3c293b8808b14045294017800e06dc00b804500bf32dc0048b40808b1e9c02f8017000e0f8402280b707ee0e0c0ac8b2316fe075c3578c3b21321fd43f481ee816f2c8c0228b7f1382270c02f8017000e0f841fd8c6102ee1dec0ac82a902a61674655869514761b3c372870709e607640b4819b070a3b5461d404580be005c00380b707ee07945fe83492a6e595c20e83831646296c19380f301a613fc0ac89c3033e27049b7817f008a451c0988caa816f005c0038159164602dc52d8c6103ba017c1f082a9195649dc64c40b79382270c02f8017000e59ec0ac405f8f4e005c00381591566077c61d81991646160c1f080b703ea2dfc12181d721325bdc65590ed02ce1cd42c788ad239e32642dd805f109a45b419340b7964617640ef8c3b1566001c05b8c61083a31d41028bc703c6296c20a93b3022a13fc19341e3800e31d4591813303c60c9a102c57312f1078e2b98ab3187617645e38efd2346323a05bcab303be30ec591858307c20ecc0ee83fb03c64bd45e380b714b606e65048c98816f2acc4e089c307c2041c05b81b883c71c7439a8224816f30ec2078199178e020405b959a837306e464741df802e001c0ac83e10ea6270c4e08ab31646078c5bf81df18c20fdc1a184170706488c96382050fd222bc96084f3234a53d49868c8f09f60c9a0efc2c703bd078e5918ab31382270c3a9800707c206ac8ce95d1068a31842df81e3001e1acc6558c9902e23474941871d229a323a0efd64b1955054ea70892f02a5073e003870e83731a7c8d1892f2a05064e5728009170101160cf8735030611fc8a38239008a4dba0a9c59d263e1db4adf870280ab2dec0048ae0802f005c00381b900a9021e3a792f50d4254ec399929d0de61e54043401782a61d3c02a8009000e073c0c9859d2b86005c92b91a3070e24b44eb895511d9064e0c980550012054c0e78a8307ee2c4c57181df032a100c4ac89550e9e459ca9d8b370d22326c59385011659073e952815380aa0426004810880ab054c02a95c3000e16743a791a324ae0e1c0e78017125a275c4e088ec802f005400b88ec839f1d3c8d195c30b3a067c44681cf03a223b410b801d002a029a131cf19207a14c482142498aee36020eccb23063e32ac0eb8c9a82d34f54456884103ba34ac68f4055a86e001c6578ab302a61d3c1f08c3b164606648b38cab02d207649908054847308dc1188390844b07742ae8caa82a7054c659420583ae07bea938c9882a7001c0a981b7837232ba0a9c7a90b0207bc0db8383063e0fdc5918c6102a650dc61d4153a69a066c20690ed11b222b464c8505109a296c0a98ca283df001c0f7800916761ea40f7c1ef000e32ba0f7c1b717e2526421483e10b022c8c63085d903ba07bc3d08625064e296c27f85f9115e1fa46d48c9883df1d7c0db8bf12932318459181dd1382270c00383e115664c4c61d819903b205f401241d9a402471c28441b980122cea0dbc2b903274f6c1fd4153a4e2172c8b641218a0e14146424109800e1f2a076c58d087901e62de8dcc800f064c03c8009000e27040dc400780f2001c1f080ed021206c40f781b6821307ec004926516d2048455940ed81da054c18f40ed80f20024076802524ca001c03c9515005200244e0817c81db01e40048ab3036e0c7c03c8171000e545407691ff043653eca8b85bd0ac21e6436a8009064e5a3c64740ed80f200240768bf107ee042403c800918c2077461d81d914b507e60d8852f050503b615c80ed07f507deb3f832e83df5454004832715665b1c0f0ca9514b507660cc87e08373001ca8a8029269d06de0b9807980f2064e07683f88313111c2bc8465037101e603c81b7286644e459680072a2a064a03cc07903f62cb40039515005206dc10e851d24ca06240ec85950e9e58b494a8b050d42007400a8947129e253449e89150152111c27a80811ca507660c48079000e2cb40fd92650a3a545437787090e0e19fc3648b3d06262cc4593952d156e) (ReplayFast.packedGroup 6 0xe0a177c2ef07050b96172838285db0bb41c142af855e0e0a156c2ad0705096615c8258899b1b3c1c140ef857203ba265c6d107050a0e15c828281cb03941c142b185620e0a15bc77b056d09261248382836713d422385db0a420374860887510f2482c44981b31b650e5e2a089652d8e03e43e782d724750d8624f87708587362c16182bd057635ca161cda3058635a2164c3611f3d098e265826305aa0b5c7608ec70a62398a10ace8f0592375410a82bf1e1614c4803426384c60b845f542c985920e5c5f544cb9baa085416c8f3320f614c484543d5a1023efc169902c87270e4c7c18f4905a63d821d5c3d5075509261ea824885530f5415444c787aa31e21a2c3d50689021e1ea808682530f54094416d87aa05b2116c3d5045903f61ea80fc84af0f5412b44c587aa5232261c3d52d9912fe1ea8a3a82bb0f540ae40cf87aa033a09bc3d5026d0de61ea837880eb0f5403a44bb87aa153224dc3d5093512b61ea892e89570f54359449f87aa477a19ec3d5067912761ea86f2810b0f54042449987aa4f3224ac3d52331124e1ea96de89230f5490c448d87aa4baa243c3d5248912161ea962a88ff0f54aeb447787aa5732235c3d52b25119e1ea91f884830f54120445b87aa37ba0d6c3d5035907a61ea81e888af0f5494a445587aa4702229c3d522f111461ea9208889f0f548eb444d87aa4362221c3d521b511061ea863480570f54015443d887a3f042ff902e887b10f416782dd208110f67e982d71f5110ee15e8e18885f3eac7d1442587da2c8a211c5730ac61dbc0ac441187aa15d43b182092199101e77989071e8d101632a95ba87fb0aac12943679ade374c1b38db887f70f5498f808487f314ec2f143f7a5b600a21fac0412ae5072e4e0800912a9007611a823109a23eea00cc01d011a00640e543ef981a04ce0048b0280330f5400c813287d7066c01843d5938600244ac414d871e05321e8c51b2b310f2e0cc93e2874b1c84465439d95ce0e94004839c876f32540048b2a875708d444b43a9968a002456b43a595d60f8c574439d87d22eca1cbc2bd1cb614c474542c985aa0b2478485311fed047e0a5813f023e51621c9c393059e0b747b243939e860b5c7a74391871e0c6a165d4bb22a20b2a0a8c5150de2042c38382f502a10e3e08587d2871b1644406948324265aa21c5c57b0e4605d4a6043878c461a4c3a8962e86931a8c98442b78bd60adc5d342ff8d26569a129d5790ee50246048960c81ff0b140b1829c8047167407f876d0ede0ee49ac40158046005407484d0841b08341298e0b051a3d3217ed59d06360c5433b83b51ac2006c7bc42fb81f20eaa154d2092639094e1068289050e384a128c2d92059092617f82fd04a2454a11cc01b1fe507b645891e3115e1fa445690ed03ae05c40ca92f12cb65a0a0efd665219e4d9207fc22f0cda072a03dc0ff27b601ea07fc0ff0012318203dc009138201ea0bfc175250501ee2fa807b02b105f69dd884725e901ee49d85f502fa0e1c03d859d0bb200240ef8a5b2cae54dc0798ca309fe07b42a6817f0d3e0384257823910ea21dc0de88af09b2152c9ae4239895e03540bc9681099e111436485450e061cc4983417f82fa00240ef8a5b0bea0e1c3eb88ff115a06f40bf41ed801217d41c3807b2a6e328c27f9657022203cc20e8c0d0b3a57048b5817527aa362445688af0e3a06f43f492f524660e2c13b8383225a1b54a2080e083bf05f42fa838717fa01ea0bfc07b2a6e0024651965701e6323c1dd8c9882fb01ec2ce931f1276005c07f819f001231841a481e5083a0cf405b817f1476470412982c481ff03fc1d985f5070e005c4c0800481ff17d41d9838703be03fc2fa807b0552295c0be41df80f603fc2fa83b3070e05ce154815881ff17d41d980ff070d054eb47899f1b3103fe07f85810ebe17d40ee80091956295c0ac852102a6191c0b981b919324d7445682411946574c3bb923682e703fc3af85f5002e0014ab881530c8e0024655858103ba23fc45788b10d1221b464c868127f24d9406f81670471054e2fa8159001232ac00b800500f6427464c89750cea33e419881ed1af903fe07f85f5002e0014ab8807b00120cbc4e181730d3e054a0b9c009195604640ee83b300f6067c2f981b911fe22bc45887e90d1221b40b9824907524d940b3871d25ea077a07fc5f5002e001403d800901fe296a124c0090492077403d819f0b3a05cc9fc8cf9191e059c2998505228e1c7403992ad237d08e638e82fa83c7521417f41df8b3a451c16282c70086029c00d835b0a561d3487441ab833e085c8d485f303c634540ef40ff87660024197898107d2167460689c301fd04ce007801b047101ee0d585f50266089c03d838e835704cc03d81ab074617d40048a5b071a478c458960101c10e3e425838687170fcca2f413382660e2c0838966826706ac03d85f500122acc2c1813319460e348f188b1109a03821c6c583001230346d08c3a826701ec2fa8133070d04d60838134835717d40d58c75071701ec2fa8387801209f4002944b070b0fa463042058d3e540a071c47b190901ee07185f5044e01ec466884b040a002400b80050c8e09ac4c083a318c207741c281ef16d10e160cc80090fc23262102c07b040a459c1bd4205874601ec102817280f717d40ac85f50012))))) (q (q (q (ReplayFast.packedGroup 6 0x22d473640ed802e072c26584cd04fa17fc17582f1000e139418c829f023e021413b80ed1a81047e003899b02b1043628d81cb0df6132c266827d0bfe1bfc17582f1000e21740a0814b0632043404d8111abba1832086c0170396001c0c594ad04da0214076c2f702b103ae00b81cb0df6132c266827d0bfe002c17582f105ea001c075804110ba57b408681190a3614540a0814b09ca0c640af8e65099603b437f86fb05d60bc40e580071e9635447a88f410b6e056405a8279095a163c11589d10a764432086c2231cca0384153870f01fb035452d40eda4ba125c2b58539066903ae37f86fb09960bac17882f5000e03b428d925d01d503b61118e0b1ea23d04732820d12a103ae13e83b30dfe1bec17582f105ea001c08c851b01d603b4882881f054e0cb2076c8b5054a1ac473f40eb9c323e647ca847d0fad027e005804505d60bc417a8007013e09f41d980eb0eea408407682210446071408c8e431f6e0a1c1958823103e200c8828229202622d475f40ed808a3dd2075c2f1008a3c9c24840df8f320562061c6f90396001c06186a101fa0562061c1cb000e037c242860c813f072c003809f01860564256868b010a1c6c3c1827c8187027c26581cb28fe021413e81cb000e11349bf8158813f132c26681cb23a611440cb827c80ab3f9406f4053851a3ee2005c00b00f6072c00384cb06f21c3a005c2f50396030c00580eb020e1f32005c0c3033e027c02a94e90be60bc417a81cb000e047c13e85e303ca10545f39537021a03b4088833d00a6025c005411183ca17cc29692db22320f34a1640ed800e178c13e82eb05e2005c0e58491038e133426584b908ce188c09795a3212e0d9c094400b813e001c06182f1008a015408f827d2a6e147c20a811101e62f9c248801700e608e497780a701da3c9c7f283112b92002c2e3411f883a09f2076cbcf17962f6c5208bd48187027c06180ed04f9030e02a804505d60bc400b81cb000e09f40c5841d03ca31d420a831b01861bec23b40c384fa10740038415289e124400b814b1e4e04d4202842280ab09f4293809f0be60bac0e5841d03ca0154b2b819f2a6e164408881290c461e0c239914507bd01560f2841d013e07ec02282eb002e072c003922d2ba206942b184cb023e51cc82483df0e264c1c18d80550185047e003841d03ca48b40d481a52ba20bac17a81cb0b7603b418d83150422105406486fb076a047c0a740ed800e10740f2922d008a041c061c1150412147c7ba409f81861634293827d03ca10742f982eb002e072c04f9657033e12ec0e485bd07be04a41a7835101d904a6265833b010903b60e5833d209203b204fc4cb099a1634293827d03ca10742f982eb05ea005c0e58007245a57440d285710ae606a404f816d0b7a0f7c824818701da104409441878b1a061c1fa8539008254220b6c58d03ca10742f981cb28e6119c9bc868d0dd60c6c0149101094e1b0a061c27d03ca10742f980170396001c2f184cd0996072491695d1034a062c2b185710352027c23386232b460da204fd0bb083a12e400880c302da027c20a436985e2005c248835706d1072685d84cb099a079420e85f305d6005c0e59657033e166c08684b908ce188c375939d0b8e19ec2e4959d07bd04d6377899c808b042409a80070392180c2e285050089072600385f9026a13342798c9514aa0f0c0904135800e072409a8109192904d6084860480ab001c13e813500a918162fc84f305d60bd400386030662042c0a7831b06321c243df841704f9180e2fc84f3099a0f0e0e580070e121a7c23581590efa18720e4c2eb0bf209f409a84f305ea001c30184f70c0a105c193810b2a9a0f0c0e4806e8c0b0bac18d810b064d180e00381cb04fa133426580e10bff11449c745f98de21bbc35a81cb0dd6132c37c80850396001c0ac82a701c2127c0bc833103fa16643b5871d05710eb6ad283ac821304242fbc009039d0cfe350833e8bd705ec01541098212261413e45dd8136053218ec3c308560c721e1c31907860c722ecc6bb2245171e0e582eb2b1202122e1c51b2a39124600b8491181914f625789b30d92054a249c6ef0925129e2c787710a7a129a248c009002e2c0a1fdcc5d00122c421bac37507f503ae10b849101d516d632987048b671bbc38345b18e1e12c603d8cae81cf09f417180e687f72c8c1f2c3e516250ae600382a7002e0f843878caf181a01ec0ba8b7f2826432425841eb857207aa1c1c3fb07050eae1d5838282a305441c142cb85720b2a2d7d43f0705005600a838283c7078c1c145a39bf20e0a017c2b9005d0efe1df83828b3f0ae4907416d82da0e0a2b4c2b91f11159e15c8c248abb0ae457e42b385660e0a0f9c1f3070506ee15c81ba819f033c1c141ff83fe0e0a21fc43f0705156ea7e838285f30be41c144bd897a0e0a256c4ad0705156676583828aa7256c1c1455192020e0a2a6d5f50705152e15c956a8a930ae4865453f8572409229bc2b91d0914d615c94188a670ae48ee452f9a5a0e0a284c2b926010216042838289f70ae48f640af857202ba078c2b901e113c615c949c89d744b41c1447788ee0e0a272d5630705138ea8f838289c34e1c1c1445b88b60e0a26dc2b918b5136615c8d7a89ab0ae48aa44d3857243e2268d0bd07050bce1798382848f091c1c142f585ea) (ReplayFast.packedGroup 6 0x32aa098ce291c35013e08c800d0012013a056c6230c2e02b2097c12f084a2c0a097c00907e6303208fc1b9164d044ea1b8b0a801b003419b410f882e0ba2086cc990a06323a084c4550ed903f60048a2881cf1804469860681bf115427340cf80122cb2016c5110de200b405940bb817640fa035c0cf01be01ac70d40df85a60b5c70f40cf9c6e38841678e4e81770b747d3406b85ba38ba016c10b017600b405586bb0de201ac32693ea8157001cb4f94ba80d714448918706806f1aec3269122805b02ec08a8303060e042c37885112a2a001c11a82af24da00b48f78595043e4b143838037099612fc8b580fb20ae3f8c1ce402d855e02ec18186f10a2208d4016806b019e1a3c14c406ba4da0454055802d01760c0c183810b02261bc4035851101be43ccb02829705320d2409840df843e168c0ff8399049607149a0813081831cbc96f406b81be186ca8a80fb04f20304288800701ce43fc879873d0e360d4c00980e908c201ac70b85431ef5039ea8a80fb04f2144410f8399258a1c1c045873d229601ac1508e1681bf14442b0856f27d102ae01682af0de2144411a80ab019e1d5c18383030a1e037a035cebd20723f24847806b2121037e18383030a221bc427485bb0a2243f430040ab88da02aa067c08508821a6438240ab8d1e09ba016c11506060c1c08586f1046a02ac9f080cf043e1444265813721fa00b41d740cf8a22132c09b9360815749b4a8a811501f60c1c08586f127d64f848a5850b0996144496284590d4e1ba42dd86010b2e02ac06740bb81821bc428880bb019a1c1a067cea31c7e419c52f9064819b14246f640bb8a221bc405d926d056a448c53240c99d8a0b5c74c40bb8cb216d2059c4ef09da157c9f340a180f62baa034c0b900d200aa04fc1e907b9026e61c807b1611024615585d880af09f40d187530122015c21640918016068c3a98ac5002e00042ce8097000e088c0318091047e037a048c1a300162b1403181d11abe0954048857502c6105c9114097845e19b40e8409183460eb4562800b0396357c138845a80c705146af4057879a0d3438a8753034603341d68ac50b3a005c0e5938d235658c403180410a760e04398802b012209cc38a800b0396015a048c5d10cf612dc2204083a0924efcb3540018002197400580830d421c0c38584f30e3a005c0e596c3260e1cac2488007054e07f453e8d89195d000604186a10002025c350800b0e060a640108013012231b407483051abd025e14f801709224ba420393c32091024635080830026448414c829f00165afc38183050a5d020e000871d000e570c041819d236205ec15c81fc810700042ce80910d42072c04180970142091c015809f013502862ce80910016072c05040978396033c177829f012e510c05d809a810700042ce80910d42002c0e5800701060bbc22d86a5295d028614f8d5f012e00ac158827c81070004350800b002e001c13e926d0ab61384123937b03961774041818d0e56147c996409b84fa0ac400385ef0de212d408784d112be03241e385710aca02fc1fc91b081074344050819d2256351a000c0070442265400b80070442088c04d86a1053e091c8a3865d0016072c000818d0e5611fa02bc0830881000613e83b3002e026c350829f048e451caf6865d05de0b8c19f81190b3a06c413c875f0016006c0f3817b0e7e0e1c389871101ce0c3c18694bf0eea4894239911f016600046858d2f1a4e345c02b8cfa816737d46ca8d3d1b6239546834001800202cc1519105103e0cac69b8d01279636aa000cd971b26000467f406b825600d432584c10452452440280090f8e01aa075c29b01d5037e32180de81db12440038223080d037e0848aea80a73ee4029828b1f41030e2038490813f07a413e40459af235341b88df28017002c00b80a3008a027a02ac31b073e0c62022c0c3008a072c00386ff0df20154a5a84850d3e03b405a906c8187133402282f1013e1bfc721902101860a1c7db405580161be400380550e321c5c06f40558dfe011417881cb000e0214339868f00a903b625691628147132c0e595bb0e2a44442c78382813f002c26584cd002e072c04f86ef08a217fca1b83550f31027e00380170016056426581cb095a1dcc3b6858f2b75002e051809f0dfe1bec26584cd00160bac17882f503961244003827d0bfe056407082a70e1e12b40768221156650ec0b78eed1cb23bbc7758ef91dee0a242db40a3813e1bfc37d84cb099a072c00380a304fa17fc07e8159095a538207ec00703961bec26584cd04fa17fc070870f054e002c08f82f50442043407e8e66823f1bfc37d82f10396001c0ac875f095a03b41108f631c1a3d0c4138f6681db001c0ac86ff29c103ae6a4860c8147027c37f86fb0996133400582eb002e072c003827d0bfe03ac11180ed10ba04bc2728319014609b40428159095a4dcc0bc818a81470104051811f04ed04be0e5827d013e1bec1758007001603ac11180ed10ba01040f484cb099a17fc37f82f102220a64186826d025311341ef40ed802e072c37d84cb099a09f42ff86ff05e2001c10680ed02b21834256937304da062c0bc808481db083412e40eb8996027c28d925d023203ac13e83b30dfe1bec00582eb05e20bd4003810d025208840a180ec825308341958823103e200c88282291eba)) (q (ReplayFast.packedGroup 6 0x1c2c34f83b901c257943eb42bd80f62c8a0d2c1a5277a3fea134c37d2ad1045e08b83bc825307a409441e59d4e41bc83687af200900a6936841d2cae07941e783df005216f425e420f9c8a537c70e41f98b3a067c04b41e187c6461a0c0c18103ba083a0c0c3b115b505de0c085ea818b4f6c13e40bf817e03146af40198396006422d4163966a0024654416180120c94579413580121c3c0688b40821b32bc02f831f032a2c8c0eb810d07fe05dc2098c3b026a4b0445688b721da1f649da92f1064e03cc28686f1191e13949648ffd178d04d62828c98821b2c8ca1887f50fd20434657826924c1043659181d719322c8c06a9683026904066068b23048e0cbc08092c519561cf470b8175021a0c9c0b183e918c2078452d81611e7e062c9828d4123060c7c08b8d5483c33034123832f02024b146558a9503f1058e123832f02024b14655810d064e2c8c60681751c2e1cf400390851e6e062c0f0816189f23262080d515048e0cbc0d38c0d064e0404655873d1c2e07e4123832f164648f444790ed0d1213cc0b0831f03ae2a5452d9595084e4ed41ff86d51b6a066c61d41618b2e48f444781bd09e6001c8c18c6107d20dcc6f08c3b13a64ca423186d509ae3262080c247065e17840b0920d048e0cbc0b18c61181a0c7ca1381011875058e0b0951502c60c9a080c1010573545419341018a4e162c0b089d308c61d6c18f810114b62c8c0eb84f3034e430a0b0c1610ebe30345918ab302de162415e96ad05710af66068b23156605bc0038c3b28ee39f46308b5f05730c7c13086de82c31d7c6068b23000e05841f48c612a2a0c9c0b18ab322b651dc5af831f264e0ffc2d741639646460c18f810114b6080c64c410daa2a1444591816303ae0c7c2898a5b2c7604320b1cc990ebe3034591816303f307e45594163952a0e2c11f410d80122acc606816f000e4b14655818b0afa058c63083e929423cbc70b84a10219058e0048ab302c630340b782b882c700249628cab0afa148460683ff2c8a0c7c20c84211876017c3a5816305be06642f487dd1c2e226c2ca92e308c6180410591328573002464c8007005a1444a3892c5281a32ac647810d00b1080e27c8202818b031487342b78b3a0bfa159c1d72b8d016606a85df251e36cc2238058856308c411a84de85570a3c6f840bb87aa02ec16b82cf1f9d071e0e38e988407177c06a85a10a82059c43a85cc8393080c0e442458b2e4a5a006c04f001a285c122800901020f9a151cf1d05260fba14bcb33145613e459742918ca6216a0fac1f5196d0a362e586e9089d0a2e28b959885132bac142c00901a22bd213fc5bb0ba909ce2ce84be84e30a741f7426f80220962050c22301422f0a134c50501c1097eb0c85072b1d08fe11f8a5c84bb08fc52e80091455095e28e870a84ab1b0435a84de848f091cb61424b9e5a3cbc2608e5e848f16540e58456847f08fc52d80090f4e289211fc08b14b508e63608702846f5a7c5b542118522136a104caaf00122a02101ce97057e0b5480341ff8d6a448a0e4ce97057a3a2a0d2ce8d034a3aca0e3d02d05b63e9a02dd00900b640b20dcc131059e10ec70d41b3858a235c1f741b18cb2013412c41a983d646320d2c2bd1d3502b6056844c834709fc8814197818e518c26f40f7ac9a172c376851527a610dc14280f6831b146c8c940618bc201820c3c5870365060e2c7922a82db13f417d40ad8c4e02b20b5c00907c9058e2be83ca82c30fcc212415f82762fba034c23300d1052e26682b2816f105caa8844d07b202dc1a78440826f08dc38a8440823713e412f4115800e0be207bc257098903d6288811502c503463c480d109420a82068c789054200240688b27258a1444279858b0bc2022c2f480cf12a6255c598846502360c7c9068a830b0e01f409b8b0b08121d2c0cc81612406112422587dd0fc620e40de889b10de0e6c9ba83bb0a46149492d86650dae03dc07a88a0826f022c00480d1164e17842c592c509e6033c2888b3102360c7c9068a8300fa04642f691a10ea604dc1d08e2c82371194004840b05ce03e498d87cf03364f6458591a115e503460048b27019e1e241508009166e022c2818447023603440a5832681a315e4223808b01a21c749b2889501be2352068c4af0012022c4ab895312aa15e422385db0b2a140c003923325ea2bcc03f954b14820374434886b01e603e407b80f50196035c06881bd10ee1a2418f80c126ea13249b28db306ba1c3436b86d90c8205ac541411b80122c0c223808b0a060024b2f8a8312a6255c08d814b1662057c18f821906ba067c0798a4100e642c20afc4af0af2111c2ed850308164a4417380f9020a22244348875111e1ff424184c926ca0e94101414b8b2a144497985bb281215bc582906c8237118c232897d064d037e44a887b111e06f422385db29ca046c1dd408b801228a4003815f0b2a576c28e8a9524ce4b1419c85d300122cb44aa8a83063e2cc459b84af0816148415b8b1301164dc434f82050e12364435a9307093e448c06f876b24da10140a0408b80122cdc596808b023e54b469f84f50295058e37880b282bf1e24150414b886640ea0a1c269015a4e7404280d909bd03060428248803f060c06085e10b2e20ac00f934105264a5c9bb41418b7a3eba09bc00915e64ec43654135a272) (q (ReplayFast.packedGroup 6 0x7a6000901683cb000481741db80023e8a0e9c0012059073e0008dfc839b00047df41c78002392a0e1c0011e6107060008fde8377000471741b380023b3a0d5c00107b906860009008833f0004715417d800240720bdc0011c79032600080c904a23ac2064c2e1019105de81f82d51d89055e2cb81cc82ab00041cf82a282a71df40aa40fd81fa296a0a8c00104cd052eb4f808c829328d40ab8aea826f324c52a8b75190a2c045554035806a4b72094c00109bd029601f80a50d464ac2077c4db05c9001600092c50009012e02580ee8243000428e80048223000482f40f78a3a1c1a078c04305560a3c30b825881d70004075949a812b000432a84d9012a17647ed40eb8002071c16782d51cf10256000804709b2195401780ed01e203ac89180950d6e152cb4f851d07f103c6000865509b200bc076804701d6025407886b70a965a7c07783f90a7659e4a5540ed800214ac16182350d761102075c6550bb103960a48092818b051405840c3a896150c03a40bf90860962058c0011f3502ae00081b2814300041b182708133000402381b2812f32bc0908a5a812700041c9409180020012046c001123d001e1668001818a001c000815880a7014c1074089956659dc56a40838d820aa2009d307093e51ac220400bad6e30ea000c0070bee000425881ce8003001c3878009000e0004110849107c20a0c005808301120114009860d03ae08fc10287d701025254657408980020e8a041c007054e020c00385b081070b7497a4075870a2c8a031c455068e0a72020c7150545008602081cb000e018c0f5802f0042195c22086bb1fb615b495783f08043018c0f58041000e01d47ed80212b4624c4b4f40219aa614fc01040758122018a037d6db0315018e020800709be247c03680470096018a036c0bd01dd018e020800712c2008448580ab0a3a095c98b8695026e0a8a020c04109f613c43b6404183761654020405784720b32020c6a104a6197497a4021800e06ca00dc51908b900662738440802f00bc891844f0dc21e62009c2a7021a2aca000c0010036008402040018036000400b80192092004c90995eb0792015c141800b209206749df859d0106018c0e840578036005c00c8021000e088c04140218036005c00c806d2bd60a0c005859d000241249df805703f2001c74e80212886156a036c019002e598c1a1827c80af006400d80170356085c0414045854e2dfa014c06f01d50066014801904fa1d3ca7080170396006c3278499078a4e3c3c085f10002001c14195cf001603dc03a86e10bc659bc2e880b1017e12e200cc27d050600a4036801b0002005c0e58007001649b402b866d00c6024c04e855b003207a406583cf054e1c3c3eb80e103fa05444f2804480af006c000802900ae08bc34e80170002167400d80970ae208bc936800b03e255342ce931f002e000400d865d101a090c0e58007054e1c3c3eb80e102fa0cc40fe81e50e56151c37e827f0881015e02b802917fa002c03681cb000e0f842ad80cb01ca116c38781e901c206741e78165040a07f40b38e3502f501b600d80010b3a005c0e5800f034202348f8921303a2350439587310506002c9a2855a80af00a400d81ab00830a0c02b402984fa123c00d8001000e16740208e9d045e008c98f801703960a0c005926d1abe011caf98277005216940ce81d304461074094869501d500a6005801b000208bc9368d5f091e16740e5872b0e6205dc014930701720c72020c27d002e006c000866d0082030c0e184911e22008c2ce931f0396001c12e80ed25b61074a9b833d254e3ed404c803f1be210c412f80a11fca243419086ff0ab5010600b801b000219b401180070382071402095ed1ab208f408840238396124a00dc76d0046006c13e82830b3a072c0039233090e1a5434f870f054e11349bf81cb0882052c1d580070fae11340058d5f019603844f28331011207f49838224808b0cc404440238eda1a7c13e83c900360a0c0058d5f2d56005c76a8023220e0bdc84b4023802e0a0c13e83c90036002c6af81db0d3e167491983c12d1a3b540008491000e008c13b8df100da551caf981cd087e1bc417e8149008a0a9c19880e080471244003860d0e1e07f405a81751e2a3c1c13d8f0080370a0c005827d000216742488017000e20340a983c12d1a1834387923300460974102801b0eda0ee44e3854503fa02d40ba8f151c120a04783401b9daa00042ce801704ee572400d825b2d4d008e0038001002e04640cf82230045067e13e815307825a3400382830002183400582db0b3a48cc76a819f2616551c13e83c1050613ac37e876c82a7167400081530eda005c4068007138e15142f14153802e072c2ce8487000e0a9c38792330506002c13e800109220e340fe81750eda194c34f844d0fae4dfc220814b01c2054c651417d8922001c0bf8cae8137026c07d417b801212441f0824f191230c41598c90811312441f08175088e02246d9409b874e002403d809b1962103c1fd4001a5ea00049b98573120a1d340be86a126f60adc0e5800704461254141800b0e0609f40bd849f0cba0a64188965682f7001c0a5851e800309f40bd81c525ea0a0c5f3800082f74bd49b9827d0e9a15cc15b801703961d9c14f804d2b56136432e817b0002113424d42dd8506000216dc017000e) (ReplayFast.packedGroup 6 0x16543508279001e0fbc0e5875f00ae000c1b28039014600d425684cb0ed6019caf58405015a4992033c2250c7e4b744038801114e20840d190f5229e070413e830f0409000e02b86a1005602449f59337004216542f6800f2d86072c3af80c701fa036401a84ad099a132c3b58169015a1e1c001818b2096019c29d9139032e48142e88bfb040e00f2001c003038500d604681290e061f440f1400384f20fbc0e584cb015a57ac001827f0df607e4095812d024a093c16894c505bd000e31f800321ea090c46182ed100200d412740d9936e087c11c40c78056024401085950d4214741ac92c504a5015e350802b01224fac0108595001e5b0c0e580e3011a0acc02b8267095a49b4063876b0f0e0364aed80a3136e09ea06cc2710bda03f406c812b023a07340d9825d0bfa590a071c0912d860fbc033827b014603a453e80e3258903a613d80910012034414b8a85039a554c071c5171345036610f825c81475b0c1f781190a3a4b140458a7c80cf412c4db95db212500ae09786a1002209e400783ef03961d7c25684cd0996030c9b983b324da0acc015870901c6028c40b91051006207c887806706be0dac11480e881470acc051835f06d60364074910f104623140a191351e763ce40018f0c8287414c82a863f21e903a678a9135203103663258229100e20044538821221e036434186110cc60a947ff40d99e2e44d480d40a380ce028c219854f01b1038e35083f10ada122c0bc801281b303647ea8f9d0c7a0a94308868281b317047cc863d21e9028e7ca85c11f99019e1598fa91f1e3eb43588663054a205c46286870d0611d431e83f11f4900ae00786a10022030c93682b3039612b49b984cb04f20fbc3af86fb260e05e40c5856d0056019c1718efb080a0b22033c43314fa0ca47808f051e06208c23c83d280570d7c1b5836d005610cc1948823100608a478f95bb1e7900ae78d84051e1d00460078129025e49b406140038c7e43d446088c3220a2004a86800325b9003e00781770022028c033800701961c2c279802b2d860fbc153870f03fa05d4657807b0aee57c402240a38022003c0bb86a105ba019e93682ee8057003c0bb81cb0b1e00ac35086950d160b7440689c7055e151439584408057003c381817908d21db2008c00f02ee072c2ca80110bc248142a386a101b205e423f40118b2a00441dc885b01c500469af85950bda003c0bb81cb051600446ce818b260a3504026806f01d200ac003819d24da00b40338575014619c40ec4011801e05dc0e580110d42036423f874d17f1004600781770022019c16d82dd0ed905061d482850291019e007817703960abc93682e5093e1a540514011a6be0a2c2ca800f02ee0fbc0e58011055e49b415682e501461a543458441018614ac0a0851d01fa00f40338307001b31cc00641419a86040c07e40a38e06095c18580fd018600f2008c2db05ba1daa007c1770996028c2ca8011001e038e1dc82528023028c2ca8177039612b42f0920517f2151a007c141014605dc179814325ce003c008804d01c6491cb6d80fd02060f5c01e40e38282050c973804d0022028c0bb935f0516165417981cb095a5b0c1f7800d24ce16e403380fd0a3a05840458a7d03f2092c071823c8117022c02f4161838e0a3c10781cf14fa130406740678bda0464081803d0a22019a006d5db01fa003410781bb02c229f20a1c1770146072c2568bf88283028c2ca81771bda132c0e584ad0186050c3509373015a1dac93292672b7a05020a1c17707de5b0c051810d1932030c1d985f51bda0bcc3af880d25ce0a2c026833302861eac6558cf911ee05d48828e611e2a22d47864143ad86045e591810d81a2017a051c1771bda0bcc26581cb095a5b0c086880d25ce003c008804301220a9c38780c3195e01ec05183d10cd608fc111811681475b0c07092e7009a20346f683ef0fae05fc0fe858f0a8e441c0518140821b4dcc35096c307de072c04882a70e1e038404480c302de02b4657822116fe04340ca823f0b86323c941803103fa0ffc0fa8179028505de010817680535b0c01484a8815b107493680ad05d10b0e1f6809082ef04bc0484057899a015a064c0c902ee0442041c9db0842020c16142ef81860242149c4d5052501c604a80a08003000403840418002010202bc00100ad069600081a48563000415842a380020a8a098c001026106e600081b880b7000402d41c980020722125c00104950956000825485d7000454940b7800202da0cbc001032d01ae000806a828700040a140c1800203020a0c0010281027e000809e842b000410a40bb800202ea131c00104c50ba60008558802b000400a42e7800210f2171c001085d0076000801c859700041654249800209220f1c00103c5040e000810285c30004405403d800200f2168c00105a10b7e000872485bb00042a942db8002154216ac0011d250b3600083408587000487842b780023792159c0011fb50aae000844285530004757428f80023922141c001200d0a06000902a84ff000479a427d8002414213dc0011dfd09c60008d7284cf000473b425f80023ef212ec0011e91096e0008e1e84a300047d9424f8002397a121c0011e1508f60008f2c8473000477a42258002413a10bc0011e25083e0008e06840b000482641f980023cba0f8c00107b5)))) (q (q (ReplayFast.packedGroup 6 0xa4051847b01a7073c15f819e81470aa415f8282814300dc1598659014100de01b803d0242053c1858708807b0b5407e803d0206034c159830305d6028a069c0fd1c4a034c08186ff034a024428b811f2216036423e81270551034e0dd81cf0646034c06b8b1881b306ec06c81e481d306ec16c81ce81cf15842b7950a81c705ec128828702f9037e05d82d308f6097a06cc47d050100062528001023d033e64c8b2304c22dfc06781190b42080c0b3837b001203f40fd80d9044606dc28293d50aee22b40f690ed15664d342cd9177187503661bd852103ba00240168517064e259408d86c90ef616cc65b40cf805a0c9a059c2cb03c502c65928ab519b6064c0b884472a5d02be5918c9917ee2aca053c7050616001a016ca65005a029c06f402d8a224fac37c80b3021600b405780b104160364159815f01be16ec06784e881bf14449f586f9016602bc08580b10416039a06cc51127d61be4059810b015e02c410580e70a224fac37c80b301620c3401680af04164b14a8a85bb0b7a16fc27485710ade036413481ab1a6103669f586f90a2216ec27480af016602c4105810b019f4d8c10f40c7826206e412d82bb033d02c6063851127d61be405780b10bf616ec1ca916d043d031e06380b1014e4fac37c85110b7613a42b880af0bf60742063c511016216ec37493eb0df2142c32680c70d4e000c9f585110df202cc057815f0b7613a42b785fb005a0ddc15940c7a7d6144437c80b3021614449f586f9016602bc0af80b1014e16fc2de80fd005a07c406380c30205031e0f882b302060dd46cf40a7a7d61be428885bb09d211bc057850b01664b1409f80a7018e071498440c7852a031c05540a78a224fac37c80b3298a02bc09f85bb09d211bc28580a7008600b415940c78d420a5487282a281631444300855f01ea553407340af8c12181c2af8d24815b08cc11880a39a920a6c03b40a183fe1c2204ec32f076e1ea464c408b8b1e52a40554079835a1d0a03ac67f0d4255f403b40718afe175c8e8406f806a48142de915880bb077c08f40578a8208ea013c90d00ed007e01a8b7f006a009c9328a9501fa44e45918247023e075c15c8203192e05b4619915b0eb6373400f81a6804f54545918035023e0174037821f16fe0c9c2cb80fd004e091c02b816319a205b43d685a12af630da02bc0fd00ae3262037cb23048e047c54a8b690572326454a806702e22aca033c4f50a790176a8a8b23048e047c02e8a9516d20c9c64c94fb0ac2147430385bd0f321b5454a824700825a3c0b88ab080bb00d45bf9515064e03f45918027048e047c02e8ca900ae325a02ec11f08ca2c8c07e81d7004e00d40b68b0100ba1eb42ab85a100ae01cc0c8816702ae082202ec0fd2a2a047c09b8c33243a1d6c03c405781aa1504223887529c90106a7d851d0312158430386d5246100d601a80572a2a00ac123811f1966326419385850bce11940208cab19f2062436a93dd18761d1c02e8cd915650176290819925b21372020c101039607ba01acb23005700240898009006a047c02b805d150654541938955008210043a3819900c22f8c514802b2d7a1f742d685ab108207840f7813280c3047c23285e7165a13d42c28b372a5a148447e889b0ec24e6a02ed515064e2cb410c835d152a44e40798a29166e290403980df0d35015e02b8009006a1d7c3e54041a7b601040048b128083010452d8c6100ba015a020c11f18c201048c18057857a32ba020c119157207dc8ad951512ce03cc5598c3b0b520c9a01cc0af012500d621496f500122cf2015c199240500a60e981bb08f60a02010c0210a6e0aca010c1eb06b600840f5835b0141008604a82a2802305541cf8070801f04ec058400d88e209d433e4003801a1a2c34a869f001e072c001808d05660bac35d8529093e110400885ed0b2a00b497192c50ede01040c58d41037e4e92008c091001e000c15983ef002200841f683e324da2c4a010c00f00060acc008800d05d61a7c1f78b19162e2c7c28080eb24da01d2008c3ef00120fcc1f4926d18c1000e006868b0d3e000c00783ef0396032c0088009004202441f983e9195e047c64c8c6100f614049368b7f0afe0b740eb817f0dfe02142f28cab0e560dac1b78fd08043002434f811f19321a7cb558595004200a4015800907de32ac0ba84471e4900ae982806f212500a696285e11aa61bfc28e81d505b5004600196c300220994b61828880232c8c00680290022033a014c69f023d0046007800d1646004434f96ab00065b0c0148963054e03f403f95e5064a1bfc71981152a5900a6b61811901165b0c153401187de0084161400d82ee072c00684ad0d2e5b0c38783ef0022003c061926d0566032c0048caf00f62dfc0148ab302de160c92691c729f100a600483ef195e01ec5bf96c300be3264001800f24e630ec0fa819b2bf200c452d811f013a146c0144011812200340e584ad0d2d0036001800f2d860fbc04681290e061c2c00882ad06121bc404882570a2e0454849944305c200340a04003801e1a8401580910042000c12b80348007003c01580390006076c04880210b2a1a841f781cb095a1dac02b92c502f2145c042826d0536147403040578316101410b836503d100e6015809100421654350800f2db606bc1fe8034800700ac04893370042) (ReplayFast.packedGroup 6 0x1c02481590036159a00ec1590042007497a84d30d8a06c4883821503f9007604a801c8043003c0ac401d803a056400187350122008434f86a109b6442405a81c880430564001872d08d21b2400e873503fa1c74048870909e6008435b80e126be009408f80b525da032c0e4402580064a8c396846906fe08c439991a513b2010c078885d06324e7404f83f7085500860ac80030e66448a00ec15900061cb43998235260e176400cc159000600143818013056a0042009c23102b2000c048801d00261a84345822d01de006439683750491006600e801302b21a84077822d000600846e2804d00a20062010c01d00260564350860d0d3e047c33f823100060964157849f04e60224040802102ce458c0fe80e11b3614040db402182b2007400986a10d3e08c40018259055e09cc24f81830042007400981590d3e060c22f81fd0d4208c40018259055e1a2c11680ef0492127c1568025058e0d1c07d8f2320ca14c4835402588560c0403c402181120ab40ac869f000612341a2800b033207f4044870f016a2d5a00ec29102b1006e32e80be8033441c13181fc802708c40ac80030026006400d87030dd6042200dc0cd04de37b200cc6290031004e00192f525461cb400980198d7611fa008c2310ca6004200bc2310211005632680118d16005a007c0030566004400a800f025208dc26595f304e600640db822700360074ac1815c803b01dc958820c803703f405286ff0d421a7c08f804f0a0e390a00cc2b3001e00440018129046e132c00a8595097d00562b48014802f115424f80188023007400782b30252005c00d864d0df20084a1b93db02a6009408f81cb098a11041ff867322f60c642de813b0c0e0042012c1290df2003c15986a308d601dc119964f130204e40a8402182520acc00e801700361be406582a102b200b454a855524ca0c7c0128021023e4d1c09d831b07fe2c8ca8983a280430cbc2bd82a10041006e19780cb0e121bbc37882a102b22a542aa92650ada00942bd801b023e00860588745064e2acc0c38c98803756049a34017803a003c15981290006005c08f8d910d3e4dc40c685990dde006c22a8360803702b40a292e3004d005e00e800f056604a423a80170c9a1a8437c807700360084119964f02a204ec4c092e327b6009e15389c0804304a437c868b0d421934001808f001e1154242849f04e61104273852b00c6008413b808b1ac1008618c8317020e10aa00dc003007e04e442e964f04e602a200bc2b308ea000c00e800f0e121bac00d803f002e08cc0ae822b00c900761598129028e1bfc00d401182b202743e5843904d606dc1f5831e801f04a4310862d0c5202141598011001e0072008c01104aa0c6c20f80208023007400882550c420acc09484cd0a6a009c13b8038804f095401480372ace18a4013801d0c322a542aa92650e7202aa01cc00f063100de01482552ace0562014c01d0022095431082b30252051c09e8319099a147429a81592b3e09da013c62d0c5204a431082b3004e14dc04240278c4218b4314825502520acc023801d004e0e4420f8085004300440108128804f009c0ac862d025218a431080850bda095415980470c5a00741c78319002204a435b86290c42186407685350a66008413b809f0a3a17841ab855d043a227a013c12904aa0acc023862d003a0e3c18c80110c42133429a8277018a567a00ec12905665a7c2664011803a095415994c506320c6c09480110999007631486210c3218b426381290036501c013801d099a1bfc0ac92c50351009e12a82b3004e0a7407f82c500aa011c31680b9071e424a013d40700ee038c12a86210c320acc06180b7082e079c18b831b013201a200ec07701c604a400186290c4218b408783750109006e14f805300ed005e14c8026800b0234094800500d602f400b859e800b04a404680bd00960014094808d017a006a002c073000200141ba8129011a02f400e87350e6e1cbc0a584d512c200a408f814b0562056428d86f7105a4e3a014c08d08f6039405d401d80e60004002801d011a00a4252851b2d3d00a6094808d017a1a7c8728292803b047c23d80bb0072023200dc4d50589005e0a28092800b0adc16b82b7059e3f2a000c017003a00042b68005002e0074000803707e1000601e801d002e024428e80010df2006c02482111a46152418c401b812200f428e801d0002193402d811f0bb200a406382cd003611ec15d825e80b7005c048803d0a3a007496285372cf2550cacc81a9015500f6b4f8016806f145c048401d802e5a7c0908707002e00dc094801d060a054401e8f4500ed00f605e804a806f00740908017006e31b4269403780023d1426d401d8242044400b811f003a01248858029058201b400d819e803b047c00b806b0176007424096ab05cd0076035811101be00a200dc28308f6068200bc091002e147401e4017803a047c00d8017022203a4064802908f60b64154401d802e001c01e805b1a85006e00b808d007a014432f801d0036024200ec01d002e0234269803d029e1a8c053401d802e442c0464017806e0acc00b910b002e047c01b801d034a0364051847d01a5005e00b805b807a1464048401d8dfe005e05080370566196401e801d03d602449628a950626016c08f869f0d46039c39c81b1002e08541c4405b80b6)) (q (ReplayFast.packedGroup 5 0x400493db019e3182006c0010012007a005c0010012002c0378c3a801700d4019800100122acc0cc8247065e00d42c981190396326406a800b195614849a187e116ae1f742d381dd088a106c63084631096259c04191bd0bfa583ca33894a80174abc01a40018002003418f800b00be00d49a38004801b2c8c09a800d161600040078b3b048e00b49a3832f064e2cb408f913902da2cdc02080fc801700445914001801603f4009800080172c8c005805f002a04640688222802b000410c800480270874002400b800a000410c831f1646072c01693db064e2cb40058b12801f17d40024001950600345858b23001e2c4c200801302d600040398005022e091c1978d831dd2478c18f8855043610d419180fc8027001459181cb022e0054015801306f1005608b8247065e00b419386ef001a2c2c3a38a830332072c10f815324ca147407b806126e20212009c5170a9900460688004801f003c18f8b23000a084c086400f964607ec11093db021900360028b23286e0432005c403152a03f407c81051bb21fe444383bb023e481428b85bd2a76054c3ac8085077d001e8f19141266206d2002c00527b606dc00387cb001601ec002943701fa001c048832f0f9626040db8581001209ac6308b7f081a066c46c809709fe0904193400b800a4f6c002800d0872001c3e58009065e02444c081b704d6002c2c0831f064e31840cd840d11b213dc04e400da86e0012005c6ed290249c428a87070c9a0a32003c005000e26143a791a32d865bd40488375039600d41108457010e157c2b1807700161db43968733001e1bdc9e893670b96173c186847f001a577438486f5045e0dfc6e296c505e6147c0b2814c801f5b0c3b6873302121b84261400b82a6114a003c023000b0564003876d000a001c0db800f02b2000c39980e10016127c39a81fd0e3a468c02e400f93821e9c506400b8c52133423f400781c20564350860d0d3e047c33f800301221c3c1538261000e26040db85010afe01c4458886d0016328c00780fd2a9a45b4231846f0b7612d424184ab0245003e0db81590d3e047c387807b008a01c4458886d054e06042bf85010d42183433f807f00ea12248d781232c96026a005c11f0afe1404232815b0906020409181730745001e153870f01c2056434f811f0d161a8434a8005000649b4271800f001608c4008844d0dca07cc21f804507fe066c0188cae800b05640018091000e08d400286bb002600541ba4013800e001435d823502b2000c084802f000b001c0ac8003000a006400986c10dd6004400b400782b2000c00e82b10252001c12686a125ea1cb423f40078252) (q (ReplayFast.packedGroup 4 0xc9c0038a9524ca2acc655817100ce002e250811e800f002c02f80010012072c197800f195e00b41938c99000e147454a8ab3258a32ac0b88555063e4cf4934806718c20fbc08f800d25a2032c06d85bf0a9a4dc493680c106960aaa003c0fd000e0004004800f195e002c64c80d5005a0c9c197805f063e075c2a085a10f5a080c3f3887502ce01cc65596832d0214842bd8ab3088a33e42cb8517048a128c61d846321d5001e0008009001e32bc64c802d064e03f427c80d5095e098400385bd0bc232ac009811f268e145c10c8ab3002a133c36480170fd65a0c0ee8c6105d25a7c064401782e203f48f1818f27ca01da00ac001001232ac0b88c9901aa0cbc43c887f23c6224c3f88a9b031e27a4b418c3b00ee385c0ee94a518c1004e0008009001e32bc64c802d064e004627c80d501ba02bc2598058800f0004004800f195e3264016832701fa13e406a8261065e48349028ab3023e162403e8bf7253232ac222896102ce001c92d886910e206f43dd937507762a6c0c786d501e630ec96a8076800f162c03e84f9095e19fc003888510f24dd410084ce8017001400080090016007a006c001063e00245599265202232aa005c00b01fa1464000800903962a54a8b92af19322acc18f8cab2022544c06d83ff0a9a1272005c00d0016) (ReplayFast.packedGroup 2 0x1c002800b000200240038005001a576c01683270006003c6558c99002203f2007c5950bc22fd439a9205030a466c41595450165003618f80070ebe00142fa800100121eac4528825193200b4193800d01fa015c3d683970652128401d400d800200240028c99005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35093 : (runProg 6 (evenMask 217) (s35093,get4 s35093 0) p35093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1855 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 30] [40] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  intro h16 h28 h62 h64 h78 h87 h88 h92 h96 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35093 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R Z7576 u88 88),(R u1 Z3 1)⟩,⟨(R Z748 u16 16),(R (R Z4721 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1573,(R (R Z5596 u62 62) u126 126),Z1573,Z1573⟩,⟨(R Z2482 u128 128),Z6725,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z161,Z3680,Z7783,Z161⟩,⟨Z995,(R Z4915 u78 78),Z995,Z995⟩,⟨Z1856,Z5751,Z1856,Z1856⟩,⟨Z2648,Z6944,Z2648,Z2648⟩⟩,⟨⟨(R u87 Z329 87),Z3984,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1185 87),(R Z5101 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2060,(R Z5984 u88 88),Z2060,Z2060⟩,⟨(R (R u120 Z2887 120) u128 128),Z7195,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z500,Z4278,Z500,Z500⟩,⟨Z1343,(R Z5276 u96 96),Z1343,Z1343⟩,⟨(R u43 Z2248 43),(R Z6356 u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u109 Z3147 109),(R Z7365 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3546,(R (R (R Z7646 u28 28) u88 88) u92 92),(R u65 Z28 65)⟩,⟨(R (R Z826 u78 78) u96 96),(R Z4759 u78 78),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1614,Z5651,Z1614,Z1614⟩,⟨(R u113 Z2511 113),Z6789,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z187,Z3724,Z187,Z187⟩,⟨Z1042,(R Z5002 u96 96),Z1042,Z1042⟩,⟨Z1884,(R Z5771 u96 96),Z1884,Z1884⟩,⟨(R u120 Z2672 120),(R (R Z6992 u28 28) u92 92),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z359,(R Z4082 u96 96),Z359,Z359⟩,⟨Z1213,(R (R Z5154 u78 78) u96 96),Z1213,Z1213⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6069,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2956,(R (R Z7248 u28 28) u92 92),Z2956,Z2956⟩⟩,⟨⟨(R u107 Z547 107),Z4480,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1401,(R (R Z5312 u62 62) u126 126),Z1401,Z1401⟩,⟨(R u45 Z2299 45),(R (R (R Z6456 u28 28) u88 88) u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3263,(R (R (R Z7424 u28 28) u88 88) u92 92),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,(R Z7678 u88 88),(R u65 Z63 65)⟩,⟨Z906,Z4837,Z906,Z906⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5679,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2527 49),(R (R Z6841 u28 28) u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3793,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1099,(R Z5033 u102 102),Z1099,Z1099⟩,⟨Z1956,(R (R Z5805 u62 62) u126 126),Z1956,Z1956⟩,⟨(R u113 Z2720 113),Z7018,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z386,(R Z4132 u78 78),Z386,Z386⟩,⟨Z1280,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1280,Z1280⟩,⟨Z2203,(R Z6172 u16 16),Z2203,Z2203⟩,⟨(R Z2998 u126 126),(R Z7294 u16 16),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z593,(R (R (R Z4582 u62 62) u96 96) u126 126),Z593,Z593⟩,⟨Z1493,(R Z5376 u96 96),Z1493,Z1493⟩,⟨(R u109 Z2319 109),(R (R Z6533 u28 28) u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3359,Z7456,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R (R Z7738 u28 28) u92 92),(R u65 Z116 65)⟩,⟨Z944,Z4873,Z944,Z944⟩,⟨(R Z1782 u102 102),(R (R (R Z5715 u62 62) u96 96) u126 126),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2575,Z6910,Z2575,Z2575⟩⟩,⟨⟨Z273,Z3860,Z273,Z273⟩,⟨Z1115,(R Z5068 u78 78),Z1115,Z1115⟩,⟨Z2029,(R (R Z5850 u62 62) u126 126),Z2029,Z2029⟩,⟨(R u120 Z2815 120),Z7139,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4216 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1313,(R Z5258 u96 96),Z1313,Z1313⟩,⟨(R u107 Z2229 107),(R Z6264 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 Z3063 64),(R (R Z7334 u16 16) u88 88),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4645 u102 102),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1519,(R (R Z5415 u62 62) u126 126),Z1519,Z1519⟩,⟨(R u109 Z2356 109),Z6594,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3434,(R (R Z7522 u28 28) u92 92),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3498,Z7599,(R u1 Z9 1)⟩,⟨Z755,Z4728,Z755,Z755⟩,⟨Z1579,(R Z5611 u96 96),Z1579,Z1579⟩,⟨(R Z2486 u128 128),Z6757,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z166,Z3688,Z7791,Z166⟩,⟨Z1002,Z4925,Z1002,Z1002⟩,⟨Z1863,(R Z5755 u96 96),Z1863,Z1863⟩,⟨(R Z2654 u56 56),Z6962,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z335,(R Z4020 u102 102),Z335,Z335⟩,⟨(R u87 Z1189 87),(R (R Z5128 u78 78) u96 96),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z2075 u56 56),Z6016,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z7215 u88 88),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4308 u62 62) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1353,(R Z5289 u102 102),Z1353,Z1353⟩,⟨(R u43 Z2252 43),(R Z6404 u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3211,(R Z7399 u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3553,(R (R (R Z7650 u28 28) u88 88) u92 92),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4766 u62 62) u78 78) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u87 Z1618 87),Z5658,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2515 113),(R Z6806 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z191,Z3741,Z191,Z191⟩,⟨(R Z1068 u23 23),(R Z5012 u96 96),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1888,(R Z5776 u96 96),Z1888,Z1888⟩,⟨Z2681,(R (R Z6997 u28 28) u92 92),Z2681,Z2681⟩⟩,⟨⟨Z366,(R Z4090 u102 102),Z366,Z366⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5164 u78 78),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6077,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2969 u62 62),(R (R Z7255 u28 28) u92 92),(R Z2969 u62 62),(R Z2969 u62 62)⟩⟩,⟨⟨(R u107 Z556 107),Z4496,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1408 u92 92),(R (R Z5350 u62 62) u126 126),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2306 45),(R Z6464 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3283 64),(R Z7429 u88 88),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3602,(R (R Z7691 u28 28) u92 92),(R u65 Z67 65)⟩,⟨Z922,(R Z4849 u96 96),Z922,Z922⟩,⟨Z1743,(R (R Z5691 u62 62) u126 126),Z1743,Z1743⟩,⟨(R u49 Z2531 49),Z6849,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z244,Z3800,Z244,Z244⟩,⟨Z1103,Z5041,Z1103,Z1103⟩,⟨Z1964,(R (R Z5816 u62 62) u126 126),Z1964,Z1964⟩,⟨Z2734,Z7044,Z2734,Z2734⟩⟩,⟨⟨Z394,(R Z4156 u78 78),Z394,Z394⟩,⟨Z1286,Z5207,Z1286,Z1286⟩,⟨(R u43 Z2210 43),(R (R Z6196 u28 28) u92 92),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u43 Z3016 43),(R Z7298 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z609,Z4596,Z609,Z609⟩,⟨Z1497,(R Z5381 u96 96),Z1497,Z1497⟩,⟨(R u109 Z2323 109),(R (R Z6544 u28 28) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3380,Z7466,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3652,(R (R Z7744 u28 28) u92 92),(R u65 Z126 65)⟩,⟨(R u87 Z967 87),(R (R (R Z4881 u62 62) u102 102) u126 126),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u107 Z1815 107),(R (R Z5723 u62 62) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2588 49),(R (R (R Z6922 u16 16) u28 28) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3875,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1129,(R Z5077 u78 78),Z1129,Z1129⟩,⟨Z2043,Z5856,Z2043,Z2043⟩,⟨(R u120 Z2819 120),Z7161,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z460,(R Z4224 u102 102),Z460,Z460⟩,⟨Z1317,Z5262,Z1317,Z1317⟩,⟨(R u107 Z2235 107),(R Z6302 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3092,(R (R Z7341 u16 16) u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u109 Z664 109),Z4672,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1525,(R Z5446 u102 102),Z1525,Z1525⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6640,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3452,Z7531,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,Z7603,(R u65 Z20 65)⟩,⟨Z774,(R (R Z4732 u62 62) u126 126),Z774,Z774⟩,⟨Z1588,Z5624,Z1588,Z1588⟩,⟨(R u49 Z2495 49),(R Z6770 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z175,Z3708,Z7806,Z175⟩,⟨Z1019,(R (R Z4950 u62 62) u126 126),Z1019,Z1019⟩,⟨Z1873,(R Z5760 u96 96),Z1873,Z1873⟩,⟨Z2662,Z6969,Z2662,Z2662⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4044 u62 62) u126 126),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1193 87),(R Z5143 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u120 Z2083 120),(R Z6040 u16 16),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u113 Z2921 113),(R (R (R Z7228 u28 28) u88 88) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,(R (R Z4362 u62 62) u126 126),Z512,Z512⟩,⟨(R Z1357 u92 92),(R (R Z5296 u62 62) u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2272 107),Z6420,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3237,(R (R Z7413 u28 28) u92 92),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3560,(R Z7656 u88 88),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4783,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u64 Z1634 64),(R Z5663 u96 96),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2519 113),(R Z6821 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3760,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1076,(R Z5018 u96 96),Z1076,Z1076⟩,⟨Z1913,(R Z5782 u96 96),Z1913,Z1913⟩,⟨(R u49 Z2694 49),Z7003,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z375 u16 16),Z4104,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1227 u56 56),(R (R (R Z5176 u62 62) u78 78) u126 126),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2175,Z6096,Z2175,Z2175⟩,⟨Z2986,Z7260,Z2986,Z2986⟩⟩,⟨⟨Z565,Z4512,Z565,Z565⟩,⟨Z1412,Z5362,Z1412,Z1412⟩,⟨(R u45 Z2310 45),(R Z6476 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3322,(R (R Z7434 u28 28) u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,Z7702,(R u65 Z71 65)⟩,⟨Z927,Z4858,Z927,Z927⟩,⟨Z1755,Z5701,Z1755,Z1755⟩,⟨(R u113 Z2551 113),Z6853,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z260,Z3817,Z260,Z260⟩,⟨Z1107,(R (R Z5054 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1969,(R (R (R Z5826 u62 62) u102 102) u126 126),Z1969,Z1969⟩,⟨(R u120 Z2773 120),Z7086,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4168 u78 78),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1299,Z5246,Z1299,Z1299⟩,⟨(R u43 Z2216 43),(R Z6236 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3033 107),(R Z7304 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z615 u92 92),Z4620,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1501,(R (R (R Z5395 u62 62) u102 102) u126 126),Z1501,Z1501⟩,⟨(R u109 Z2328 109),(R (R Z6560 u28 28) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3393,Z7477,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z139,Z3660,Z7769,Z139⟩,⟨(R u87 Z979 87),(R (R Z4892 u62 62) u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u107 Z1830 107),(R Z5731 u102 102),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2604 113),Z6933,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3884,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1139,(R Z5083 u78 78),Z1139,Z1139⟩,⟨Z2048,(R (R Z5866 u62 62) u126 126),Z2048,Z2048⟩,⟨(R u120 (R u87 Z2823 87) 120),(R Z7177 u16 16),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z472,Z4241,Z472,Z472⟩,⟨Z1327,Z5267,Z1327,Z1327⟩,⟨(R u107 Z2239 107),(R (R Z6312 u28 28) u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3102 u92 92),(R (R (R Z7354 u16 16) u28 28) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4687 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1533,(R (R (R Z5471 u62 62) u96 96) u126 126),Z1533,Z1533⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6664,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3458,Z7535,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3522,(R Z7636 u88 88),(R u65 Z24 65)⟩,⟨Z810,Z4750,Z810,Z810⟩,⟨Z1610,(R (R Z5641 u62 62) u126 126),Z1610,Z1610⟩,⟨(R u113 Z2507 113),Z6780,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z182,Z3715,Z182,Z182⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z4989 u62 62) u126 126),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1879,(R (R (R (R Z5766 u62 62) u96 96) u102 102) u126 126),Z1879,Z1879⟩,⟨(R u120 Z2667 120),(R Z6976 u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z353,Z4056,Z353,Z353⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R (R Z5149 u78 78) u96 96) u102 102),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2093,Z6060,Z2093,Z2093⟩,⟨(R u113 Z2937 113),(R Z7234 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4464 u62 62) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1384 u28 28),(R (R Z5305 u62 62) u126 126),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2276 107),Z6444,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3258 u128 128),Z7418,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R Z7665 u88 88),(R u1 Z43 1)⟩,⟨Z883,(R (R Z4797 u62 62) u126 126),Z883,Z883⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5667 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2523 49),(R Z6826 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3765,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1095,Z5024,Z1095,Z1095⟩,⟨(R Z1939 u102 102),(R Z5793 u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2713 113),Z7007,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z380,Z4120,Z380,Z380⟩,⟨Z1275,(R Z5182 u78 78),Z1275,Z1275⟩,⟨Z2199,(R (R Z6132 u28 28) u92 92),Z2199,Z2199⟩,⟨(R Z2993 u126 126),Z7273,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4552,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1477,Z5372,Z1477,Z1477⟩,⟨(R u109 Z2314 109),(R (R Z6494 u28 28) u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3328,(R (R Z7448 u28 28) u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,(R (R Z7734 u28 28) u92 92),(R u1 Z91 1)⟩,⟨Z932,(R Z4865 u96 96),Z932,Z932⟩,⟨(R Z1778 u102 102),(R Z5710 u96 96),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2555 113),(R Z6901 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z265,Z3825,Z265,Z265⟩,⟨Z1111,(R Z5061 u78 78),Z1111,Z1111⟩,⟨Z2018,(R Z5836 u102 102),Z2018,Z2018⟩,⟨Z2804,Z7119,Z2804,Z2804⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4184 u62 62) u78 78) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1305,(R Z5250 u102 102),Z1305,Z1305⟩,⟨(R u43 Z2225 43),(R (R (R Z6256 u16 16) u28 28) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3042 107),(R (R (R Z7322 u16 16) u28 28) u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4632 u102 102),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1515,(R (R Z5401 u62 62) u126 126),Z1515,Z1515⟩,⟨(R u45 Z2333 45),Z6580,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3399,Z7492,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z152,Z3674,Z7777,Z152⟩,⟨Z989,(R (R Z4903 u62 62) u126 126),Z989,Z989⟩,⟨Z1849,Z5737,Z1849,Z1849⟩,⟨(R u113 Z2616 113),Z6940,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z309,Z3890,Z309,Z309⟩,⟨(R Z1143 u88 88),(R Z5093 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2053,Z5953,Z2053,Z2053⟩,⟨(R u120 Z2867 120),(R Z7185 u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z488,(R (R Z4248 u62 62) u126 126),Z488,Z488⟩,⟨Z1339,(R Z5271 u96 96),Z1339,Z1339⟩,⟨(R u43 Z2244 43),Z6328,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3119 45),(R (R (R Z7360 u16 16) u28 28) u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z697 u16 16),(R (R Z4702 u62 62) u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R Z5497 u62 62) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R Z2457 u16 16),Z6696,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3464,(R Z7572 u88 88),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,(R (R Z7588 u28 28) u92 92),(R u1 Z4 1)⟩,⟨(R Z749 u16 16),(R (R Z4722 u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1575,(R (R Z5606 u62 62) u126 126),Z1575,Z1575⟩,⟨Z2483,(R Z6732 u16 16),Z2483,Z2483⟩⟩,⟨⟨Z162,Z3682,Z7784,Z162⟩,⟨Z996,(R (R (R Z4919 u62 62) u78 78) u126 126),Z996,Z996⟩,⟨Z1858,(R (R Z5752 u62 62) u126 126),Z1858,Z1858⟩,⟨(R Z2650 u56 56),Z6950,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u87 Z332 87),Z3986,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1186 87),(R (R (R Z5125 u62 62) u78 78) u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2062,(R (R Z5992 u28 28) u92 92),Z2062,Z2062⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z7196,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z501,Z4294,Z501,Z501⟩,⟨Z1350,Z5282,Z1350,Z1350⟩,⟨(R u43 Z2249 43),(R (R Z6364 u28 28) u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3150 109),(R Z7366 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3547,(R (R (R Z7647 u28 28) u88 88) u92 92),(R u65 Z29 65)⟩,⟨(R (R Z827 u78 78) u96 96),(R (R Z4760 u78 78) u102 102),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u87 Z1615 87),(R (R Z5652 u62 62) u126 126),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2512 113),(R Z6794 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z188,Z3733,Z188,Z188⟩,⟨(R Z1063 u23 23),Z5007,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1885,(R (R (R Z5772 u62 62) u96 96) u126 126),Z1885,Z1885⟩,⟨(R u120 Z2673 120),(R (R Z6993 u28 28) u92 92),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z360,(R Z4084 u96 96),Z360,Z360⟩,⟨Z1215,(R (R (R (R Z5155 u62 62) u78 78) u96 96) u126 126),Z1215,Z1215⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6072,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2962,(R (R Z7249 u28 28) u92 92),Z2962,Z2962⟩⟩,⟨⟨(R u107 Z548 107),(R Z4484 u102 102),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1403,(R (R Z5325 u62 62) u126 126),Z1403,Z1403⟩,⟨(R u45 Z2300 45),(R Z6458 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 Z3270 64),(R Z7425 u88 88),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,(R Z7683 u88 88),(R u65 Z64 65)⟩,⟨Z908,Z4840,Z908,Z908⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5685 u62 62) u102 102) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2528 49),(R (R Z6842 u28 28) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3794,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1100,(R (R (R Z5034 u62 62) u102 102) u126 126),Z1100,Z1100⟩,⟨Z1958,(R (R Z5809 u62 62) u126 126),Z1958,Z1958⟩,⟨(R u113 Z2725 113),Z7022,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z388,(R Z4142 u78 78),Z388,Z388⟩,⟨Z1281,Z5196,Z1281,Z1281⟩,⟨Z2204,Z6176,Z2204,Z2204⟩,⟨Z2999,(R (R Z7295 u16 16) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z596,(R (R (R Z4584 u62 62) u96 96) u126 126),Z596,Z596⟩,⟨Z1494,(R Z5377 u96 96),Z1494,Z1494⟩,⟨(R u109 Z2320 109),(R (R Z6534 u28 28) u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3373,Z7457,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R (R Z7739 u28 28) u92 92),(R u65 Z117 65)⟩,⟨(R Z957 u23 23),(R (R Z4874 u62 62) u126 126),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1784,(R Z5716 u96 96),Z1784,Z1784⟩,⟨(R u49 Z2576 49),Z6913,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z276,Z3861,Z276,Z276⟩,⟨Z1126,(R (R (R Z5071 u62 62) u78 78) u126 126),Z1126,Z1126⟩,⟨Z2032,Z5851,Z2032,Z2032⟩,⟨(R u120 Z2816 120),Z7140,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4218,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1314,Z5259,Z1314,Z1314⟩,⟨(R u107 Z2230 107),(R Z6280 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 Z3064 64),(R (R Z7338 u16 16) u88 88),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4647 u102 102),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1520,Z5416,Z1520,Z1520⟩,⟨(R (R (R Z2381 u78 78) u102 102) u126 126),Z6616,(R (R (R Z2381 u78 78) u102 102) u126 126),(R (R (R Z2381 u78 78) u102 102) u126 126)⟩,⟨Z3436,(R (R Z7523 u28 28) u92 92),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,Z7600,(R u1 Z12 1)⟩,⟨Z758,(R (R Z4729 u62 62) u126 126),Z758,Z758⟩,⟨Z1582,(R Z5614 u96 96),Z1582,Z1582⟩,⟨(R u49 Z2490 49),(R Z6764 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z167,Z3690,Z7792,Z167⟩,⟨Z1005,(R Z4927 u96 96),Z1005,Z1005⟩,⟨Z1864,(R Z5756 u96 96),Z1864,Z1864⟩,⟨(R u120 Z2659 120),Z6964,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u87 Z336 87),Z4032,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1190 87),(R (R (R Z5136 u62 62) u78 78) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2080,Z6032,Z2080,Z2080⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z7218,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z508 u78 78),Z4312,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1354 u92 92),(R (R (R Z5290 u62 62) u102 102) u126 126),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2269 107),(R (R Z6410 u28 28) u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u64 Z3213 64),(R (R Z7401 u28 28) u92 92),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3555,(R Z7653 u88 88),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4767 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1621 u96 96),Z5660,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2516 113),Z6809,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z192,Z3756,Z192,Z192⟩,⟨(R u87 Z1070 87),(R (R Z5013 u96 96) u102 102),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1889,(R (R (R Z5777 u62 62) u96 96) u126 126),Z1889,Z1889⟩,⟨(R u49 Z2682 49),(R (R Z6998 u28 28) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z369,(R Z4092 u102 102),Z369,Z369⟩,⟨(R (R Z1224 u23 23) u56 56),(R (R Z5167 u78 78) u102 102),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6084,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2975,Z7257,Z2975,Z2975⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4506 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1409 u92 92),Z5351,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2307 45),(R Z6466 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(R Z7430 u88 88),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3608,(R (R Z7695 u28 28) u92 92),(R u65 Z68 65)⟩,⟨Z923,Z4854,Z923,Z923⟩,⟨Z1744,(R (R Z5696 u62 62) u126 126),Z1744,Z1744⟩,⟨(R u49 Z2532 49),Z6850,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z247,Z3810,Z247,Z247⟩,⟨Z1104,(R (R Z5045 u62 62) u126 126),Z1104,Z1104⟩,⟨Z1965,(R Z5820 u102 102),Z1965,Z1965⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R Z7056 u16 16) u88 88),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z397,(R (R Z4160 u78 78) u102 102),Z397,Z397⟩,⟨Z1287,(R (R Z5220 u62 62) u126 126),Z1287,Z1287⟩,⟨(R u43 Z2212 43),Z6208,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3018 43),(R Z7300 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z612 u92 92),Z4600,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1498,Z5385,Z1498,Z1498⟩,⟨(R u109 Z2325 109),(R (R Z6548 u28 28) u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3382,Z7470,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3653,(R (R Z7746 u28 28) u92 92),(R u65 Z127 65)⟩,⟨(R u87 Z968 87),(R Z4882 u102 102),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u107 Z1818 107),Z5724,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2591 49),(R Z6923 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3880,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1130,(R (R Z5078 u78 78) u96 96),Z1130,Z1130⟩,⟨Z2044,(R (R Z5860 u62 62) u126 126),Z2044,Z2044⟩,⟨(R u120 (R u87 Z2820 87) 120),(R Z7173 u16 16),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z463,Z4230,Z463,Z463⟩,⟨Z1324,Z5263,Z1324,Z1324⟩,⟨(R u107 Z2236 107),(R Z6304 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3099 u128 128),(R (R (R Z7343 u16 16) u28 28) u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z665 u78 78),Z4684,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1527,(R (R Z5452 u62 62) u126 126),Z1527,Z1527⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6644,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3454,Z7532,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,Z7612,(R u65 Z21 65)⟩,⟨Z775,(R Z4741 u96 96),Z775,Z775⟩,⟨Z1591,(R (R (R Z5630 u62 62) u102 102) u126 126),Z1591,Z1591⟩,⟨(R u49 Z2496 49),(R Z6774 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z178,Z3710,Z178,Z178⟩,⟨Z1025,Z4951,Z1025,Z1025⟩,⟨Z1875,(R (R Z5761 u96 96) u102 102),Z1875,Z1875⟩,⟨Z2663,(R (R (R Z6972 u28 28) u88 88) u92 92),Z2663,Z2663⟩⟩,⟨⟨(R u87 Z345 87),Z4048,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1194 87),(R (R (R Z5146 u62 62) u78 78) u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2084,Z6044,Z2084,Z2084⟩,⟨(R u113 Z2924 113),(R Z7229 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4364 u62 62) u126 126),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1359 u92 92),Z5297,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2273 107),Z6424,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3250,Z7414,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,(R Z7657 u88 88),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4787,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u64 Z1640 64),(R (R Z5664 u96 96) u102 102),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2520 113),(R Z6822 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3761,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1077,(R (R (R Z5019 u62 62) u96 96) u126 126),Z1077,Z1077⟩,⟨(R u109 Z1930 109),(R (R (R Z5786 u62 62) u96 96) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2700 49),Z7004,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z377 u16 16),Z4112,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1254,(R Z5177 u78 78),Z1254,Z1254⟩,⟨Z2176,(R Z6108 u16 16),Z2176,Z2176⟩,⟨Z2987,Z7261,Z2987,Z2987⟩⟩,⟨⟨Z567,(R Z4524 u102 102),Z567,Z567⟩,⟨Z1466,(R Z5363 u96 96),Z1466,Z1466⟩,⟨(R u45 Z2311 45),(R Z6480 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3324,(R (R Z7444 u28 28) u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z87,Z3615,Z7713,Z87⟩,⟨Z929,(R Z4859 u96 96),Z929,Z929⟩,⟨Z1756,(R (R Z5705 u62 62) u126 126),Z1756,Z1756⟩,⟨(R u113 Z2552 113),Z6863,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z261,Z3820,Z261,Z261⟩,⟨Z1108,Z5055,Z1108,Z1108⟩,⟨Z1996,(R Z5827 u102 102),Z1996,Z1996⟩,⟨(R (R Z2785 u102 102) u126 126),Z7098,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z404 u88 88),(R (R (R Z4181 u62 62) u78 78) u126 126),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1301,Z5247,Z1301,Z1301⟩,⟨(R u43 Z2218 43),(R Z6240 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3035 107),(R (R (R Z7310 u16 16) u28 28) u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4624 u102 102),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1503,(R Z5396 u102 102),Z1503,Z1503⟩,⟨Z2329,(R (R Z6562 u28 28) u92 92),Z2329,Z2329⟩,⟨Z3394,Z7479,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z141,Z3670,Z7770,Z141⟩,⟨(R u87 Z980 87),(R (R Z4896 u62 62) u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1833,Z5732,Z1833,Z1833⟩,⟨(R u113 Z2605 113),(R Z6934 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z300,Z3885,Z300,Z300⟩,⟨Z1140,(R (R (R Z5086 u62 62) u78 78) u126 126),Z1140,Z1140⟩,⟨Z2049,Z5867,Z2049,Z2049⟩,⟨(R u87 Z2828 87),(R (R (R Z7178 u16 16) u28 28) u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z475,Z4243,Z475,Z475⟩,⟨(R Z1330 u28 28),(R Z5268 u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u107 Z2240 107),Z6314,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R (R Z7355 u16 16) u28 28) u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4688 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1536,(R (R Z5479 u62 62) u126 126),Z1536,Z1536⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6668,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3460,(R (R (R Z7568 u28 28) u88 88) u92 92),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3524,(R Z7638 u88 88),(R u65 Z25 65)⟩,⟨Z812,(R Z4752 u78 78),Z812,Z812⟩,⟨Z1611,(R (R Z5645 u62 62) u126 126),Z1611,Z1611⟩,⟨(R u113 Z2508 113),(R Z6781 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z184,Z3716,Z184,Z184⟩,⟨(R Z1038 u88 88),Z4990,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1880,(R (R Z5767 u96 96) u102 102),Z1880,Z1880⟩,⟨Z2668,(R Z6977 u88 88),Z2668,Z2668⟩⟩,⟨⟨Z354,Z4074,Z354,Z354⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5150 u78 78) u96 96),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u120 Z2094 120),(R (R Z6061 u28 28) u92 92),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z2942,(R Z7236 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u43 Z531 43),Z4468,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1385 u28 28),Z5306,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2277 107),(R Z6452 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3260 u128 128),Z7419,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,(R Z7667 u88 88),(R u1 Z44 1)⟩,⟨Z894,Z4801,Z894,Z894⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z5670 u62 62) u96 96) u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2524 49),Z6830,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3771,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1096,Z5026,Z1096,Z1096⟩,⟨Z1944,(R (R (R Z5794 u62 62) u102 102) u126 126),Z1944,Z1944⟩,⟨(R u113 Z2714 113),Z7010,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z381,(R Z4124 u78 78),Z381,Z381⟩,⟨Z1276,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1276,Z1276⟩,⟨Z2200,Z6148,Z2200,Z2200⟩,⟨(R Z2994 u126 126),Z7275,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4560 u96 96) u102 102),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1489,(R Z5373 u96 96),Z1489,Z1489⟩,⟨(R u109 Z2315 109),(R (R Z6496 u28 28) u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3339,(R (R Z7451 u28 28) u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,(R (R Z7735 u28 28) u92 92),(R u1 Z100 1)⟩,⟨Z933,(R (R (R Z4866 u62 62) u96 96) u126 126),Z933,Z933⟩,⟨(R Z1779 u102 102),(R Z5711 u96 96),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2556 113),Z6904,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z267,Z3830,Z267,Z267⟩,⟨Z1112,(R (R Z5063 u78 78) u96 96),Z1112,Z1112⟩,⟨Z2020,(R (R (R Z5837 u62 62) u102 102) u126 126),Z2020,Z2020⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R Z7128 u28 28) u92 92),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u1 Z420 1),Z4190,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1306,Z5255,Z1306,Z1306⟩,⟨(R u107 Z2226 107),(R Z6257 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3044 107),(R Z7323 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4640 u102 102),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1516,Z5403,Z1516,Z1516⟩,⟨(R u45 Z2334 45),Z6582,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3412,(R (R (R Z7502 u28 28) u88 88) u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z158,Z3675,Z7778,Z158⟩,⟨Z990,(R Z4905 u78 78),Z990,Z990⟩,⟨Z1850,(R (R Z5741 u62 62) u126 126),Z1850,Z1850⟩,⟨(R u113 Z2617 113),Z6941,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3962,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1144 u88 88),(R (R Z5094 u78 78) u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2054,Z5956,Z2054,Z2054⟩,⟨(R u120 Z2869 120),(R Z7190 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z489,Z4250,Z489,Z489⟩,⟨Z1340,(R Z5272 u96 96),Z1340,Z1340⟩,⟨(R u43 Z2245 43),Z6336,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u45 Z3121 45),(R Z7362 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z724,(R (R Z4703 u62 62) u126 126),Z724,Z724⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R Z5501 u62 62) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨Z2474,(R Z6715 u16 16),Z2474,Z2474⟩,⟨Z3465,(R Z7573 u88 88),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R (R Z7591 u28 28) u92 92),(R u1 Z5 1)⟩,⟨Z750,(R (R Z4723 u62 62) u126 126),Z750,Z750⟩,⟨Z1576,Z5607,Z1576,Z1576⟩,⟨(R Z2484 u128 128),Z6739,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z163,Z3683,Z7785,Z163⟩,⟨Z999,(R Z4920 u78 78),Z999,Z999⟩,⟨Z1859,(R (R Z5753 u96 96) u102 102),Z1859,Z1859⟩,⟨(R Z2651 u56 56),(R Z6959 u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z333,Z4004,Z333,Z333⟩,⟨(R u87 Z1187 87),(R Z5126 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2064,Z5997,Z2064,Z2064⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7197,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z505,Z4296,Z505,Z505⟩,⟨Z1351,(R (R Z5283 u62 62) u126 126),Z1351,Z1351⟩,⟨(R u43 Z2250 43),Z6376,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3151 109),(R Z7368 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3548,(R (R (R Z7648 u28 28) u88 88) u92 92),(R u65 Z30 65)⟩,⟨(R Z828 u96 96),(R Z4763 u78 78),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R u87 Z1616 87),(R Z5653 u96 96),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2513 113),(R (R Z6796 u28 28) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z189,Z3735,Z189,Z189⟩,⟨(R Z1064 u23 23),(R (R Z5010 u62 62) u126 126),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1886,(R Z5773 u96 96),Z1886,Z1886⟩,⟨Z2674,(R (R Z6994 u28 28) u92 92),Z2674,Z2674⟩⟩,⟨⟨Z363,Z4086,Z363,Z363⟩,⟨Z1218,(R (R Z5156 u78 78) u96 96),Z1218,Z1218⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6073,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2966,(R (R Z7250 u28 28) u92 92),Z2966,Z2966⟩⟩,⟨⟨(R u107 Z551 107),Z4492,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1404,Z5341,Z1404,Z1404⟩,⟨(R u45 Z2301 45),(R Z6460 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 Z3271 64),(R Z7427 u88 88),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3593,(R (R Z7688 u28 28) u92 92),(R u65 Z65 65)⟩,⟨Z920,(R (R Z4847 u62 62) u126 126),Z920,Z920⟩,⟨Z1731,(R Z5686 u102 102),Z1731,Z1731⟩,⟨(R u49 Z2529 49),(R (R Z6843 u28 28) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3795,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1101,(R Z5035 u102 102),Z1101,Z1101⟩,⟨Z1959,(R (R Z5814 u62 62) u126 126),Z1959,Z1959⟩,⟨(R u113 Z2726 113),Z7023,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z390,(R Z4144 u78 78),Z390,Z390⟩,⟨Z1283,(R Z5198 u96 96),Z1283,Z1283⟩,⟨Z2205,Z6184,Z2205,Z2205⟩,⟨(R u43 Z3005 43),(R Z7296 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z602,(R Z4588 u96 96),Z602,Z602⟩,⟨Z1495,(R Z5379 u96 96),Z1495,Z1495⟩,⟨(R u109 Z2321 109),(R (R Z6536 u28 28) u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3375,Z7458,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,(R (R Z7741 u28 28) u92 92),(R u65 Z118 65)⟩,⟨(R Z958 u23 23),Z4875,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u43 Z1789 43),Z5719,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2579 49),(R Z6917 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z285,Z3866,Z285,Z285⟩,⟨Z1127,(R Z5072 u78 78),Z1127,Z1127⟩,⟨Z2038,(R (R Z5852 u62 62) u126 126),Z2038,Z2038⟩,⟨(R u120 (R u87 Z2817 87) 120),Z7141,(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z455,Z4220,Z455,Z455⟩,⟨Z1315,(R Z5260 u102 102),Z1315,Z1315⟩,⟨(R u107 Z2232 107),(R Z6284 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3076 u28 28),(R (R Z7339 u16 16) u88 88),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4648 u102 102),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1521,(R (R Z5417 u62 62) u126 126),Z1521,Z1521⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6632,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3439,(R (R Z7525 u28 28) u92 92),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,Z7601,(R u1 Z18 1)⟩,⟨Z772,(R (R Z4730 u62 62) u126 126),Z772,Z772⟩,⟨Z1584,(R (R (R Z5615 u62 62) u96 96) u126 126),Z1584,Z1584⟩,⟨(R u49 Z2491 49),(R (R Z6767 u16 16) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z172,Z3694,Z7797,Z172⟩,⟨Z1008,(R (R Z4935 u62 62) u126 126),Z1008,Z1008⟩,⟨Z1869,(R Z5758 u96 96),Z1869,Z1869⟩,⟨(R u120 Z2660 120),Z6966,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u87 Z340 87),Z4040,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1191 87),(R Z5137 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u120 Z2081 120),Z6036,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2893,Z7220,Z2893,Z2893⟩⟩,⟨⟨(R Z510 u78 78),Z4346,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1355 u92 92),(R Z5291 u102 102),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2270 107),(R (R Z6412 u28 28) u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u64 Z3218 64),Z7402,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨Z35,Z3557,(R Z7654 u88 88),Z35⟩,⟨(R u49 (R u1 Z849 1) 49),Z4781,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1627,(R (R Z5661 u62 62) u126 126),Z1627,Z1627⟩,⟨(R u113 Z2517 113),(R (R (R Z6819 u28 28) u88 88) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z193,Z3758,Z193,Z193⟩,⟨(R u87 Z1071 87),(R Z5014 u96 96),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1890,(R Z5778 u96 96),Z1890,Z1890⟩,⟨(R u49 Z2688 49),Z7001,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z372,Z4094,Z372,Z372⟩,⟨(R (R Z1225 u23 23) u56 56),(R (R (R (R Z5170 u62 62) u78 78) u102 102) u126 126),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6085,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2976,Z7258,Z2976,Z2976⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4508 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1410 u92 92),Z5354,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2308 45),(R Z6468 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3317,(R Z7431 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3610,Z7697,(R u65 Z69 65)⟩,⟨Z924,Z4856,Z924,Z924⟩,⟨Z1749,Z5697,Z1749,Z1749⟩,⟨(R u113 Z2549 113),Z6851,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z256,Z3811,Z256,Z256⟩,⟨Z1105,Z5046,Z1105,Z1105⟩,⟨Z1966,(R (R (R Z5821 u62 62) u102 102) u126 126),Z1966,Z1966⟩,⟨(R Z2757 u56 56),(R Z7059 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4162 u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1292,Z5236,Z1292,Z1292⟩,⟨(R u43 Z2213 43),Z6212,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3028 107),(R Z7302 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z613,(R (R Z4614 u62 62) u126 126),Z613,Z613⟩,⟨Z1499,(R (R Z5388 u62 62) u126 126),Z1499,Z1499⟩,⟨(R u109 Z2326 109),(R (R Z6552 u28 28) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3388,Z7471,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3654,(R (R Z7748 u28 28) u92 92),(R u65 Z128 65)⟩,⟨(R u87 Z969 87),Z4886,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u107 Z1827 107),(R Z5729 u102 102),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),(R Z6925 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3881,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1131,(R Z5079 u78 78),Z1131,Z1131⟩,⟨Z2046,Z5861,Z2046,Z2046⟩,⟨(R u120 Z2821 120),(R Z7175 u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z470,Z4232,Z470,Z470⟩,⟨Z1325,Z5265,Z1325,Z1325⟩,⟨(R u107 Z2237 107),Z6308,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7344 u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z688,(R (R Z4685 u62 62) u126 126),Z688,Z688⟩,⟨Z1530,Z5453,Z1530,Z1530⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6648,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3455,Z7533,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,(R (R (R Z7633 u28 28) u88 88) u92 92),(R u65 Z22 65)⟩,⟨Z776,Z4748,Z776,Z776⟩,⟨(R Z1598 u23 23),(R Z5631 u102 102),(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u49 Z2505 49),(R Z6777 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z179,Z3712,Z179,Z179⟩,⟨Z1031,(R (R Z4964 u62 62) u126 126),Z1031,Z1031⟩,⟨Z1876,(R (R Z5763 u96 96) u102 102),Z1876,Z1876⟩,⟨(R u120 Z2665 120),(R Z6973 u88 88),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4050 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5147 u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u120 Z2085 120),Z6052,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u113 Z2928 113),(R Z7231 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4460,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1360,(R (R Z5301 u62 62) u126 126),Z1360,Z1360⟩,⟨(R u107 Z2274 107),Z6432,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3252,Z7416,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3569,(R Z7658 u88 88),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4789 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5665 u96 96),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u113 Z2521 113),(R Z6823 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3763,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1083 87),(R Z5020 u96 96),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 Z1931 109),(R Z5787 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2708 113),Z7005,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4114 u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1255,(R Z5180 u78 78),Z1255,Z1255⟩,⟨Z2177,Z6112,Z2177,Z2177⟩,⟨Z2988,Z7262,Z2988,Z2988⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4546 u62 62) u126 126),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1468,Z5368,Z1468,Z1468⟩,⟨(R u45 Z2312 45),(R Z6484 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3325,(R (R Z7445 u28 28) u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3616,Z7715,Z88⟩,⟨Z930,(R (R Z4860 u96 96) u102 102),Z930,Z930⟩,⟨Z1771,(R (R Z5707 u62 62) u126 126),Z1771,Z1771⟩,⟨(R u113 Z2553 113),(R Z6885 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z262,Z3821,Z262,Z262⟩,⟨Z1109,(R (R Z5056 u62 62) u126 126),Z1109,Z1109⟩,⟨Z2006,(R (R (R Z5830 u62 62) u102 102) u126 126),Z2006,Z2006⟩,⟨Z2787,(R (R (R Z7108 u28 28) u88 88) u92 92),Z2787,Z2787⟩⟩,⟨⟨(R Z405 u88 88),(R (R (R Z4182 u62 62) u78 78) u126 126),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1302,(R Z5248 u96 96),Z1302,Z1302⟩,⟨(R u43 Z2223 43),(R Z6244 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3037 107),(R Z7311 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4626 u102 102),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1513,Z5398,Z1513,Z1513⟩,⟨(R u45 Z2330 45),(R (R Z6564 u28 28) u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3395,Z7480,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z146,Z3671,Z7773,Z146⟩,⟨(R u87 Z981 87),(R (R Z4901 u62 62) u126 126),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1837,Z5735,Z1837,Z1837⟩,⟨(R u113 Z2613 113),(R (R Z6936 u28 28) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z304,Z3886,Z304,Z304⟩,⟨Z1141,(R Z5087 u78 78),Z1141,Z1141⟩,⟨Z2050,(R (R Z5868 u62 62) u126 126),Z2050,Z2050⟩,⟨(R u87 Z2832 87),(R Z7179 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z478,Z4244,Z478,Z478⟩,⟨(R Z1333 u28 28),(R (R Z5269 u96 96) u102 102),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u107 Z2241 107),Z6316,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R (R Z7356 u16 16) u28 28) u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4692,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1541 u62 62),(R (R (R Z5486 u62 62) u102 102) u126 126),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨Z2435,Z6676,Z2435,Z2435⟩,⟨Z3462,(R Z7569 u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3525,(R (R (R Z7643 u28 28) u88 88) u92 92),(R u65 Z26 65)⟩,⟨Z821,(R Z4757 u78 78),Z821,Z821⟩,⟨(R u87 Z1612 87),Z5646,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2509 113),(R (R Z6783 u28 28) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z185,Z3719,Z185,Z185⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z4992 u96 96),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1882,(R Z5768 u96 96),Z1882,Z1882⟩,⟨Z2669,(R Z6978 u88 88),Z2669,Z2669⟩⟩,⟨⟨Z356,Z4076,Z356,Z356⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5151 u78 78) u96 96),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u120 Z2095 120),(R (R Z6064 u28 28) u92 92),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z2946,(R (R Z7238 u28 28) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z542 107),Z4472,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1386,(R (R Z5310 u62 62) u126 126),Z1386,Z1386⟩,⟨(R u107 Z2278 107),(R (R (R Z6453 u28 28) u88 88) u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3261 u128 128),Z7420,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R Z7669 u88 88),(R u1 Z45 1)⟩,⟨Z904,(R (R Z4811 u62 62) u126 126),Z904,Z904⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5671 u96 96),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2525 49),(R (R Z6839 u28 28) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3773,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1097,(R (R Z5027 u62 62) u126 126),Z1097,Z1097⟩,⟨Z1947,Z5799,Z1947,Z1947⟩,⟨(R u113 Z2718 113),Z7014,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z383,(R Z4126 u78 78),Z383,Z383⟩,⟨Z1278,(R (R (R Z5190 u62 62) u78 78) u126 126),Z1278,Z1278⟩,⟨Z2201,Z6152,Z2201,Z2201⟩,⟨(R Z2995 u126 126),Z7276,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4566 u96 96),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1490,(R (R Z5374 u96 96) u102 102),Z1490,Z1490⟩,⟨(R u109 Z2316 109),Z6508,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3353,Z7454,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,(R (R Z7736 u28 28) u92 92),(R u1 Z104 1)⟩,⟨Z934,(R Z4867 u96 96),Z934,Z934⟩,⟨(R Z1780 u102 102),(R Z5712 u96 96),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2557 113),(R Z6905 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z270,Z3842,Z270,Z270⟩,⟨Z1113,(R Z5064 u78 78),Z1113,Z1113⟩,⟨Z2021,(R (R Z5841 u62 62) u126 126),Z2021,Z2021⟩,⟨(R (R Z2810 u23 23) u56 56),Z7137,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u1 Z423 1),Z4206,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1307,(R (R Z5256 u62 62) u126 126),Z1307,Z1307⟩,⟨(R u107 Z2227 107),(R Z6258 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3045 107),(R Z7325 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u45 Z628 45),(R (R (R Z4642 u62 62) u102 102) u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1517,(R (R Z5406 u62 62) u126 126),Z1517,Z1517⟩,⟨(R u45 Z2336 45),Z6584,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3432,(R Z7503 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z159,Z3677,Z7779,Z159⟩,⟨Z992,(R (R Z4911 u78 78) u96 96),Z992,Z992⟩,⟨Z1853,(R (R Z5745 u62 62) u126 126),Z1853,Z1853⟩,⟨Z2626,Z6942,Z2626,Z2626⟩⟩,⟨⟨(R Z323 u23 23),Z3976,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1145 u88 88),(R Z5095 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2056,(R Z5968 u16 16),Z2056,Z2056⟩,⟨(R u120 Z2872 120),(R (R Z7192 u28 28) u92 92),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z495,Z4252,Z495,Z495⟩,⟨Z1341,(R Z5274 u96 96),Z1341,Z1341⟩,⟨(R u43 Z2246 43),Z6340,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3143 109),(R Z7363 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4704 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R Z5506 u62 62) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨Z2476,Z6722,Z2476,Z2476⟩,⟨Z3467,(R Z7574 u88 88),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,Z7598,(R u1 Z8 1)⟩,⟨Z752,(R (R Z4724 u62 62) u126 126),Z752,Z752⟩,⟨Z1578,(R Z5608 u96 96),Z1578,Z1578⟩,⟨(R Z2485 u128 128),Z6755,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z164,Z3684,Z7787,Z164⟩,⟨Z1001,Z4924,Z1001,Z1001⟩,⟨Z1862,(R Z5754 u96 96),Z1862,Z1862⟩,⟨(R Z2653 u56 56),(R (R Z6961 u28 28) u92 92),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u87 Z334 87),Z4016,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1188 87),(R Z5127 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2067,Z6012,Z2067,Z2067⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z7208,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4306 u62 62) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1352,Z5284,Z1352,Z1352⟩,⟨(R u43 Z2251 43),Z6380,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3153 u126 126),(R Z7377 u16 16),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,(R (R (R Z7649 u28 28) u88 88) u92 92),(R u65 Z31 65)⟩,⟨(R (R Z829 u78 78) u96 96),(R Z4765 u78 78),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1617,Z5657,Z1617,Z1617⟩,⟨(R u113 Z2514 113),Z6797,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z190,Z3737,Z190,Z190⟩,⟨(R Z1065 u23 23),Z5011,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1887,(R Z5774 u96 96),Z1887,Z1887⟩,⟨Z2678,(R (R Z6995 u28 28) u92 92),Z2678,Z2678⟩⟩,⟨⟨Z365,Z4088,Z365,Z365⟩,⟨(R Z1222 u23 23),(R (R (R Z5163 u62 62) u78 78) u126 126),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6076,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2968 u62 62),(R (R Z7251 u28 28) u92 92),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R u107 Z554 107),Z4494,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1407 u92 92),(R Z5342 u96 96),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2305 45),(R Z6462 u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u64 Z3274 64),(R Z7428 u88 88),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3595,(R (R Z7689 u28 28) u92 92),(R u65 Z66 65)⟩,⟨Z921,Z4848,Z921,Z921⟩,⟨Z1742,Z5687,Z1742,Z1742⟩,⟨(R u49 Z2530 49),Z6848,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3799,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1102,(R (R Z5040 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1962,Z5815,Z1962,Z1962⟩,⟨Z2731,Z7032,Z2731,Z2731⟩⟩,⟨⟨Z392,(R Z4154 u78 78),Z392,Z392⟩,⟨Z1284,(R (R Z5206 u62 62) u126 126),Z1284,Z1284⟩,⟨Z2206,(R Z6188 u88 88),Z2206,Z2206⟩,⟨(R u43 Z3009 43),(R (R (R Z7297 u16 16) u28 28) u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z604,(R Z4592 u102 102),Z604,Z604⟩,⟨Z1496,(R (R (R Z5380 u62 62) u96 96) u126 126),Z1496,Z1496⟩,⟨(R u109 Z2322 109),(R (R Z6540 u28 28) u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3378,Z7459,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3651,(R (R Z7742 u28 28) u92 92),(R u65 Z125 65)⟩,⟨(R Z959 u23 23),(R Z4880 u102 102),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1807,Z5722,Z1807,Z1807⟩,⟨(R u49 Z2587 49),(R (R Z6920 u16 16) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3868,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1128,(R Z5075 u78 78),Z1128,Z1128⟩,⟨Z2041,(R (R Z5855 u62 62) u126 126),Z2041,Z2041⟩,⟨(R u120 Z2818 120),Z7142,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z459,(R Z4222 u102 102),Z459,Z459⟩,⟨Z1316,Z5261,Z1316,Z1316⟩,⟨(R u107 Z2233 107),Z6300,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3080,(R (R Z7340 u16 16) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4668 u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1522,(R (R Z5441 u62 62) u126 126),Z1522,Z1522⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6636,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3451,(R (R Z7526 u28 28) u92 92),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,Z7602,(R u65 Z19 65)⟩,⟨Z773,(R (R Z4731 u62 62) u126 126),Z773,Z773⟩,⟨Z1585,(R (R Z5623 u62 62) u126 126),Z1585,Z1585⟩,⟨(R u49 Z2492 49),(R (R (R Z6769 u16 16) u28 28) u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z173,Z3707,Z7801,Z173⟩,⟨Z1018,(R Z4942 u96 96),Z1018,Z1018⟩,⟨Z1870,(R (R (R Z5759 u62 62) u96 96) u126 126),Z1870,Z1870⟩,⟨(R u120 Z2661 120),Z6967,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4042 u62 62) u126 126),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1192 87),(R (R Z5138 u78 78) u96 96),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2082,(R Z6037 u16 16),Z2082,Z2082⟩,⟨(R u49 Z2902 49),(R Z7227 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z511 u78 78),Z4348,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1356 u92 92),Z5295,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2271 107),Z6416,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u64 Z3220 64),(R Z7411 u88 88),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3559,(R Z7655 u88 88),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4782 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u64 Z1629 64),Z5662,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2518 113),(R Z6820 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z194,Z3759,Z194,Z194⟩,⟨(R u87 Z1072 87),(R Z5015 u96 96),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u45 Z1892 45),(R (R (R Z5781 u62 62) u96 96) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2693 49),Z7002,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z374 u16 16),Z4100,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R Z1226 u23 23) u56 56),(R (R Z5171 u78 78) u102 102),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2155,Z6092,Z2155,Z2155⟩,⟨Z2982,Z7259,Z2982,Z2982⟩⟩,⟨⟨Z559,Z4510,Z559,Z559⟩,⟨(R Z1411 u92 92),(R (R Z5361 u62 62) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2309 45),(R Z6472 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3318,(R Z7432 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,Z7700,(R u65 Z70 65)⟩,⟨Z926,(R (R Z4857 u62 62) u126 126),Z926,Z926⟩,⟨Z1754,(R (R Z5700 u62 62) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2550 113),Z6852,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z258,Z3813,Z258,Z258⟩,⟨Z1106,(R (R Z5049 u62 62) u126 126),Z1106,Z1106⟩,⟨Z1967,(R Z5822 u102 102),Z1967,Z1967⟩,⟨(R u120 Z2764 120),Z7073,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4166 u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1293,(R (R Z5245 u62 62) u126 126),Z1293,Z1293⟩,⟨(R u43 Z2214 43),Z6220,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3031 107),(R Z7303 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4616 u62 62) u126 126),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1500,(R Z5392 u102 102),Z1500,Z1500⟩,⟨(R u109 Z2327 109),(R (R Z6556 u28 28) u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3392,Z7475,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3656,(R (R Z7755 u28 28) u92 92),(R u65 Z130 65)⟩,⟨Z971,(R (R Z4887 u62 62) u126 126),Z971,Z971⟩,⟨(R u107 Z1828 107),(R (R (R Z5730 u62 62) u102 102) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),(R Z6930 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3883,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1138,(R (R Z5080 u78 78) u102 102),Z1138,Z1138⟩,⟨Z2047,(R (R Z5862 u62 62) u126 126),Z2047,Z2047⟩,⟨(R u120 (R u87 Z2822 87) 120),(R (R Z7176 u16 16) u88 88),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z471,Z4236,Z471,Z471⟩,⟨Z1326,(R (R Z5266 u62 62) u126 126),Z1326,Z1326⟩,⟨(R u107 Z2238 107),(R (R Z6310 u28 28) u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R (R Z7353 u16 16) u28 28) u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4686 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1531,(R (R Z5462 u62 62) u126 126),Z1531,Z1531⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6656,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3456,Z7534,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R Z7634 u88 88),(R u65 Z23 65)⟩,⟨Z808,(R (R Z4749 u62 62) u126 126),Z808,Z808⟩,⟨(R u87 Z1609 87),(R (R Z5636 u62 62) u126 126),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2506 113),Z6779,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z181,Z3713,Z181,Z181⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z4981 u96 96),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1878,(R (R Z5765 u96 96) u102 102),Z1878,Z1878⟩,⟨(R u120 Z2666 120),(R Z6975 u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z348,(R Z4052 u78 78),Z348,Z348⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5148 u78 78) u96 96),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u120 Z2092 120),(R Z6056 u88 88),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u113 Z2934 113),(R Z7233 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4462 u62 62) u126 126),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1383 u28 28),Z5302,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2275 107),Z6436,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3255,Z7417,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3570,(R Z7660 u88 88),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4791 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1678,(R Z5666 u96 96),Z1678,Z1678⟩,⟨Z2522,(R Z6825 u88 88),Z2522,Z2522⟩⟩,⟨⟨(R u1 Z213 1),Z3764,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1093,Z5023,Z1093,Z1093⟩,⟨(R u109 Z1936 109),(R (R (R Z5788 u62 62) u96 96) u126 126),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2712 113),Z7006,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4116 u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1266,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1266,Z1266⟩,⟨Z2178,(R Z6124 u88 88),Z2178,Z2178⟩,⟨Z2992,Z7263,Z2992,Z2992⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4548 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1471,(R (R Z5371 u62 62) u126 126),Z1471,Z1471⟩,⟨(R u109 Z2313 109),(R Z6488 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3327,(R (R Z7447 u28 28) u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3617,(R (R Z7733 u28 28) u92 92),(R u1 Z89 1)⟩,⟨Z931,(R Z4863 u96 96),Z931,Z931⟩,⟨Z1772,(R (R Z5709 u96 96) u102 102),Z1772,Z1772⟩,⟨(R u113 Z2554 113),Z6892,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z263,Z3823,Z263,Z263⟩,⟨Z1110,(R Z5057 u78 78),Z1110,Z1110⟩,⟨Z2017,(R (R (R Z5835 u62 62) u102 102) u126 126),Z2017,Z2017⟩,⟨Z2801,(R Z7109 u88 88),Z2801,Z2801⟩⟩,⟨⟨Z406,(R (R (R Z4183 u62 62) u78 78) u126 126),Z406,Z406⟩,⟨Z1304,Z5249,Z1304,Z1304⟩,⟨(R u43 Z2224 43),(R (R Z6248 u16 16) u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3041 107),(R (R Z7320 u16 16) u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4628 u102 102),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1514,Z5400,Z1514,Z1514⟩,⟨(R u45 Z2331 45),Z6572,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3397,(R Z7489 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z151,Z3672,Z7776,Z151⟩,⟨Z986,Z4902,Z986,Z986⟩,⟨Z1841,(R (R Z5736 u62 62) u126 126),Z1841,Z1841⟩,⟨(R u113 Z2614 113),Z6937,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z307,Z3887,Z307,Z307⟩,⟨(R Z1142 u88 88),(R Z5090 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2051,(R (R Z5872 u62 62) u126 126),Z2051,Z2051⟩,⟨(R u87 Z2833 87),(R Z7183 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z483,(R (R Z4246 u62 62) u126 126),Z483,Z483⟩,⟨Z1338,(R Z5270 u96 96),Z1338,Z1338⟩,⟨(R u43 Z2243 43),Z6320,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3105,(R (R (R Z7357 u16 16) u28 28) u92 92),Z3105,Z3105⟩⟩,⟨⟨Z696,(R (R Z4701 u62 62) u126 126),Z696,Z696⟩,⟨Z1550,(R (R Z5492 u62 62) u126 126),Z1550,Z1550⟩,⟨(R u64 Z2452 64),Z6692,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3463,(R Z7571 u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3545,(R (R (R Z7644 u28 28) u88 88) u92 92),(R u65 Z27 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R (R Z4758 u78 78) u96 96),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u87 Z1613 87),(R (R Z5650 u62 62) u126 126),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2510 113),Z6784,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z186,Z3721,Z186,Z186⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5000 u62 62) u126 126),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1883,(R Z5769 u96 96),Z1883,Z1883⟩,⟨(R u120 Z2671 120),(R Z6980 u88 88),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z357,Z4080,Z357,Z357⟩,⟨Z1212,(R (R Z5152 u78 78) u96 96),Z1212,Z1212⟩,⟨(R Z2097 u102 102),Z6068,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2949,Z7241,Z2949,Z2949⟩⟩,⟨⟨(R u107 Z545 107),(R Z4476 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1397,Z5311,Z1397,Z1397⟩,⟨(R u45 Z2298 45),(R (R (R Z6455 u28 28) u88 88) u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3262 u128 128),(R Z7423 u88 88),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3578,(R Z7674 u88 88),(R u65 Z62 65)⟩,⟨Z905,(R (R Z4836 u62 62) u126 126),Z905,Z905⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5678 u62 62) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z6840 u28 28) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3774,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1098,Z5028,Z1098,Z1098⟩,⟨Z1955,(R (R Z5800 u62 62) u126 126),Z1955,Z1955⟩,⟨(R u113 Z2719 113),Z7016,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z384,(R Z4130 u78 78),Z384,Z384⟩,⟨Z1279,(R Z5191 u78 78),Z1279,Z1279⟩,⟨Z2202,Z6156,Z2202,Z2202⟩,⟨(R Z2997 u126 126),Z7281,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z592,(R Z4568 u96 96),Z592,Z592⟩,⟨Z1492,(R Z5375 u96 96),Z1492,Z1492⟩,⟨(R u109 Z2317 109),Z6520,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3357,Z7455,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R (R Z7737 u28 28) u92 92),(R u65 Z115 65)⟩,⟨Z936,(R Z4868 u102 102),Z936,Z936⟩,⟨Z1781,(R Z5714 u96 96),Z1781,Z1781⟩,⟨(R u113 Z2558 113),Z6908,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z271,Z3854,Z271,Z271⟩,⟨Z1114,(R Z5067 u78 78),Z1114,Z1114⟩,⟨Z2022,(R (R Z5845 u62 62) u126 126),Z2022,Z2022⟩,⟨(R (R Z2811 u23 23) u56 56),Z7138,(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4208,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1312,Z5257,Z1312,Z1312⟩,⟨(R u107 Z2228 107),(R Z6260 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3052,(R (R (R (R Z7333 u16 16) u28 28) u88 88) u92 92),Z3052,Z3052⟩⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4644 u62 62) u102 102) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1518,(R (R Z5410 u62 62) u126 126),Z1518,Z1518⟩,⟨(R u45 Z2338 45),Z6588,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3433,Z7513,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z160,Z3679,Z7782,Z160⟩,⟨Z993,(R Z4912 u78 78),Z993,Z993⟩,⟨Z1855,(R (R Z5750 u62 62) u126 126),Z1855,Z1855⟩,⟨Z2628,Z6943,Z2628,Z2628⟩⟩,⟨⟨Z328,(R Z3980 u78 78),Z328,Z328⟩,⟨(R Z1147 u88 88),(R (R (R Z5100 u62 62) u78 78) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2058,Z5980,Z2058,Z2058⟩,⟨(R u120 Z2878 120),Z7193,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z499,(R Z4276 u96 96),Z499,Z499⟩,⟨Z1342,(R (R (R Z5275 u62 62) u96 96) u126 126),Z1342,Z1342⟩,⟨(R u43 Z2247 43),Z6344,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3145 109),(R Z7364 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z747 u16 16),Z4708,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1572,(R (R Z5508 u62 62) u126 126),Z1572,Z1572⟩,⟨Z2479,Z6723,Z2479,Z2479⟩,⟨Z3488,(R Z7575 u88 88),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35093 ok35093)
