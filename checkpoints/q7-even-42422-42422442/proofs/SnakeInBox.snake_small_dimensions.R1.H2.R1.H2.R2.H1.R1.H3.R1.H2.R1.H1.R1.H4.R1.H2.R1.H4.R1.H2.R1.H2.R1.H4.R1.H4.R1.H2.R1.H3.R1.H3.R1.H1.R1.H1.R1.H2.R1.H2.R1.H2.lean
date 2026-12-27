import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s31544 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577880247) (lf 57349) (lf 57349)) (node (lf 8191210140077751713934) (lf 9663905808) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 67624193450027) (lf 13422362682) (lf 67624193450027) (lf 67624193450027)) (node (lf 2023623) (lf 846753699786588172) (lf 2023623) (lf 2023623))) (node (node (lf 110511187370119) (lf 3252619) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727649128485) (lf 8855301930079440338968) (lf 57727649128485) (lf 57727649128485)) (node (lf 1144019320927797406) (lf 738665111249780744) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 942187) (lf 9002947938064399990804) (lf 942187) (lf 942187))) (node (node (lf 113809185431687) (lf 3473719) (lf 113809185431687) (lf 113809185431687)) (node (lf 131403384938639) (lf 9150395795362336374814) (lf 131403384938639) (lf 131403384938639)) (node (lf 99135754527527676485861384) (lf 1099000915631702052) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803273) (lf 846770192460939306) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 99516071190675) (lf 3277173) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460787) (lf 1116988373153038382) (lf 134702859460787) (lf 134702859460787)) (node (lf 8781650092566125297806) (lf 1044957721847988286) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372022478413690945710) (lf 8560226102284798001212) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 873778601320824964) (lf 136905708339416) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 10773132748219717271556) (lf 98965710602256) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 68723570810909) (lf 9298113881832055013440) (lf 68723570810909) (lf 68723570810909)) (node (lf 16711884953) (lf 78069084061710) (lf 16711884953) (lf 16711884953))) (node (node (lf 1138699) (lf 3424531) (lf 1138699) (lf 1138699)) (node (lf 1044928033423917192) (lf 1080956277062172700) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 4362543153) (lf 1004393985764278284) (lf 4362543153) (lf 4362543153)) (node (lf 7852564549) (lf 1098968476816900132) (lf 7852564549) (lf 7852564549))) (node (node (lf 7600842271574514024582) (lf 3547567) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 62126769446929) (lf 112160789856286) (lf 62126769446929) (lf 62126769446929)) (node (lf 8560262138234951729288) (lf 1004410480452206634) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925291) (lf 1071954575231434800) (lf 1925291) (lf 1925291))) (node (node (lf 3691241495) (lf 3441023) (lf 3691241495) (lf 3691241495)) (node (lf 65424767508531) (lf 131953073193006) (lf 65424767508531) (lf 65424767508531)) (node (lf 114912858316945) (lf 738665108900970504) (lf 114912858316945) (lf 114912858316945)) (lf 132507124957392))) (node (node (node (lf 13221601413) (lf 14020088513050675216444) (lf 13221601413) (lf 13221601413)) (node (lf 56628540137479) (lf 8855364976076177129488) (lf 56628540137479) (lf 56628540137479)) (node (lf 69823350956087) (lf 138551887888456) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728715) (lf 6567779561946705330196) (lf 1728715) (lf 1728715))) (node (node (lf 1155085) (lf 3178789) (lf 1155085) (lf 1155085)) (node (lf 1351821) (lf 12214255644) (lf 1351821) (lf 1351821)) (node (lf 55530505183301) (lf 122605076348942) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449927751) (lf 7231979450987862016036) (lf 7449927751) (lf 7449927751))) (node (node (lf 44533509398541) (lf 3440975) (lf 44533509398541) (lf 44533509398541)) (node (lf 133602945163411) (lf 7084333443002902364200) (lf 133602945163411) (lf 133602945163411)) (node (lf 100344237589254090412032012) (lf 122608297689136) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1974477) (lf 1098992666072973360) (lf 1974477) (lf 1974477))) (node (node (lf 84628054252196339615170568) (lf 878297596123529256) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1107989974220161174) (lf 9150449850652492824628) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1990867) (lf 74770549178376) (lf 1990867) (lf 1990867)) (lf 112434676557187077582389300))) (node (node (node (lf 13355835527) (lf 1148553160883421374) (lf 13355835527) (lf 13355835527)) (node (lf 1035923583082487942) (lf 9150296712871999160344) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 96114251527134608588390430) (lf 131955623329876) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 16980353229) (lf 882786895388868628) (lf 16980353229) (lf 16980353229))) (node (node (lf 1171471) (lf 3244331) (lf 1171471) (lf 1171471)) (node (lf 61026049810471) (lf 16912449564) (lf 61026049810471) (lf 61026049810471)) (node (lf 15503794375) (lf 1044957719029415956) (lf 15503794375) (lf 15503794375)) (node (lf 62129453998121) (lf 7010564480006927826982) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 82814444134824463330082835) (lf 3440987) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 33538930286613) (lf 131952670539816) (lf 33538930286613) (lf 33538930286613)) (node (lf 61028331806735) (lf 122608297689144) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192058063) (lf 936852081955274808) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 4093878299) (lf 1080973874818842696) (lf 4093878299) (lf 4093878299)) (node (lf 66524816023605) (lf 9298023804341949300790) (lf 66524816023605) (lf 66524816023605)) (node (lf 729111) (lf 7674728314962298044424) (lf 729111) (lf 729111)) (lf 139104664330421)))) (node (node (node (node (lf 155655) (lf 2039929) (lf 155655) (lf 155655)) (node (lf 2080579601) (lf 6420223621556246741008) (lf 2080579601) (lf 2080579601)) (node (lf 94905178124558541550600218) (lf 14227767354) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777753) (lf 7674692288364302270476) (lf 1777753) (lf 1777753))) (node (node (lf 92919001325701) (lf 3326211) (lf 92919001325701) (lf 92919001325701)) (node (lf 31339370061833) (lf 113259898847256) (lf 31339370061833) (lf 31339370061833)) (node (lf 4362592317) (lf 74772361117704) (lf 4362592317) (lf 4362592317)) (node (lf 1990885) (lf 6567788577942053109796) (lf 1990885) (lf 1990885))) (node (node (lf 96217938911371) (lf 3227961) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071952929991475342) (lf 9150404802561591132190) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912455614601) (lf 122606687027238) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150666052579048063176) (lf 846770192461004842) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 117110136316053) (lf 3449251) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996881045) (lf 7822284274044454305838) (lf 103915996881045) (lf 103915996881045)) (node (lf 44535523156041) (lf 1098994321514725456) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584211025) (lf 9003056050843736145988) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 4630585349) (lf 8389615675) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 7379562399781945344016) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953559221) (lf 139650862661696) (lf 12953559221) (lf 12953559221)) (node (lf 680011) (lf 7674647253467540111374) (lf 680011) (lf 680011))) (node (node (lf 2885902347) (lf 3408153) (lf 2885902347) (lf 2885902347)) (node (lf 32438747488267) (lf 864786790262095900) (lf 32438747488267) (lf 32438747488267)) (node (lf 12953567420) (lf 122604942196748) (lf 12953567420) (lf 12953567420)) (node (lf 16443580645) (lf 7674647265562168016932) (lf 16443580645) (lf 16443580645))) (node (node (lf 26939175854093) (lf 3375433) (lf 26939175854093) (lf 26939175854093)) (node (lf 11216124835161333678096) (lf 116558836432926) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5302231115) (lf 1099000916034355242) (lf 5302231115) (lf 5302231115)) (node (lf 16846250155) (lf 114354578456624) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268893319) (lf 107212047613968) (lf 10268893319) (lf 10268893319)) (node (lf 34638307680295) (lf 9150666020136072118318) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912724066449) (lf 8560027915313891016712) (lf 114912724066449) (lf 114912724066449)) (lf 16577880243))) (node (node (node (lf 7231862348606289805445) (lf 16980549821) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 138548129792016) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638576148527) (lf 116561923440716) (lf 34638576148527) (lf 34638576148527)) (node (lf 1663131) (lf 7674584206371291693076) (lf 1663131) (lf 1663131))) (node (node (lf 42333143965709) (lf 3309861) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941189349415) (lf 105557411708956) (lf 26941189349415) (lf 26941189349415)) (node (lf 117111747322053) (lf 1004417075643023374) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257863) (lf 7231889380094826070054) (lf 15638257863) (lf 15638257863))) (node (node (lf 5436219409) (lf 3391829) (lf 5436219409) (lf 5436219409)) (node (lf 133053122240658) (lf 8855220874082240544808) (lf 133053122240658) (lf 133053122240658)) (node (lf 14027432139) (lf 127558314950704) (lf 14027432139) (lf 14027432139)) (node (lf 2072781) (lf 1044932977064607794) (lf 2072781) (lf 2072781))) (node (node (lf 972861642219094152) (lf 107214061125678) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953558581) (lf 113261777895476) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726248130400632900) (lf 1044909887320358920) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136905641320661))) (node (node (node (lf 1122313) (lf 8523849793) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 98966247473176) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691307167) (lf 9372081013107238862932) (lf 106115691307167) (lf 106115691307167)) (node (lf 1040479) (lf 9002812830075578630164) (lf 1040479) (lf 1040479))) (node (node (lf 43432789794827) (lf 3211569) (lf 43432789794827) (lf 43432789794827)) (node (lf 61026049777679) (lf 9150341752166807830558) (lf 61026049777679) (lf 61026049777679)) (node (lf 8486430125394151096454) (lf 122606552743972) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205487591464) (lf 855775192826708006) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 12013723795) (lf 3195235) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864341) (lf 9150666016837537234984) (lf 64325255864341) (lf 64325255864341)) (node (lf 100948774286038799349235726) (lf 127558314950712) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507191861423) (lf 1071961172301299768) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 4093878285) (lf 14228676692) (lf 4093878285) (lf 4093878285)) (node (lf 66524816023593) (lf 113261912113206) (lf 66524816023593) (lf 66524816023593)) (node (lf 974871) (lf 639588116121894924) (lf 974871) (lf 974871)) (lf 9298262528114529304756)))) (node (node (node (node (lf 1204357) (lf 8121032761) (lf 1204357) (lf 1204357)) (node (lf 4362313753) (lf 9150341744470226436112) (lf 4362313753) (lf 4362313753)) (node (lf 35738222026781) (lf 17046683706) (lf 35738222026781) (lf 35738222026781)) (node (lf 8120901705) (lf 9002866868873060663308) (lf 8120901705) (lf 8120901705))) (node (node (lf 110512261177481) (lf 3178765) (lf 110512261177481) (lf 110512261177481)) (node (lf 89464347826474012186542088) (lf 136349643374616) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 4362592305) (lf 1004407179635572744) (lf 4362592305) (lf 4362592305)) (node (lf 1892547) (lf 7674593222366639472676) (lf 1892547) (lf 1892547))) (node (node (lf 113810124955783) (lf 3506491) (lf 113810124955783) (lf 113810124955783)) (node (lf 26941189333009) (lf 10603675678) (lf 26941189333009) (lf 26941189333009)) (node (lf 128107668906181) (lf 1004417077253636134) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052579047833768) (lf 7674692304856976687146) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 954862087250813074) (lf 3375485) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 846776247694688404) (lf 9298023799943902789678) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 44535523123217) (lf 630578717843881992) (lf 44535523123217) (lf 44535523123217)) (lf 7584161841))) (node (node (node (lf 2483200005) (lf 17114833147) (lf 2483200005) (lf 2483200005)) (node (lf 12148056197) (lf 7527172381168909221904) (lf 12148056197) (lf 12148056197)) (node (lf 138551351550132) (lf 7600977402648716738632) (lf 138551351550132) (lf 138551351550132)) (node (lf 1827037) (lf 1098956382189060110) (lf 1827037) (lf 1827037))) (node (node (lf 11476770955) (lf 3440925) (lf 11476770955) (lf 11476770955)) (node (lf 10994736874783047434250) (lf 98959939239964) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1581244) (lf 1004410478438940684) (lf 1581244) (lf 1581244)) (node (lf 1876165) (lf 1044925280483213348) (lf 1876165) (lf 1876165))) (node (node (lf 44531361898505) (lf 3490121) (lf 44531361898505) (lf 44531361898505)) (node (lf 32439284424723) (lf 136350046027806) (lf 32439284424723) (lf 32439284424723)) (node (lf 15772278987) (lf 122607492284464) (lf 15772278987) (lf 15772278987)) (node (lf 1974507) (lf 855787287454646320) (lf 1974507) (lf 1974507))) (node (node (lf 10671546503) (lf 878301993096364056) (lf 10671546503) (lf 10671546503)) (node (lf 93696104730989123407757334) (lf 100067638165556) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 941365585509941392) (lf 7674593206973476683784) (lf 941365585509941392) (lf 941365585509941392)) (lf 64329148440629))) (node (node (node (lf 4764803079) (lf 8523735103) (lf 4764803079) (lf 4764803079)) (node (lf 100616656707719) (lf 819738698689249304) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823216705583) (lf 139651667968076) (lf 69823216705583) (lf 69823216705583)) (node (lf 6241820749) (lf 6936723450620822208532) (lf 6241820749) (lf 6241820749))) (node (node (lf 9887797112474035109892) (lf 3227943) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 34637904994343) (lf 954868679756480540) (lf 34637904994343) (lf 34637904994343)) (node (lf 8412670170696942895236) (lf 1004392886789505044) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 846767993437683750) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697043081) (lf 3539285) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638579221) (lf 11274764328) (lf 31339638579221) (lf 31339638579221)) (node (lf 14832771277) (lf 846774592051052594) (lf 14832771277) (lf 14832771277)) (node (lf 69826572574767) (lf 7674692309255023198258) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118757524668552) (lf 13087719478) (lf 118757524668552) (lf 118757524668552)) (node (lf 35737953558569) (lf 138550545711156) (lf 35737953558569) (lf 35737953558569)) (node (lf 134705007206549) (lf 936823494652919816) (lf 134705007206549) (lf 134705007206549)) (lf 139104933028069))) (node (node (node (lf 40134926082057) (lf 8389599345) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061863) (lf 100065759117336) (lf 31339370061863) (lf 31339370061863)) (node (lf 140200551833775) (lf 138555109113976) (lf 140200551833775) (lf 140200551833775)) (node (lf 1826975) (lf 1098959680723943444) (lf 1826975) (lf 1826975))) (node (node (lf 43433863667727) (lf 3375413) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015105904807) (lf 7084333437505344225310) (lf 105015105904807) (lf 105015105904807)) (node (lf 44535120437257) (lf 950362886474530852) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404841) (lf 7010609516003201613862) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 46730922074131) (lf 3309929) (lf 46730922074131) (lf 46730922074131)) (node (lf 64324987297813) (lf 7084360467899201519662) (lf 64324987297813) (lf 64324987297813)) (node (lf 131405666967755) (lf 1004410481660166204) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773452463) (lf 1098992666072973368) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 86441664369572064459407374) (lf 16643981379) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 94300641436780481776877608) (lf 138550679928886) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1777863) (lf 666609713886167052) (lf 1777863) (lf 1777863)) (lf 8121147447)))) (node (node (node (node (lf 1597575) (lf 1121531563521933528) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 8855220860888101011472) (lf 319523) (lf 319523)) (node (lf 68723570860061) (lf 113262583201856) (lf 68723570860061) (lf 68723570860061)) (node (lf 16711885013) (lf 6936723447322287325198) (lf 16711885013) (lf 16711885013))) (node (node (lf 7379454313395251101828) (lf 3293453) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402121) (lf 10603446300) (lf 128104447402121) (lf 128104447402121)) (node (lf 4362575921) (lf 1099000913752653832) (lf 4362575921) (lf 4362575921)) (node (lf 1089999768121016514) (lf 90163711967268) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 7600770206283894702214) (lf 3277117) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 62125695688721) (lf 105563719991326) (lf 62125695688721) (lf 62125695688721)) (node (lf 128107668906121) (lf 122606955397162) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960491) (lf 97860293378096) (lf 7449960491) (lf 7449960491))) (node (node (lf 1237015) (lf 3506557) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 113261375242286) (lf 1499191) (lf 1499191)) (node (lf 62127843418129) (lf 6936615357632695353352) (lf 62127843418129) (lf 62127843418129)) (lf 16175194345))) (node (node (node (lf 10000343173) (lf 17114816747) (lf 10000343173) (lf 10000343173)) (node (lf 30239724216359) (lf 7600977371862391160848) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356244511) (lf 8855365006862502707272) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810587) (lf 8560136005003482988558) (lf 1810587) (lf 1810587))) (node (node (lf 13624270987) (lf 3408159) (lf 13624270987) (lf 13624270987)) (node (lf 1548459) (lf 100059450884124) (lf 1548459) (lf 1548459)) (node (lf 1630403) (lf 1099000914021089292) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 7674692301558441803812) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175837705) (lf 3457357) (lf 26939175837705) (lf 26939175837705)) (node (lf 92487031319405306755432466) (lf 9298275992726942973982) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535388921869) (lf 103359663538224) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175112397) (lf 1071960072789655600) (lf 16175112397) (lf 16175112397))) (node (node (lf 1253401) (lf 548892) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 1116991671687921716) (lf 105015642742935) (lf 105015642742935)) (node (lf 696403) (lf 7010528434717234380808) (lf 696403) (lf 696403)) (lf 66528306045013))) (node (node (node (lf 11208302727) (lf 140204310388927) (lf 11208302727) (lf 11208302727)) (node (lf 127005338427527) (lf 6641539518842936737816) (lf 127005338427527) (lf 127005338427527)) (node (lf 69823216672799) (lf 136353267253326) (lf 69823216672799) (lf 69823216672799)) (node (lf 6241755165) (lf 801722100888240148) (lf 6241755165) (lf 6241755165))) (node (node (lf 9731940485) (lf 3457321) (lf 9731940485) (lf 9731940485)) (node (lf 61027123601455) (lf 13825064988) (lf 61027123601455) (lf 61027123601455)) (node (lf 6912811079) (lf 122605479067668) (lf 6912811079) (lf 6912811079)) (node (lf 1908841) (lf 1044926379994775590) (lf 1908841) (lf 1908841))) (node (node (lf 114358941237384) (lf 3490135) (lf 114358941237384) (lf 114358941237384)) (node (lf 29140480991253) (lf 109962437656616) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832738445) (lf 936846585403932722) (lf 14832738445) (lf 14832738445)) (node (lf 110621361578709332567638062) (lf 8560172053591711318066) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10671579283) (lf 12885450816) (lf 10671579283) (lf 10671579283)) (node (lf 66524279136297) (lf 1116992771199549494) (lf 66524279136297) (lf 66524279136297)) (node (lf 9003002018649834406036) (lf 8560136001704948105224) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 136905641205941))) (node (node (node (lf 79791760605869320014209028) (lf 3187075) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57728185999399) (lf 1116976278525132824) (lf 57728185999399) (lf 57728185999399)) (node (lf 1144019871287656622) (lf 9372081032898448162936) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 827427) (lf 8781505944386189901844) (lf 827427) (lf 827427))) (node (node (lf 96216999387275) (lf 3522869) (lf 96216999387275) (lf 96216999387275)) (node (lf 131404458746027) (lf 9371729702649489375262) (lf 131404458746027) (lf 131404458746027)) (node (lf 99135754527527676485877828) (lf 950373881590972452) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789388489) (lf 8781496947082539794470) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 46732801155093) (lf 3342703) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025196665124454420) (lf 9150404811357684154414) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 131405532717199) (lf 1044957721713770556) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372026984762366017710) (lf 8781505966376422457404) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 999886538786652302) (lf 1135039060579942512) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 33539064487979) (lf 1080969471201902650) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728663) (lf 7010510422517748121612) (lf 1728663) (lf 1728663)) (lf 17114800375))))) (node (node (node (node (node (lf 90117) (lf 17114783975) (lf 90117) (lf 90117)) (node (lf 2080612377) (lf 1080943082922541072) (lf 2080612377) (lf 2080612377)) (node (lf 94902964506261946789871642) (lf 13690830906) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1630359) (lf 1098955282677432332) (lf 1630359) (lf 1630359))) (node (node (lf 84122371432581) (lf 3260675) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833158153) (lf 9150449835259330035736) (lf 31338833158153) (lf 31338833158153)) (node (lf 1581121) (lf 1004392885984198664) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 9003056024455457079316) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 96217938927759) (lf 3506487) (lf 96217938927759) (lf 96217938927759)) (node (lf 131404458745999) (lf 819741997492781086) (lf 131404458745999) (lf 131404458745999)) (node (lf 128106595147973) (lf 1004396186532397094) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803241) (lf 882798990016774186) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 117108257235091) (lf 3252619) (lf 117108257235091) (lf 117108257235091)) (node (lf 99517816152213) (lf 1144009971319914542) (lf 99517816152213) (lf 99517816152213)) (node (lf 8781650092566125265038) (lf 1071979319612260414) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974385) (lf 8781587031169715273788) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1089541) (lf 136905574121688) (lf 1089541) (lf 1089541)) (node (lf 10773348927599102173218) (lf 819734300911386640) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 11658630518499585720348) (lf 131954281152576) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 761931) (lf 846754799298150414) (lf 761931) (lf 761931))) (node (node (lf 1006739467) (lf 3522835) (lf 1006739467) (lf 1006739467)) (node (lf 127554691580040) (lf 1116985074618007580) (lf 127554691580040) (lf 127554691580040)) (node (lf 532537) (lf 1004396184787566604) (lf 532537) (lf 532537)) (node (lf 7852564517) (lf 801730897383931940) (lf 7852564517) (lf 7852564517))) (node (node (lf 1187857) (lf 3178821) (lf 1187857) (lf 1187857)) (node (lf 11215908654132681310224) (lf 9150503881753393463326) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8560262142083443769480) (lf 1004417077522071594) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846282987) (lf 1098976173398310960) (lf 16846282987) (lf 16846282987))) (node (node (lf 3691175943) (lf 3473791) (lf 3691175943) (lf 3691175943)) (node (lf 34638441930791) (lf 136351119769646) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178595529) (lf 738665109437841416) (lf 132505178595529) (lf 132505178595529)) (lf 1990771))) (node (node (node (lf 11074183301) (lf 16980599029) (lf 11074183301) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 116557896908816) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356146207) (lf 139651399532616) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056403) (lf 738671706507608084) (lf 2056403) (lf 2056403))) (node (node (lf 15944059559947) (lf 3195173) (lf 15944059559947) (lf 15944059559947)) (node (lf 1548429) (lf 1080963973643681820) (lf 1548429) (lf 1548429)) (node (lf 42336097181701) (lf 122605076414478) (lf 42336097181701) (lf 42336097181701)) (node (lf 7449927719) (lf 9002866882067200196644) (lf 7449927719) (lf 7449927719))) (node (node (lf 3288473609) (lf 3457359) (lf 3288473609) (lf 3288473609)) (node (lf 100067639189650) (lf 7379481348182792060968) (lf 100067639189650) (lf 100067639189650)) (node (lf 12248998395249496195084) (lf 116011630624816) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16980418765) (lf 846774590507515954) (lf 16980418765) (lf 16980418765))) (node (node (lf 84122774184073) (lf 878307491728326696) (lf 84122774184073) (lf 84122774184073)) (node (lf 1107986125593821334) (lf 9298023803242437673012) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728659) (lf 846751500763267080) (lf 1728659) (lf 1728659)) (lf 112434676543674628493180980))) (node (node (node (lf 11208417415) (lf 9408965512754617893054) (lf 11208417415) (lf 11208417415)) (node (lf 1035927981128999046) (lf 6715371531134182948888) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 106115691372719) (lf 136353669906516) (lf 106115691372719) (lf 106115691372719)) (node (lf 138553297895628) (lf 801722101290909716) (lf 138553297895628) (lf 138553297895628))) (node (node (lf 25840603766799) (lf 3309867) (lf 25840603766799) (lf 25840603766799)) (node (lf 61027123585067) (lf 17046683676) (lf 61027123585067) (lf 61027123585067)) (node (lf 13490512007) (lf 1004393987374891044) (lf 13490512007) (lf 13490512007)) (node (lf 66527500509225) (lf 7674647266661679644710) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10134659219) (lf 3490139) (lf 10134659219) (lf 10134659219)) (node (lf 64325524332597) (lf 136350717116456) (lf 64325524332597) (lf 64325524332597)) (node (lf 43435743043599) (lf 107757710114872) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192058031) (lf 1044938474622779448) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 33537051025421) (lf 13691805772) (lf 33537051025421) (lf 33537051025421)) (node (lf 31339638497305) (lf 9371810780636921724982) (lf 31339638497305) (lf 31339638497305)) (node (lf 680007) (lf 8560226073697495678984) (lf 680007) (lf 680007)) (lf 9298276040563618513108)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8121131113) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362330137) (lf 7084306408210998558736) (lf 4362330137) (lf 4362330137)) (node (lf 94905178115550791936065562) (lf 16107044922) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 5973385289) (lf 8560136003903971360780) (lf 5973385289) (lf 5973385289))) (node (node (lf 110511187370117) (lf 3211529) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728186064937) (lf 116558433779736) (lf 57728186064937) (lf 57728186064937)) (node (lf 35738356228145) (lf 122604673695752) (lf 35738356228145) (lf 35738356228145)) (node (lf 1876163) (lf 747687701855387684) (lf 1876163) (lf 1876163))) (node (node (lf 113810124955787) (lf 3359035) (lf 113810124955787) (lf 113810124955787)) (node (lf 1071961176664260750) (lf 9371765731446508404766) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 128106595147913) (lf 1004406082137194534) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063144) (lf 1071950177184972842) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 117110136283269) (lf 3473785) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702859460773) (lf 105564793733166) (lf 134702859460773) (lf 134702859460773)) (node (lf 62127843434573) (lf 1071984269629177960) (lf 62127843434573) (lf 62127843434573)) (lf 7584210993))) (node (node (node (lf 1409392645) (lf 8523833403) (lf 1409392645) (lf 1409392645)) (node (lf 12148088997) (lf 105562780467216) (lf 12148088997) (lf 12148088997)) (node (lf 139101174472885) (lf 9150666030031676768320) (lf 139101174472885) (lf 139101174472885)) (node (lf 1007699) (lf 8781451897892126474254) (lf 1007699) (lf 1007699))) (node (node (lf 5033517067) (lf 3473689) (lf 5033517067) (lf 5033517067)) (node (lf 58827831861259) (lf 11677319196) (lf 58827831861259) (lf 58827831861259)) (node (lf 12953567420) (lf 1004406080392364044) (lf 12953567420) (lf 12953567420)) (node (lf 15638241477) (lf 9002812838871671652388) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361898509) (lf 3408201) (lf 44531361898509) (lf 44531361898509)) (node (lf 11216124835161333628944) (lf 9150539910550412492830) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 7181279307) (lf 97862105317424) (lf 7181279307) (lf 7181279307)) (node (lf 15772246187) (lf 127550328602672) (lf 15772246187) (lf 15772246187))) (node (node (lf 12282175639) (lf 13087408144) (lf 12282175639) (lf 12282175639)) (node (lf 93694038668630720082395158) (lf 9298239972726016966702) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132505178579089) (lf 747672308155727880) (lf 132505178579089) (lf 132505178579089)) (lf 16846315699))) (node (node (node (lf 1105927) (lf 16980353213) (lf 1105927) (lf 1105927)) (node (lf 100617059377319) (lf 139647641436176) (lf 100617059377319) (lf 100617059377319)) (node (lf 34638576148511) (lf 131955086458956) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056347) (lf 9002749779680795328532) (lf 2056347) (lf 2056347))) (node (node (lf 42333143932933) (lf 3326245) (lf 42333143932933) (lf 42333143932933)) (node (lf 34637904994347) (lf 475164) (lf 34637904994347) (lf 34637904994347)) (node (lf 8412670172896167502018) (lf 1044957718626762766) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257831) (lf 8781415882289246978086) (lf 15638257831) (lf 15638257831))) (node (node (lf 79724190736521) (lf 3424597) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482805) (lf 9371729708147047514152) (lf 1482805) (lf 1482805)) (node (lf 13758980293) (lf 130856849883184) (lf 13758980293) (lf 13758980293)) (node (lf 1135039063198040268) (lf 1071954575231483954) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 118757524684948) (lf 13087653934) (lf 118757524684948) (lf 118757524684948)) (node (lf 31339772813353) (lf 116560312827956) (lf 31339772813353) (lf 31339772813353)) (node (lf 102762089264516544363790356) (lf 1071931485487235080) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 136905641320629))) (node (node (node (lf 40134925950981) (lf 8523817073) (lf 40134925950981) (lf 40134925950981)) (node (lf 31338833174565) (lf 9150395792063801491480) (lf 31338833174565) (lf 31338833174565)) (node (lf 140200686117039) (lf 136355548954736) (lf 140200686117039) (lf 140200686117039)) (node (lf 778271) (lf 846758097833099284) (lf 778271) (lf 778271))) (node (node (lf 43433863536651) (lf 3244337) (lf 43433863536651) (lf 43433863536651)) (node (lf 61027123585039) (lf 9297915704756752678942) (lf 61027123585039) (lf 61027123585039)) (node (lf 1646665) (lf 1004400584444756004) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205353373736) (lf 936839987327336486) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 12013756563) (lf 3309923) (lf 12013756563) (lf 12013756563)) (node (lf 33538661720085) (lf 9372080988917983051816) (lf 33538661720085) (lf 33538661720085)) (node (lf 100949364644900102929465358) (lf 130856849883192) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773485263) (lf 1098982770468175928) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 33537050976269) (lf 1080980471888609364) (lf 33537050976269) (lf 33537050976269)) (node (lf 66524816023577) (lf 116560447045686) (lf 66524816023577) (lf 66524816023577)) (node (lf 103367511432038938879508502) (lf 6936615359831718608908) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 9298276040562678857908)))) (node (node (node (node (lf 1597573) (lf 113643491687329514818043960) (lf 1597573) (lf 1597573)) (node (lf 4362313745) (lf 6641611572038928285712) (lf 4362313745) (lf 4362313745)) (node (lf 68723839311931) (lf 109964048269376) (lf 68723839311931) (lf 68723839311931)) (node (lf 5973286937) (lf 666610813397794830) (lf 5973286937) (lf 5973286937))) (node (node (lf 110512261243017) (lf 3195149) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826477860678582280) (lf 138548666662936) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 532543) (lf 1004417075240370184) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 8560036937906308562980) (lf 1990891) (lf 1990891))) (node (node (lf 113811198697607) (lf 3522875) (lf 113811198697607) (lf 113811198697607)) (node (lf 62125695688745) (lf 1116979577060016158) (lf 62125695688745) (lf 62125695688745)) (node (lf 128106595131529) (lf 1044957720237375526) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052578913616040) (lf 8560136020396645777450) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7822230218758660702340) (lf 3391869) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098981675319574692) (lf 9371810776238875213870) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 62127843434513) (lf 6936606350433440595976) (lf 62127843434513) (lf 62127843434513)) (lf 62129454063665))) (node (node (node (lf 4630683653) (lf 16980599027) (lf 4630683653) (lf 4630683653)) (node (lf 15369412773) (lf 7600959357463881646096) (lf 15369412773) (lf 15369412773)) (node (lf 1564735) (lf 112163608428616) (lf 1564735) (lf 1564735)) (node (lf 1810643) (lf 7010609502809062080526) (lf 1810643) (lf 1810643))) (node (node (lf 13624254603) (lf 3490077) (lf 13624254603) (lf 13624254603)) (node (lf 11745452171) (lf 12080021532) (lf 11745452171) (lf 11745452171)) (node (lf 565315) (lf 1004417075508805644) (lf 565315) (lf 565315)) (node (lf 1876133) (lf 1098968476816965668) (lf 1876133) (lf 1876133))) (node (node (lf 3288473615) (lf 3342667) (lf 3288473615) (lf 3288473615)) (node (lf 63225878470707) (lf 138549069316126) (lf 63225878470707) (lf 63225878470707)) (node (lf 13893197963) (lf 5570494512) (lf 13893197963) (lf 13893197963)) (node (lf 16980467917) (lf 882808885621522480) (lf 16980467917) (lf 16980467917))) (node (node (lf 12282224791) (lf 13087473688) (lf 12282224791) (lf 12282224791)) (node (lf 93696104730988573316399126) (lf 9150404814656219037748) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1080978823360118928) (lf 8560036922513145774088) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 68727597867109))) (node (node (node (lf 2617368583) (lf 115457101795695841518534718) (lf 2617368583) (lf 2617368583)) (node (lf 127005875314855) (lf 864774695634042904) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216705567) (lf 9298276018015710412876) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369941) (lf 7010510426915794632724) (lf 8389369941) (lf 8389369941))) (node (node (lf 9731940491) (lf 3309863) (lf 9731940491) (lf 9731940491)) (node (lf 26941189316623) (lf 12885426204) (lf 26941189316623) (lf 26941189316623)) (node (lf 8412670172895966150788) (lf 1004396185324437524) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 855775192826642470) (lf 16577781927) (lf 16577781927))) (node (node (lf 79724123619464) (lf 3359063) (lf 79724123619464) (lf 79724123619464)) (node (lf 64325255864371) (lf 105564391079976) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027432077) (lf 846774592856358962) (lf 14027432077) (lf 14027432077)) (node (lf 62129856700463) (lf 8781496953679609561138) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 2080612379) (lf 107215269134394) (lf 2080612379) (lf 2080612379)) (node (lf 35737953558553) (lf 139650057355316) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704470204565) (lf 1044909887320424456) (lf 134704470204565) (lf 134704470204565)) (lf 139104933028053))) (node (node (node (lf 79790579942186610048679940) (lf 8389599297) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 9150404799263056248856) (lf 26940786663433) (lf 26940786663433)) (node (lf 140200551833759) (lf 139654620758136) (lf 140200551833759) (lf 140200551833759)) (node (lf 843877) (lf 7231970434992514236436) (lf 843877) (lf 843877))) (node (node (lf 81604190059559036492267526) (lf 3391797) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 96218744414351) (lf 95668115193886) (lf 96218744414351) (lf 96218744414351)) (node (lf 57730333745221) (lf 1004406082002976804) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835915977) (lf 7231970444888118886438) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 29139004497941) (lf 3342697) (lf 29139004497941) (lf 29139004497941)) (node (lf 93089501971846011145191444) (lf 98967723868206) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 131405666967751) (lf 950373883201585212) (lf 131405666967751) (lf 131405666967751)) (node (lf 131407143362735) (lf 1099005860212703288) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 87421577519247) (lf 16644595832) (lf 87421577519247) (lf 87421577519247)) (node (lf 94300641436780481642561560) (lf 139650191573046) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 2023641) (lf 6936714439023520940044) (lf 2023641) (lf 2023641)) (lf 8523800631)))) (node (node (node (node (lf 1204363) (lf 136905708437736) (lf 1204363) (lf 1204363)) (node (lf 352291) (lf 9150368766067990708240) (lf 352291) (lf 352291)) (node (lf 35738221977629) (lf 9371873836529263165504) (lf 35738221977629) (lf 35738221977629)) (node (lf 14564368537) (lf 8781397854696597929998) (lf 14564368537) (lf 14564368537))) (node (node (lf 7379454317793297612932) (lf 3162383) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104447385737) (lf 1116979577059786780) (lf 128104447385737) (lf 128104447385737)) (node (lf 4362575921) (lf 1004380791624548364) (lf 4362575921) (lf 4362575921)) (node (lf 1876069) (lf 846766893926055972) (lf 1876069) (lf 1876069))) (node (node (lf 7600842263877932630150) (lf 3162431) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737416572945) (lf 8855301933377975222302) (lf 35737416572945) (lf 35737416572945)) (node (lf 8560262142083443769540) (lf 122606955462698) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958123) (lf 846774590507466800) (lf 1958123) (lf 1958123))) (node (node (lf 2080579607) (lf 3359103) (lf 2080579607) (lf 2080579607)) (node (lf 34638441930803) (lf 8855364992568851546158) (lf 34638441930803) (lf 34638441930803)) (node (lf 62127843385361) (lf 7674485120582419595272) (lf 62127843385361) (lf 62127843385361)) (lf 16175194321))) (node (node (node (lf 11074084997) (lf 2072701) (lf 11074084997) (lf 11074084997)) (node (lf 56628540153895) (lf 112159850332176) (lf 56628540153895) (lf 56628540153895)) (node (lf 69823350956091) (lf 116561655005256) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827019) (lf 8781496933888400261134) (lf 1827019) (lf 1827019))) (node (node (lf 11476885643) (lf 3440927) (lf 11476885643) (lf 11476885643)) (node (lf 1400973) (lf 864791188308672540) (lf 1400973) (lf 1400973)) (node (lf 1663171) (lf 1004392886386851854) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 8560136017098110894116) (lf 1892455) (lf 1892455))) (node (node (lf 44531361882121) (lf 3490125) (lf 44531361882121) (lf 44531361882121)) (node (lf 100617462112403) (lf 6641611585233067819048) (lf 100617462112403) (lf 100617462112403)) (node (lf 42336231399437) (lf 116011093688368) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974501) (lf 1098981670956531760) (lf 1974501) (lf 1974501))) (node (node (lf 1677893641) (lf 1597468) (lf 1677893641) (lf 1677893641)) (node (lf 135802505322663) (lf 7822284277342989189172) (lf 135802505322663) (lf 135802505322663)) (node (lf 679955) (lf 7674611221371986198536) (lf 679955) (lf 679955)) (lf 66528305913909))) (node (node (node (lf 13355786375) (lf 1148555360443678942) (lf 13355786375) (lf 13355786375)) (node (lf 127005875298439) (lf 6715326495137909162008) (lf 127005875298439) (lf 127005875298439)) (node (lf 69823216607263) (lf 138552290541646) (lf 69823216607263) (lf 69823216607263)) (node (lf 8389369885) (lf 81367618945044) (lf 8389369885) (lf 8389369885))) (node (node (lf 112709673787525) (lf 3506473) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026184060943) (lf 14227767324) (lf 61026184060943) (lf 61026184060943)) (node (lf 4899528711) (lf 1004407180440879124) (lf 4899528711) (lf 4899528711)) (node (lf 66528037642341) (lf 1071947978161651750) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 114358941221000) (lf 3539287) (lf 114358941221000) (lf 114358941221000)) (node (lf 64324987412517) (lf 112161460944936) (lf 64324987412517) (lf 64324987412517)) (node (lf 8117504253868195217548) (lf 1071979318806954034) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203907735787) (lf 9003056040948131495986) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671579275) (lf 13087801408) (lf 10671579275) (lf 10671579275)) (node (lf 66524279136281) (lf 1144014369366425654) (lf 66524279136281) (lf 66524279136281)) (node (lf 9002984002601856041108) (lf 8781496930589865377800) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 136905641074869))) (node (node (node (lf 84122371432583) (lf 3195139) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112241161) (lf 1134990677303050264) (lf 57727112241161) (lf 57727112241161)) (node (lf 1144019871287656606) (lf 1004379691844468744) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 876647) (lf 9002866873271107174420) (lf 876647) (lf 876647))) (node (node (lf 113809185431691) (lf 3359031) (lf 113809185431691) (lf 113809185431691)) (node (lf 131403384971407) (lf 6715425577628246376478) (lf 131403384971407) (lf 131403384971407)) (node (lf 99135164195684672269221896) (lf 1004417077119418404) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789388457) (lf 9002857875967457067046) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 46732801187861) (lf 3457393) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593222676) (lf 9371765740242601426990) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 131405532684431) (lf 1071979319478042684) (lf 131405532684431) (lf 131405532684431)) (node (lf 8855513644349823500462) (lf 7674728343549600366652) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 999903581552459926) (lf 7084234350616960499728) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 67624059232307) (lf 1116998268757737530) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827015) (lf 6936741460621285212172) (lf 1827015) (lf 1827015)) (lf 16712130791))))) (node (node (node (node (node (lf 155653) (lf 17114783927) (lf 155653) (lf 155653)) (node (lf 2080612369) (lf 7084261372214724771856) (lf 2080612369) (lf 2080612369)) (node (lf 94905178124558541550665770) (lf 13825065018) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2023575) (lf 7010609501709550452748) (lf 2023575) (lf 2023575))) (node (node (lf 92918464454789) (lf 3285391) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728185999397) (lf 109961363914776) (lf 57728185999397) (lf 57728185999397)) (node (lf 35738356260921) (lf 1004393985495842824) (lf 35738356260921) (lf 35738356260921)) (node (lf 1892581) (lf 6272640672762163413028) (lf 1892581) (lf 1892581))) (node (node (lf 113810124972175) (lf 3178809) (lf 113810124972175) (lf 113810124972175)) (node (lf 855780147877691534) (lf 7084369466302363254814) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 110514274869385) (lf 122606686961702) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789159081) (lf 6936777505910978658346) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 99516071190661) (lf 3375481) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322573477) (lf 7379562416274619760686) (lf 134702322573477) (lf 134702322573477)) (node (lf 8781650092016033906830) (lf 1099000917779185732) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211049) (lf 8781695117560772362300) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 872488965) (lf 2056315) (lf 872488965) (lf 872488965)) (node (lf 10773348921001831055364) (lf 100065222246416) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 11658900736126696767540) (lf 136352327729216) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1007709) (lf 1098956382188994574) (lf 1007709) (lf 1007709))) (node (node (lf 2885787659) (lf 3277077) (lf 2885787659) (lf 2885787659)) (node (lf 127554691563656) (lf 819750793317302300) (lf 127554691563656) (lf 127554691563656)) (node (lf 532529) (lf 122604942131212) (lf 532529) (lf 532529)) (node (lf 6778560549) (lf 6936777502612443775012) (lf 6778560549) (lf 6778560549))) (node (node (lf 9346855575561) (lf 3293509) (lf 9346855575561) (lf 9346855575561)) (node (lf 11216124835161333678120) (lf 113260301500446) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8560262142083443753096) (lf 1044957720505810986) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943819) (lf 103358120001584) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268893331) (lf 3506559) (lf 10268893331) (lf 10268893331)) (node (lf 31339772698647) (lf 138550143057966) (lf 31339772698647) (lf 31339772698647)) (node (lf 114912858284177) (lf 6936714436824497684488) (lf 114912858284177) (lf 114912858284177)) (lf 7852679219))) (node (node (node (lf 13221666949) (lf 16980598973) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952419553314) (lf 131951059927056) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 69823350956079) (lf 113263388508236) (lf 69823350956079) (lf 69823350956079)) (node (lf 1728667) (lf 6936714443421567451156) (lf 1728667) (lf 1728667))) (node (node (lf 42333143932939) (lf 3227941) (lf 42333143932939) (lf 42333143932939)) (node (lf 103365502861452) (lf 1116992771199516700) (lf 103365502861452) (lf 103365502861452)) (node (lf 97926681079912863791333380) (lf 1004406080526581774) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 9002947946860493013028) (lf 16040927463) (lf 16040927463))) (node (node (lf 5435957257) (lf 3539279) (lf 5435957257) (lf 5435957257)) (node (lf 133053122248883) (lf 7600842277067709333544) (lf 133053122248883) (lf 133053122248883)) (node (lf 12249052440094493458444) (lf 122608700391472) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 2072805) (lf 855781789896474674) (lf 2072805) (lf 2072805))) (node (node (lf 119307280490633) (lf 13087604776) (lf 119307280490633) (lf 119307280490633)) (node (lf 1107989974220062870) (lf 109963242962996) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1744981) (lf 855758700152225800) (lf 1744981) (lf 1744981)) (lf 112434676557187076642734132))) (node (node (node (lf 13356032135) (lf 8523849849) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981531652230) (lf 92369177608216) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 106115691372703) (lf 138552693194836) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826911) (lf 7010564470111323176980) (lf 1826911) (lf 1826911))) (node (node (lf 43432789811215) (lf 3457327) (lf 43432789811215) (lf 43432789811215)) (node (lf 61026049810447) (lf 1135043453861691420) (lf 61026049810447) (lf 61026049810447)) (node (lf 15503843527) (lf 1004396186398179364) (lf 15503843527) (lf 15503843527)) (node (lf 108807751488355205487820840) (lf 8781451911086266007590) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10403094675) (lf 3318163) (lf 10403094675) (lf 10403094675)) (node (lf 31339638464533) (lf 138549740404776) (lf 31339638464533) (lf 31339638464533)) (node (lf 61028197556239) (lf 116011630624824) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735759) (lf 1071960072789655608) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1946329101) (lf 1080976073842098252) (lf 1946329101) (lf 1946329101)) (node (lf 66524279119913) (lf 109963377180726) (lf 66524279119913) (lf 66524279119913)) (node (lf 974919) (lf 8781587002582412951560) (lf 974919) (lf 974919)) (lf 9298276040563618513076)))) (node (node (node (node (lf 1106053) (lf 8121131065) (lf 1106053) (lf 1106053)) (node (lf 4362330129) (lf 92368640737296) (lf 4362330129) (lf 4362330129)) (node (lf 1548349) (lf 16643981370) (lf 1548349) (lf 1548349)) (node (lf 8120901717) (lf 8781496932788888633356) (lf 8120901717) (lf 8120901717))) (node (node (lf 92919001391241) (lf 3227913) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727649128457) (lf 9150539907251877609496) (lf 57727649128457) (lf 57727649128457)) (node (lf 4362592313) (lf 122604673761288) (lf 4362592313) (lf 4362592313)) (node (lf 1925351) (lf 6936723459416915230756) (lf 1925351) (lf 1925351))) (node (node (lf 113811198697611) (lf 3391803) (lf 113811198697611) (lf 113811198697611)) (node (lf 1071961176664227982) (lf 864777994169171998) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 128107132035269) (lf 1004407181648838694) (lf 128107132035269) (lf 128107132035269)) (node (lf 8855486620552901755048) (lf 7010609518202224869418) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 810731505810817156) (lf 3187075) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702859460757) (lf 8855301942174068244526) (lf 134702859460757) (lf 134702859460757)) (node (lf 44535523155985) (lf 1099005867393450088) (lf 44535523155985) (lf 44535523155985)) (lf 62129856716849))) (node (node (node (lf 2483134469) (lf 8255332411) (lf 2483134469) (lf 2483134469)) (node (lf 11342749829) (lf 8855301925681393827856) (lf 11342749829) (lf 11342749829)) (node (lf 16980123837) (lf 9372026958916594040896) (lf 16980123837) (lf 16980123837)) (node (lf 1007643) (lf 846754799298215950) (lf 1007643) (lf 1007643))) (node (node (lf 9597722763) (lf 3490073) (lf 9597722763) (lf 9597722763)) (node (lf 10994520702000933650442) (lf 1080959575597105180) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12953567420) (lf 950363984375562252) (lf 12953567420) (lf 12953567420)) (node (lf 15638241445) (lf 846766893926121508) (lf 15638241445) (lf 15638241445))) (node (node (lf 1140973577) (lf 3424585) (lf 1140973577) (lf 1140973577)) (node (lf 1466419) (lf 9298113863140357341214) (lf 1466419) (lf 1466419)) (node (lf 99740291179273090748661770) (lf 116010422517808) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16980517099) (lf 130849266139184) (lf 16980517099) (lf 16980517099))) (node (node (lf 10671546515) (lf 878288798956634136) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123407855654) (lf 9372026949020989390894) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132505178546321) (lf 747672308692598792) (lf 132505178546321) (lf 132505178546321)) (lf 9224480056519836713138))) (node (node (node (lf 1006706695) (lf 1139548161054572732) (lf 1006706695) (lf 1006706695)) (node (lf 96218610196615) (lf 9150666003643397701648) (lf 96218610196615) (lf 96218610196615)) (node (lf 69823216705591) (lf 136353133035596) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956932425629850) (lf 747678905225494548) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 9887580933094851559428) (lf 3162407) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26941189349391) (lf 136347495383068) (lf 26941189349391) (lf 26941189349391)) (node (lf 7822338331541218279556) (lf 1071979316391034894) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577847527) (lf 801731996492890150) (lf 16577847527) (lf 16577847527))) (node (node (lf 114908697059469) (lf 3473749) (lf 114908697059469) (lf 114908697059469)) (node (lf 33538930286643) (lf 98967321215016) (lf 33538930286643) (lf 33538930286643)) (node (lf 13758980237) (lf 134155384815664) (lf 13758980237) (lf 13758980237)) (node (lf 1957999) (lf 1098976173398360114) (lf 1957999) (lf 1957999))) (node (node (lf 972861642219094152) (lf 1144021519413788718) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339772813337) (lf 131953475846196) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762974726248130400632852) (lf 7674647250169005228040) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664576213))) (node (node (node (lf 40133852274697) (lf 8523817025) (lf 40133852274697) (lf 40133852274697)) (node (lf 22542605918217) (lf 9371756720948718764056) (lf 22542605918217) (lf 22542605918217)) (node (lf 140200686117023) (lf 138554572243056) (lf 140200686117023) (lf 140200686117023)) (node (lf 1827023) (lf 882786895388934164) (lf 1827023) (lf 1827023))) (node (node (lf 43432789794823) (lf 3162419) (lf 43432789794823) (lf 43432789794823)) (node (lf 91277957943850287122137102) (lf 6715398556030482104350) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 57729259987013) (lf 90165523972132) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803303) (lf 1044926379994841126) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7748434236364146507923) (lf 3211625) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325524299813) (lf 6715425586424339398702) (lf 64325524299813) (lf 64325524299813)) (node (lf 100949364644900102929432590) (lf 134155384815672) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773485231) (lf 1098986069003108408) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 85837127663780156267462668) (lf 16107724912) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 66524279021593) (lf 131953610063926) (lf 66524279021593) (lf 66524279021593)) (node (lf 1777875) (lf 6051198665889813790732) (lf 1777875) (lf 1777875)) (lf 2023543)))) (node (node (node (node (lf 1138823) (lf 136905775554793) (lf 1138823) (lf 1138823)) (node (lf 4362280977) (lf 7084333429808762830864) (lf 4362280977) (lf 4362280977)) (node (lf 33539064504349) (lf 8855337980866691924032) (lf 33539064504349) (lf 33539064504349)) (node (lf 8120901657) (lf 6936714440123032567822) (lf 8120901657) (lf 8120901657))) (node (node (lf 6198790635083801870468) (lf 3244301) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 139648178307096) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738222010417) (lf 1044957718224109576) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925315) (lf 6936741473815424745508) (lf 1925315) (lf 1925315))) (node (node (lf 113811198828687) (lf 3178813) (lf 113811198828687) (lf 113811198828687)) (node (lf 35737416622097) (lf 1144001175226892318) (lf 35737416622097) (lf 35737416622097)) (node (lf 128107668971721) (lf 1071979318001647654) (lf 128107668971721) (lf 128107668971721)) (node (lf 1925227) (lf 8781496949281563050026) (lf 1925227) (lf 1925227))) (node (node (lf 954862087049461892) (lf 3416479) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098977826827436180) (lf 109962840309806) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 62127843418185) (lf 7674476113383164837896) (lf 62127843418185) (lf 62127843418185)) (lf 7583965233))) (node (node (node (lf 4630814725) (lf 16980599019) (lf 4630814725) (lf 4630814725)) (node (lf 1026919682362613892) (lf 109960827043856) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 35738356244535) (lf 8855355999663247949896) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810635) (lf 7231970431693979353102) (lf 1810635) (lf 1810635))) (node (node (lf 10403045515) (lf 3522845) (lf 10403045515) (lf 10403045515)) (node (lf 128654538793098) (lf 1116991671687872540) (lf 128654538793098) (lf 128654538793098)) (node (lf 614467) (lf 1044957718492545036) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 7010609514903689986084) (lf 16443547845) (lf 16443547845))) (node (node (lf 44533509398543) (lf 3375437) (lf 44533509398543) (lf 44533509398543)) (node (lf 92487031319406406334308386) (lf 139648580960286) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8634004080183119200394) (lf 14160429104) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2072811) (lf 936852081955274800) (lf 2072811) (lf 2072811))) (node (node (lf 12282159239) (lf 107215269134364) (lf 12282159239) (lf 12282159239)) (node (lf 105015642841255) (lf 9371765743541136310324) (lf 105015642841255) (lf 105015642841255)) (node (lf 1080978823360086160) (lf 765686706665242632) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 68727597867093))) (node (node (node (lf 9597689991) (lf 140204578889919) (lf 9597689991) (lf 9597689991)) (node (lf 100617059360903) (lf 10200776728) (lf 100617059360903) (lf 100617059360903)) (node (lf 34638307647519) (lf 116562057658446) (lf 34638307647519) (lf 34638307647519)) (node (lf 6241820701) (lf 765693303735009300) (lf 6241820701) (lf 6241820701))) (node (node (lf 112709673787531) (lf 3326247) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026184060967) (lf 13422362652) (lf 61026184060967) (lf 61026184060967)) (node (lf 1630279) (lf 81369430884372) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 882796790993518630) (lf 15503777959) (lf 15503777959))) (node (node (lf 936828446616682632) (lf 3424599) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 33538661834789) (lf 8855301938875533361192) (lf 33538661834789) (lf 33538661834789)) (node (lf 14832738501) (lf 1004410480989077554) (lf 14832738501) (lf 14832738501)) (node (lf 69826438094895) (lf 9002857882564526833714) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3959660571) (lf 1597498) (lf 3959660571) (lf 3959660571)) (node (lf 66524816023607) (lf 864791188308705334) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003002018649834406084) (lf 1098953083654176776) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139104933028021))) (node (node (node (lf 79791760605864921497911300) (lf 8389533761) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128487) (lf 9371765728147973521432) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200551768223) (lf 139654889193596) (lf 140200551768223) (lf 140200551768223)) (node (lf 876645) (lf 9002857866071852417044) (lf 876645) (lf 876645))) (node (node (lf 81605370723237347941498886) (lf 3424565) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131403384971431) (lf 8855220868584682405918) (lf 131403384971431) (lf 131403384971431)) (node (lf 57729259970569) (lf 1004407181514620964) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915945) (lf 7674692302657953431590) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 46731190542357) (lf 3162479) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025198314593337380) (lf 819750793585803310) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912858267791) (lf 1004417078730031164) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773255855) (lf 7231979464182001549372) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 105014032031887) (lf 16913031292) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638710399027) (lf 927847081589604410) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777815) (lf 7010501415318493364236) (lf 1777815) (lf 1777815)) (lf 7986798647)))) (node (node (node (node (lf 1597579) (lf 136905708437720) (lf 1597579) (lf 1597579)) (node (lf 417827) (lf 9371729694952907980816) (lf 417827) (lf 417827)) (node (lf 68723839311925) (lf 116561118134336) (lf 68723839311925) (lf 68723839311925)) (node (lf 16711885001) (lf 6936741461720796839950) (lf 16711885001) (lf 16711885001))) (node (node (lf 7379454317793767399558) (lf 3293455) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 92919873962120) (lf 783718697226534940) (lf 92919873962120) (lf 92919873962120)) (node (lf 532541) (lf 1004384090159480844) (lf 532541) (lf 532541)) (node (lf 7047258181) (lf 936838887815643172) (lf 7047258181) (lf 7047258181))) (node (node (lf 7600842271574581174410) (lf 3211583) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 62126769446953) (lf 9371810767442782191646) (lf 62126769446953) (lf 62126769446953)) (node (lf 7969930299079227113608) (lf 1004406082405629994) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2056427) (lf 855781789896425520) (lf 2056427) (lf 2056427))) (node (node (lf 3691192343) (lf 3383707) (lf 3691192343) (lf 3691192343)) (node (lf 31339772796967) (lf 9371873826633658515502) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912858317001) (lf 7674512142180183867400) (lf 114912858317001) (lf 114912858317001)) (lf 132507192074449))) (node (node (node (lf 13221568645) (lf 8389615733) (lf 13221568645) (lf 13221568645)) (node (lf 30239724199943) (lf 8855355968876922372112) (lf 30239724199943) (lf 30239724199943)) (node (lf 35738356211759) (lf 131954818023496) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056415) (lf 6125057704176870785044) (lf 2056415) (lf 2056415))) (node (node (lf 13624500363) (lf 3473695) (lf 13624500363) (lf 13624500363)) (node (lf 12684927117) (lf 918834384642424860) (lf 12684927117) (lf 12684927117)) (node (lf 1613893) (lf 1004393985898496014) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 8781496945983028166692) (lf 7449944167) (lf 7449944167))) (node (node (lf 3288473613) (lf 3359055) (lf 3288473613) (lf 3288473613)) (node (lf 133602945179827) (lf 6715398561528040243240) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535388872717) (lf 103360468844592) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980517069) (lf 1098982770468175920) (lf 16980517069) (lf 16980517069))) (node (node (lf 3825410069) (lf 138551552344092) (lf 3825410069) (lf 3825410069)) (node (lf 855784546461073558) (lf 105565196386356) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1745107) (lf 8781415865796572561416) (lf 1745107) (lf 1745107)) (lf 68727329169461))) (node (node (node (lf 10134610055) (lf 1148555360443547838) (lf 10134610055) (lf 10134610055)) (node (lf 819750800968704134) (lf 7822131139562495524888) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 96111964126363120197550110) (lf 139651802185806) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832804045) (lf 846758097833033748) (lf 14832804045) (lf 14832804045))) (node (node (lf 13758505101) (lf 3162411) (lf 13758505101) (lf 13758505101)) (node (lf 34637770743847) (lf 16107044892) (lf 34637770743847) (lf 34637770743847)) (node (lf 98531217785703672605851654) (lf 950367283447365652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642313) (lf 801731996895559718) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1204243) (lf 3359067) (lf 1204243) (lf 1204243)) (node (lf 64324987412501) (lf 113260972589096) (lf 64324987412501) (lf 64324987412501)) (node (lf 1695823) (lf 116011093688376) (lf 1695823) (lf 1695823)) (node (lf 132507192090799) (lf 855787287454646328) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 86871821664394) (lf 1080971125838446656) (lf 86871821664394) (lf 86871821664394)) (node (lf 35737953542185) (lf 105565330604086) (lf 35737953542185) (lf 35737953542185)) (node (lf 9003002017000365523092) (lf 7674701293364533772296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664461525))) (node (node (node (lf 92918464454791) (lf 3219847) (lf 92918464454791) (lf 92918464454791)) (node (lf 31339370061861) (lf 7822284261949826400280) (lf 31339370061861) (lf 31339370061861)) (node (lf 1144019871287591070) (lf 1004380791356112904) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 942183) (lf 8560172037099036901396) (lf 942183) (lf 942183))) (node (node (lf 87420906365063) (lf 3408183) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015105872015) (lf 7822230222052832739358) (lf 105015105872015) (lf 105015105872015)) (node (lf 99135754527523827993837576) (lf 1044957720103157796) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136904835899593) (lf 8560226090190170095654) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 83417800140907063963435012) (lf 3482023) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915996995749) (lf 864786790262194222) (lf 103915996995749) (lf 103915996995749)) (node (lf 8781650092566125297862) (lf 1004410481794383934) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372026984762365821102) (lf 8560172059089269456956) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 999903581552459918) (lf 83572547584016) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 67624059232299) (lf 1135012667535654970) (lf 67624059232299) (lf 67624059232299)) (node (lf 2023647) (lf 846753699786522636) (lf 2023647) (lf 2023647)) (lf 16712130743))))) (node (node (node (node (node (lf 90119) (lf 16577781943) (lf 90119) (lf 90119)) (node (lf 4362330141) (lf 86871082516496) (lf 4362330141) (lf 4362330141)) (node (lf 94905178124558541550665754) (lf 1144027563506122810) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798002143725928598) (lf 7231970430594467725324) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 110510650499205) (lf 3293443) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727112224777) (lf 112160387203096) (lf 57727112224777) (lf 57727112224777)) (node (lf 35738356260913) (lf 1004396184519131144) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925349) (lf 747687701318516772) (lf 1925349) (lf 1925349))) (node (node (lf 113811198713999) (lf 3211577) (lf 113811198713999) (lf 113811198713999)) (node (lf 1071961176664260774) (lf 100066161770526) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 128107132035271) (lf 91265035599910) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835670185) (lf 8781451913285289263146) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 117108257235077) (lf 3408249) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322573461) (lf 7527136368864564609070) (lf 134702322573461) (lf 134702322573461)) (node (lf 1712209) (lf 1071979320820219984) (lf 1712209) (lf 1712209)) (node (lf 62129856913457) (lf 9002947964452679057476) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 2483101701) (lf 8523849851) (lf 2483101701) (lf 2483101701)) (node (lf 88255274414891845003001860) (lf 9664151568) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11658900736126696718364) (lf 138551351017536) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 778315) (lf 6936777490517815869454) (lf 778315) (lf 778315))) (node (node (lf 2885804043) (lf 3375385) (lf 2885804043) (lf 2885804043)) (node (lf 1400875) (lf 95661404307484) (lf 1400875) (lf 1400875)) (node (lf 12953567420) (lf 76971384438796) (lf 12953567420) (lf 12953567420)) (node (lf 1908965) (lf 7010564478907416199204) (lf 1908965) (lf 1908965))) (node (node (lf 1140973581) (lf 3293511) (lf 1140973581) (lf 1140973581)) (node (lf 11216124826914795094032) (lf 9150512888952648220702) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1663051) (lf 1071979318270083114) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 104457765847088) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671562903) (lf 878285499884830736) (lf 10671562903) (lf 10671562903)) (node (lf 65424767508519) (lf 139649654702126) (lf 65424767508519) (lf 65424767508519)) (node (lf 132505178595473) (lf 7674584199774221926408) (lf 132505178595473) (lf 132505178595473)) (lf 16443662515))) (node (node (node (lf 13221798021) (lf 16980549853) (lf 13221798021) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 136349106503696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823350956063) (lf 8855365009061525962828) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056395) (lf 7010501419716539875348) (lf 2056395) (lf 2056395))) (node (node (lf 15944059559941) (lf 3260709) (lf 15944059559941) (lf 15944059559941)) (node (lf 1433647) (lf 1135007169977434140) (lf 1433647) (lf 1433647)) (node (lf 97926681115941660810297348) (lf 1004410478573158414) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 6936741474914936373286) (lf 16577798375) (lf 16577798375))) (node (node (lf 44533509398537) (lf 3375445) (lf 44533509398537) (lf 44533509398537)) (node (lf 133052988022930) (lf 95668786282536) (lf 133052988022930) (lf 133052988022930)) (node (lf 12249052440094493409292) (lf 122609505796144) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1876173) (lf 936846584397103154) (lf 1876173) (lf 1876173))) (node (node (lf 84122707067016) (lf 1080971124227833896) (lf 84122707067016) (lf 84122707067016)) (node (lf 9076653868811560468630) (lf 112162266251316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135043605) (lf 936823494652854280) (lf 64327135043605) (lf 64327135043605)) (lf 139104933028083))) (node (node (node (lf 7305658333200028598407) (lf 8523849841) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1384489) (lf 95667712540696) (lf 1384489) (lf 1384489)) (node (lf 140200686117047) (lf 139652204838996) (lf 140200686117047) (lf 140200686117047)) (node (lf 778319) (lf 7674647256766074994708) (lf 778319) (lf 778319))) (node (node (lf 43433863553039) (lf 3178801) (lf 43433863553039) (lf 43433863553039)) (node (lf 61027123585063) (lf 92369580261406) (lf 61027123585063) (lf 61027123585063)) (node (lf 13893165191) (lf 116009482977316) (lf 13893165191) (lf 13893165191)) (node (lf 108807456308923179341512744) (lf 846767993437749286) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12013707411) (lf 3514795) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 139649252048936) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644900102929465414) (lf 122608700391480) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735727) (lf 1098981670956531768) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 4093878293) (lf 13826023502) (lf 4093878293) (lf 4093878293)) (node (lf 66524279119897) (lf 112162400469046) (lf 66524279119897) (lf 66524279119897)) (node (lf 581655) (lf 9002947931467330224136) (lf 581655) (lf 581655)) (lf 9298276040563618382004)))) (node (node (node (node (lf 1138821) (lf 66528306077753) (lf 1138821) (lf 1138821)) (node (lf 1946361873) (lf 8855193839290336739344) (lf 1946361873) (lf 1946361873)) (node (lf 35738222026805) (lf 16912449594) (lf 35738222026805) (lf 35738222026805)) (node (lf 5973385241) (lf 9002857861673805905932) (lf 5973385241) (lf 5973385241))) (node (node (lf 110511187435657) (lf 3293449) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728185999369) (lf 131951596797976) (lf 57728185999369) (lf 57728185999369)) (node (lf 4362592305) (lf 1004406080123928584) (lf 4362592305) (lf 4362592305)) (node (lf 1990887) (lf 7010510435711887654948) (lf 1990887) (lf 1990887))) (node (node (lf 96217938911367) (lf 3440955) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416622121) (lf 954849988058759198) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912455598217) (lf 1004410480183771174) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150634525732254580904) (lf 7231970447087142141994) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 954846693886673028) (lf 3219847) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702322458773) (lf 9150449847353957941294) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843434569) (lf 5239505895649074839560) (lf 62127843434569) (lf 62127843434569)) (lf 7584161873))) (node (node (node (lf 4630618117) (lf 8255266875) (lf 4630618117) (lf 4630618117)) (node (lf 15369314469) (lf 9150449830861283524624) (lf 15369314469) (lf 15369314469)) (node (lf 16980091061) (lf 9298276011418640646208) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608356753915930) (lf 1071934784022183950) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 10403029131) (lf 3375389) (lf 10403029131) (lf 10403029131)) (node (lf 10994736881380318601250) (lf 1135002771930857500) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1581246) (lf 1004407179904008204) (lf 1581246) (lf 1581246)) (node (lf 2007269) (lf 936838887815708708) (lf 2007269) (lf 2007269))) (node (node (lf 26939175854089) (lf 3457353) (lf 26939175854089) (lf 26939175854089)) (node (lf 32439284441139) (lf 131951999451166) (lf 32439284441139) (lf 32439284441139)) (node (lf 13893214411) (lf 97862910623792) (lf 13893214411) (lf 13893214411)) (node (lf 16175161549) (lf 134148203675696) (lf 16175161549) (lf 16175161549))) (node (node (lf 12282159251) (lf 878300893584719896) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 9298276001523035996206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1080978823360118984) (lf 6936723444023752441864) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 2007157))) (node (node (node (lf 2617319431) (lf 2089087) (lf 2617319431) (lf 2617319431)) (node (lf 127005338443943) (lf 756688302966538264) (lf 127005338443943) (lf 127005338443943)) (node (lf 34638576082975) (lf 138552156323916) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810525) (lf 747678905762365460) (lf 1810525) (lf 1810525))) (node (node (lf 9887797105876965343236) (lf 3211559) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 61026184060971) (lf 138546787074076) (lf 61026184060971) (lf 61026184060971)) (node (lf 8412634141899923931268) (lf 738671708319547412) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 91263223595046) (lf 16040911047) (lf 16040911047))) (node (node (lf 114908697059465) (lf 3490133) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339638579237) (lf 100066832859176) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027432133) (lf 122607492333618) (lf 14027432133) (lf 14027432133)) (node (lf 69826572574799) (lf 7010609522600271380530) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 118757524684936) (lf 13087703092) (lf 118757524684936) (lf 118757524684936)) (node (lf 66524279136309) (lf 136351522422836) (lf 66524279136309) (lf 66524279136309)) (node (lf 134704738771093) (lf 846751500763332616) (lf 134704738771093) (lf 134704738771093)) (lf 139104664576181))) (node (node (node (lf 40134926016521) (lf 8523751489) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112241189) (lf 7822239225953552613400) (lf 57727112241189) (lf 57727112241189)) (node (lf 105015642808479) (lf 139654083887216) (lf 105015642808479) (lf 105015642808479)) (node (lf 2089183) (lf 936830091722686484) (lf 2089183) (lf 2089183))) (node (node (lf 43433863536647) (lf 3227955) (lf 43433863536647) (lf 43433863536647)) (node (lf 91277957943849737030778894) (lf 783713200473751582) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 57729796874309) (lf 122606552809508) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404873) (lf 1098969576328593446) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1220629) (lf 3228009) (lf 1220629) (lf 1220629)) (node (lf 64325524299797) (lf 810743594331045934) (lf 64325524299797) (lf 64325524299797)) (node (lf 100949364644899552838074382) (lf 1004407183125233724) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203773452495) (lf 1044949469739221048) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1302559) (lf 16643981347) (lf 1302559) (lf 1302559)) (node (lf 94298575369917379513745432) (lf 136351656640566) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1827033) (lf 6124985642184786214924) (lf 1827033) (lf 1827033)) (lf 8523817079)))) (node (node (node (node (lf 1204359) (lf 136905641238745) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 95667175669776) (lf 303139) (lf 303139)) (node (lf 68723570860085) (lf 112163071557696) (lf 68723570860085) (lf 68723570860085)) (node (lf 14564368585) (lf 747675607227482126) (lf 14564368585) (lf 14564368585))) (node (node (lf 7379382255801213173892) (lf 3260685) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402149) (lf 864777994168942620) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362575929) (lf 1071979315988381704) (lf 4362575929) (lf 4362575929)) (node (lf 1990851) (lf 801730896981262372) (lf 1990851) (lf 1990851))) (node (node (lf 6420178585566483398790) (lf 3244349) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 62126769446959) (lf 7600923336363444011038) (lf 62126769446959) (lf 62126769446959)) (node (lf 128107132035209) (lf 1099000915765919782) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960523) (lf 9002857878166480322602) (lf 7449960523) (lf 7449960523))) (node (node (lf 954862087250813060) (lf 3441021) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1098981675319459988) (lf 112161863598126) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 44535388905489) (lf 639585917098639368) (lf 44535388905489) (lf 44535388905489)) (lf 13577312605488242360368))) (node (node (node (lf 9463472261) (lf 17114816755) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 8855337954478412857360) (lf 1368103) (lf 1368103)) (node (lf 35738356244527) (lf 113263120072776) (lf 35738356244527) (lf 35738356244527)) (node (lf 2056413) (lf 7674692289463813898254) (lf 2056413) (lf 2056413))) (node (node (lf 11476787339) (lf 3359007) (lf 11476787339) (lf 11476787339)) (node (lf 1400997) (lf 1135006070465789980) (lf 1400997) (lf 1400997)) (node (lf 1614019) (lf 1071979316256817164) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 7231970443788607258660) (lf 16443547813) (lf 16443547813))) (node (node (lf 1140957193) (lf 3391821) (lf 1140957193) (lf 1140957193)) (node (lf 92487031301390908245950482) (lf 9150666011339979096094) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1679437) (lf 14965735472) (lf 1679437) (lf 1679437)) (node (lf 16980517093) (lf 1044938474622779440) (lf 16980517093) (lf 16980517093))) (node (node (lf 6715326495144419672198) (lf 286748) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642841239) (lf 12080070708) (lf 105015642841239) (lf 105015642841239)) (node (lf 1080978823225868432) (lf 6936741458422261956616) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 68727597867061))) (node (node (node (lf 10134560903) (lf 140204578824383) (lf 10134560903) (lf 10134560903)) (node (lf 127005875364007) (lf 1134990677302804504) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823216672815) (lf 131955220676686) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389369933) (lf 6936741465019331723284) (lf 8389369933) (lf 8389369933))) (node (node (lf 13758472331) (lf 3375401) (lf 13758472331) (lf 13758472331)) (node (lf 34637904994319) (lf 13690830876) (lf 34637904994319) (lf 34637904994319)) (node (lf 5302198343) (lf 122605479002132) (lf 5302198343) (lf 5302198343)) (node (lf 9076870068535266164902) (lf 936839987327270950) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114358941237388) (lf 3473751) (lf 114358941237388) (lf 114358941237388)) (node (lf 64325524299827) (lf 9298023796645367906344) (lf 64325524299827) (lf 64325524299827)) (node (lf 13758931085) (lf 950373882530496562) (lf 13758931085) (lf 13758931085)) (node (lf 110621361578709332567834670) (lf 9002866889763781591090) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 3959676955) (lf 12885426211) (lf 3959676955) (lf 3959676955)) (node (lf 31339772715033) (lf 12214288438) (lf 31339772715033) (lf 31339772715033)) (node (lf 8117540287063797563540) (lf 7674692286165279014920) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 136905641205973))) (node (node (node (lf 79791760605869320014209030) (lf 8121098305) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31338833174537) (lf 10201022488) (lf 31338833174537) (lf 31338833174537)) (node (lf 864796144030826654) (lf 9298276037806919712880) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 942181) (lf 7674701299961603538964) (lf 942181) (lf 942181))) (node (node (lf 87420906365067) (lf 3506485) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015105904783) (lf 9150368773764572102686) (lf 105015105904783) (lf 105015105904783)) (node (lf 57729796874249) (lf 1004410480049553444) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803301) (lf 8560136018197622521894) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 46730922074117) (lf 3285391) (lf 46730922074117) (lf 46730922074117)) (node (lf 93091568025198314593337364) (lf 100067235512366) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131405666967695) (lf 1044951124644003900) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372026984762366017742) (lf 7674701321951836094524) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 105014031999119) (lf 17047249022) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638710399019) (lf 12885426234) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023635) (lf 6936723446222775697420) (lf 2023635) (lf 2023635)) (lf 16712130803)))) (node (node (node (node (lf 1597587) (lf 1121531563521933528) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 7084360451406527102992) (lf 1351717) (lf 1351717)) (node (lf 68723839311901) (lf 9150539929242110165056) (lf 68723839311901) (lf 68723839311901)) (node (lf 14564270233) (lf 801718802353356814) (lf 14564270233) (lf 14564270233))) (node (node (lf 7379454317793767399556) (lf 3391763) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 127554691580068) (lf 11274616860) (lf 127554691580068) (lf 127554691580068)) (node (lf 4362543153) (lf 1004392886252634124) (lf 4362543153) (lf 4362543153)) (node (lf 7047258149) (lf 1044925280483147812) (lf 7047258149) (lf 7047258149))) (node (node (lf 7600842271574581174406) (lf 3350935) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 62125695639569) (lf 109961766567966) (lf 62125695639569) (lf 62125695639569)) (node (lf 8560226109437932765320) (lf 1004407181917274154) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925323) (lf 936846584397054000) (lf 1925323) (lf 1925323))) (node (node (lf 3691175955) (lf 3408255) (lf 3691175955) (lf 3691175955)) (node (lf 31339772796951) (lf 116559910174766) (lf 31339772796951) (lf 31339772796951)) (node (lf 132505178595533) (lf 6125057697579801018376) (lf 132505178595533) (lf 132505178595533)) (lf 16175145169))) (node (node (node (lf 10000375941) (lf 8389566525) (lf 10000375941) (lf 10000375941)) (node (lf 56628540203047) (lf 113259361976336) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738356211743) (lf 136352864600136) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826971) (lf 738671705970737172) (lf 1826971) (lf 1826971))) (node (node (lf 7453250302387237781643) (lf 3490079) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1548453) (lf 927841584031383580) (lf 1548453) (lf 1548453)) (node (lf 46734412161093) (lf 1004396184921784334) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 9002857874867945439268) (lf 7047274535) (lf 7047274535))) (node (node (lf 5435957261) (lf 3408207) (lf 5435957261) (lf 5435957261)) (node (lf 133602810945683) (lf 783718698031890472) (lf 133602810945683) (lf 133602810945683)) (node (lf 12249052440094493458500) (lf 122608163455024) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 2072817) (lf 1044949469739221040) (lf 2072817) (lf 2072817))) (node (node (lf 3825410057) (lf 13087522846) (lf 3825410057) (lf 3825410057)) (node (lf 1107989974220161190) (lf 8855301945472603127860) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728707) (lf 801715503818473480) (lf 1728707) (lf 1728707)) (lf 64328208916533))) (node (node (node (lf 11208351879) (lf 1148555359906676926) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981531660455) (lf 86871619387416) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 96114251527134608856891438) (lf 9298276019115222040654) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 16980353237) (lf 855765297221992468) (lf 16980353237) (lf 16980353237))) (node (node (lf 918813498284261508) (lf 3195179) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 25841409253391) (lf 16643981340) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893181639) (lf 1004410478975811604) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642281) (lf 6936777503711955402790) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3422724115) (lf 3391835) (lf 3422724115) (lf 3422724115)) (node (lf 33538930286629) (lf 116559507521576) (lf 33538930286629) (lf 33538930286629)) (node (lf 61028331806795) (lf 122608163455032) (lf 61028331806795) (lf 61028331806795)) (node (lf 140203907735783) (lf 882808885621522488) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1946378253) (lf 13423370312) (lf 1946378253) (lf 1946378253)) (node (lf 35737953542169) (lf 9150449851752004452406) (lf 35737953542169) (lf 35737953542169)) (node (lf 974937) (lf 8781505937789120135176) (lf 974937) (lf 974937)) (lf 139104664461493))) (node (node (node (lf 92919001325703) (lf 3227907) (lf 92919001325703) (lf 92919001325703)) (node (lf 26940786647049) (lf 105563317338136) (lf 26940786647049) (lf 26940786647049)) (node (lf 9371810785588483047582) (lf 1004384089891045384) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 843843) (lf 9002893894868871446548) (lf 843843) (lf 843843))) (node (node (lf 96216999387271) (lf 3424567) (lf 96216999387271) (lf 96216999387271)) (node (lf 131404458746023) (lf 98966650126366) (lf 131404458746023) (lf 131404458746023)) (node (lf 99135754527527676485877768) (lf 1071979317867429924) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835899561) (lf 93462246850602) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 83418980840614172431630340) (lf 3228021) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996995733) (lf 11677417518) (lf 103915996995733) (lf 103915996995733)) (node (lf 8191291231262545068174) (lf 1004417078864248894) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762097385646) (lf 8781532987974186729532) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 999903581552427150) (lf 864770297587531792) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 34638576115755) (lf 1144019866924613690) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826967) (lf 7674647252368028483596) (lf 1826967) (lf 1826967)) (lf 17114783987))))))
set_option maxRecDepth 524288 in
private def p31544 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19f41588dcd11ba237c43c887d11ce241449188cf0486000402580531b3625fc6ee848b123a0c941f883ef1b3a1e0c40481b902ce064c7d980210b8a13ac25b8fc292ff043415b87130846099c7db8dc706062db424f832316e2048c2328116923b05bc15b87131b76086c21182670cf60ac446e8879120a37447db8dc7091625fa48cc20907dd225e6f283031b3519f615b87131b6236ec10d842304ce3edc33d867d0562237c470887d1102374446788ef1231043615b87131b6236ec10d842304ce3edc0868dcd08be237c470887d1102233c47788970cfa374448cc39d147a090a44bc2b70e2604346e6845f11be21f44678db11b76086c21182671472091222fc2b71b76086c7e68dde821b043415f8dd7084608ac48c80a100360adc3898db11b76086c13382c11b2a290421182b71b76086c1338dc7119a233c43c887d11ce237c6ef82b107ee1c646ee8de5060637446cd8495112d043615f8dd71232028415b87131b6236ec10d842304ce371c33d86bb0d860ac46f288dd11be21e443e8dd111ce247424a832506461e0c160871b1b2a04a46cd810d06061ddc6ee884f07ee0e8c22f4a13884608ac1a149199ba2108c11582b70e2636ec7db89191b9a3ed41fc8b6e9233108c11580a100360adc3898db11b76086c1338a13057e375c1a1834707321a3c12288cd119e21e443e88e711be246415887191bc9290612283990685284e211822b0142006c15b87131b76086c33d82b111ba21e44828dc7068629041cc849f0846099c7db897f81660fba48cc01b056e36ec21182671f6e371c24a8b71064a1e0c5b78343068e0fdc3498ddd122f119c3bc49158d261de2476c2f91fa9225e094832291230b6419247c3858e1a840298ddd0f86091a43dc87b001522166ca8fb71b8e366c0aa812905a6284a3e2c1f7022d0ea610c82c7048a091c1d480531bba0bdc6cd47c38d860be46f246a1858e08641d1824504861b0c0298de505f6366a33cc1331b35152e25b84d38aae134a213c5550a961932212c98d11d9108e6e882bf1bae108c6f382c11b2a109c33a86790d4237847e482b71b763f3c05282b111ba21e444887c31b3a0e0c41f84248f8736540528dd71b8e07ac01587c2884f0afc6eb84231bce20fc21347c3827a0332213c6b3058236546e382bf1bae12542118de71f6e10943e28235056e0e0c6dd8fcf1b3a086c05281eb0056109c48a8917123221e4440888511ba25fc44b82b101a21a0429b87c30b8a171c6f08fe1896e134a3e2c2c11b2a371c15f8dd7092a108c6f38fb7008e010c6f08d9d03d6171c2138917110225fc40687c4884b373410e8dc7057e375c24a8fb7056e36ec7e784249fbf01943034dc58d8a1c32212c3f91bbe37142124423856e108a7eec05f04c13f6e4498fd9931e23a27ebcde51b363f5605b877e9fa7097412f80150d1a0ad27e8c6cb1bc5108e6dd86b7057e375c21183f91b9a0e1451980110469108e1608d95057e375c7e78dbb04363edc6e38fd1071e108c6ce4fcf9b76371c38982cd1f9e017c6cd4fd18582365415f8dd71b76086c35b8fb71b8e08d400680431b3a3f3c211c423092a37427e7cdbb1b8e0b1c38982cf04c21b446f24fcd87f23ed27e5c98d11993f2602386b90469234644088d09f6f3edc6e68dd1069a3ed2030c4b900c215ec36784e89f8f12641924fc58e3a1c7c3264fc3898e37827e0c8e9123a0c9422f87830f0e213c6f2871b0ef13efe6dd8fbf1b8d3ede7db8d9d069629027dfc71305960ed46ee4a4182ce0d0c0218a409f7b23344c688e69f7706d41e24fb79f6e37426efcddf1f730b046ca4fb786c23ed615f8dd69bbf02941564dcb931e237a211c1eb014a108c1568dc5987224526dec4b7008e1ae42674c47896e011c35c84d09873263446e4c31843a002402583370732098a520c195031a06ac30d81ce947b002419b489992ca226251cc39d1ba128de4c188c494671e9c1a348b78436014c16f8246823f267445b411d823a005408f4a31946628e451885950b122902519ca3d146228dc2c58a32947b28f461a858d187128f62cc8593186128e62cd85970b22311a518ca39147a163c5184db9809e1afc1234db59b6a36e46e282e31b9536e616782cb1bbd36d66da8dbd05b236e27d9c2a3053a1ab43844fb18bde17b405a80b90c993ebe05b8f038e420ad2742c6d10e361e024c5c98b125f25f449747139b62371c1648dba8e231c4c34287109a8b19b47d045118432085c10d8e848a07144428186069a871c9c3bd4caf9a8a350c3034cad995a32bc3034ed58cde11fc67a4ec99d920b7c1698f029d933b541668ec89f5b3e641008fab83b60082292c4e109c6099228fc5250be2147a7d4c4b70ba61ad426947258e4a1c8c3264fa78c3e073a375c99512911ba637586730dd13e964a589891161150629485409f4719b426f852f0b3a15fa7d0c4df0b053e7e3d583469f3b36ac6e082791b911dfe39382b48efb1dfc346877c9f3718840e741d183aa105420341c783a217d40e34f99835a07641004f97860209927cac6a90e113e4e39a87450d313e461e4843517bf0cbc1d74bb3865e103c1bb4a6b94d62ecc5ef83cd178129ae5418a73079229aa5d9c3df07a62eca7c7c66718b102ce6ce81bd1ba102be05780b30c993e3610d82e307ee0aba7c5c2170449) (ReplayFast.packedGroup 6 0x14c6dd82470d8637943bf80b11b2a12847eb43ef9fa2134c46389771302230c4c7896d1182263446e8dc71ba204346d3821719260fbc6ee83b5124619e47cb8b6d08c20ad46cd8dbb014e3e341588de50cea19ec34086d104ca097c7f6801700ca0a943bd83490d4e15fc3d3852f1bce1d2c41d87c08cf30fbc6ee8fd109a623044c688dd021a369c10b82f105fe0bf47e78dba88c3017c51e82a504b90fbe6e8810d1b4e371c13e83ef0732248c2458fd109a6230c4c788e90646118446f8dd716820a9451e867891bf3c0c6dd8dc707de0e644918fd109a623044c688dd021a369c10b83f711be0ab415280a7147a366a7ebcfd11ba204346d38dc704fa3f6a1f7c3ef08c30b1c6e88dc709163f440868da704fa134c461898f11d20c941918461060219e2230c4611b8d0fbe6e88dc709163f440868da704fa3c0c6dd82cb09a6230c4c788e9064a0fbc230c78b1bc90fbe3688dc71e0636ec1658dd1091604346d3827d1fa2134c461898f11d20c943c1890706460fbc460898d12361c6c2304b41967610a45a044618ef2213c10484609e0737446e3848b1fa204346d3827d1fae3ebc6cd8f03016236547edc12909a60c8c7eccfd911853f5e6e382d905ae3f5a51ec6cb1fb5134e2698dd71ba204346d38dc704fa3f8c51e44d39ba204346d38dc704fa0d7c2694fed9ba204346d38dc704fa1e0c3cc8de310221b927f5c6d10ef13fa605d864c9fcf18743034fe58c42073251ec10d1b4e085c11182210d4628f46f34fe3821a369c10b838106fe379c6ce86a30062089a7edc05f04c93f466e8810d1b4e0d941b38d9d1f86379a520c6b50fc91f0640687c082fb1c640be48df91be097c00b8a409f9f37946cd8f8d8e320b9405382b091bf237c6e8810d1b4e0d7c26988c1131a2374130825d0da20ed47c648df9ba204346d38267050a3f4413044d3821a369c10b84d28ce7014c16f821711be091c339867b04463f0415548df842e2334467898d131e230446f82230cea0aaa269ca1f0442134c6f34fcd8d8a1de27e1c167070e28ca1f8c2170d3e204411183f11186263c48342ab814e0b7c158417d85c21b0c15540b3821a369c6ce80311ba20d7c059817c84930e8c1244fc1987223027dfc00d022d24964b289249f733f2c4604fb78a9a1564326417d83ce05f2124c2dd07ee0abc156867b000e0922271c4e300413ed610b80a7055a23844c188c5045125be16680a712dd3e5e346869304ca005c1a44f8d9bca37746efc7191f19248e163892316db005400d826514831a3c1a44923858e2904132801700be0d246cd8693059a248a520c2c70d1a1b4415a8de5059e36ea51ec10d1b4e008c01a80311bc236742e98a3982ce0652269c6af021a369c0118035006200b46f08d9d1b2a12dc2e984d2943f085c351836d0445284e31788fd132a257a4bfc0a3025203324b7c2170559248e15a8dba923b185c30349059b8e09f46e848938d521c3243ec7990e1921e60868da70cfb0d3c6e8445f80ca098a211c0451f5104366e3842304ce0adc6dd821b021a0a5c6e88de30cfa0afc6eb849508be37741fb8ddf11ba237c43c887d11ce0c9419187871bca1b441608d950252366c02f83011f2e0e647e0445f88be3ee2411c7a70689117e6e38423021a374415f8dd7092a19f414b8de3056e36ec13380a508be237443c88e71045117e33e84230456043415b8dbb0436117c1588dcd0e320ed41a183451bca005c347888585fe099233ec2b71b7619f47df8dcd1f9a108c1158fb7176d208e3c883249037206c2f988229103260c4b7467d821a0adc6dd8dc7059e0b346f28d9b03271b4402f8f96821b0adc3898db11b76086c21182671ba2064c0868dcd073a0914467887d11be117a086c1931ba20adc3898db11b76086c2118267021a37741d18245119e21f446f8ddf07ee3ed2155c21b119a23741238241800e0ac2086c1931ba20adc3898db11b76086c21182671b8e04346f287190482091c00382b111ba21e4473849f056e108c38982671b8e0c8c160813d1b29090615b8dbb1bca1c6410d88cf10fa237c33e410d884608ac0c982a31ba20adc3898db11b76086c1338fb71b8e1b140868399048a233443c88e70482366c15f82c11bae36544428155092a04a42318a1e84830e64211822b056e1c4c1338fb71b8e0c0c4bf849f16e2005c1928467068e1e0c48a410d856e1c4c6dd821b0482377c08682ab12450436211822b056e1c4c1a181671b3a0a8c3628dd104ce371c15f82c10f32375c6ca802b092a07ac08683231fb6033233fc98f1125043608682b70e263edc6e38123025224146cd424188460a8c362822b0326374408682b70e2636c46dd82671f6e371c46e88df10f221f447388cf116e366c15f8dd7092a0c9419181230f0624120c9cdd1056e1c4c6d88dbb0436371c33d867f03260e641ce82411b9a248c46e88e110f22204473887f123a12546eb82bd142636540ae8167014a002c0158d9c92470adc6dd821b0cfb19f4158491d9ba236c40c983a31bba0e746e68399084608ac3618de50d76043415b871304ce3edc6e3832506461e0c0918679120b0c0c5b88343002e045c23687790d260d120c9c2b71b76064c33ec0a51f71064e211822b045a36c43618de50d7619fc33d86731ba2043415b87131b76086c1338fb71b8e)) (q (ReplayFast.packedGroup 6 0x7ee33881fa90bb19bc42e48618cde218280bc831202d4036233900c9b771ffc6dd4f998ce23e6283fc1a5039141f61899040a0f720e441b875f0f82270440d42018ce2080283cc4e10c0d41de26f85a50a4541d630e90738e0220620fec67103f941c601b8094a0df06741d847c390061f0a3eec7dd0f9a2602836c72d1fd941ae30281caa0d319b426f8606a0cf0da41b88eaca0cb3fcc45c50638396073c0c18ffe923719c448d450b8a16181a830c08f20bf069c7d3493b9332259c49d505d929e266282dc4d70a8213ec462c8c5126d4166356870ca0af1fe440e88210f961f0282ac8c709f14006800881281ef03dc07e8020a00b185432d9004a0a7062480550518db21e5a827c4a31e49413611c8ed0a09705bc0e54835906a20cc34c492d931224b2824c7991035411e34c86810fee20626f3c7371bcd41163ea9014916b248445a5043834e023c0e44fa18ed23e82820c2391d9d23be4c188eea07f1ff4486c7d5103922a6454890ca07b1ff4410503b905611347e750398faa206a81bc1a70ce2040c0ac81f900f6020c0ec8faaa06b19bc3b2885b10be18044028477020e3ea26d3c67109be16946d345d98c3617621d4c67108e60ea2819c6710eca041442d86011f5140c649e89289f4319c47d040db81b600827d0c1151f41172e2dc85caa05f135c27f4de58c323792816c8210d92181a815c7f9103940a625f84f8910f002c4b288868bb31f842ec50278d4e1a62812c08f0b5a05626e8c4df1ba122ae49788aa929f259c4a7493d933a24f2811c4572021408640c8dbb0f81406e337901a9bcb16f46f2501f8b7218340bd87bb0caa1732264c5bd09910fd62de83f4a03b1b8c308806f09ae164427f501b8ece217a4bdc97d12f540662fa86051039405e33787f910b9405680a881c9bcb1f4c6f245d98b7a197c2ec5013834e19c40fc81cf039603dc8094f9d9db20a3c7ce50158e6e1cb46f0501383023ffa808c239076123964be88e4a01f16f42ec50058b7205d48024509830600821dfc5090c0d0ef61de8605077d40364028fdaa01706ac804c61b03953f6e3378fdaa00f16e4802c7b50b99400e0478fa6a0031bac4c34fff810601ec0104ffd83ae3fe27fdc8291ff30ebc7fbc4071feb23f47f9c99512193fc62dc84bf0b9123ee4ce88fa9fdf1db47f64953933a254c2f54fed8ffe200c34c4fe39346250e4be89429fb720c442e4fd78fc2197c4264bdf8fe20f3c5ef4fd1885612c27e7c32f03a117660c485d89f53169c2c14f038ffa20726f3c72d0d31379632f85d89bc7041c7d148ff931223fa6f0c7fb0fee1a626eec99d11f60eba6e8c7650af93736337846d10ba192c0fd4dc7907220dc34c4dbb8b8220dc3d64db185ca3ce26d3c1050afd36762de865d0bb117562de85d8899313242ea4d9b8b7a17526cac1670685027e33784750ece218204ec09d001a027a3e0c6f70f8121f636286a710f92d063b687710d3127063e587d90d31264e3fc866f0f8e1f44418899293370cbc7a7499390b626063ad875f0d31252e31081ca92930f341d749238c421c4a48dc1db01ee07e248cc61d0e022082483c99d13350f1e12b83c6920b137c29148df932a264a46ec32f06ed233628088c7929223164ca892a917f188443c48ad9312252a454c995133d225e4a48995115121e60d381ca8f871b1442d47c18ff219bc376869910721d6c42d47138356072a350c5bd0fae1c9434c46818f8e1f4434c467d92ce22fa33cc1ab100a0f02269c7f908c31f6c22fc619103911760ed81fa844b00d411243f58cba13242eb43ef8daa1b4c30343a9900a2172120c6d508bd05f634680b380b20982058c967115900261d4824102fa371c0598ddd058e00246e6810d1b4e37441cd827d091602c446088c3131a263c48d8907123211721d4c00910f23732120cdc70166377424782411ba10926353870a8483371c16380091b9a04346d3834f04fa0c8c7ec80b082fb02cc6ee80091b9a0ffc6dd83f50572375a059c0b3021a24146d340b3801237340868da7042e05f46d882f105fe0bf46dd8de51b363e344708983118a02ca0bec0091b9a04346d3867d048236ec0868da7016219cc4608d9b131a0c0c0be8de4848300246e682f91bca1b0c1d488cd131a23040048dcd021a369c059c67d016304346d382170442088c0118035006200b43518de11b3a36546f385571f5100260868da7042e37446e3827d1fa2134c460898d119a0fbc6d88009016237740598dbb05ee1f0c6cd40b38162377400483ef1b623f4426988c1131a37440868da71b8e09f40be8673112d02c600482c707de36c47e884d31182263446e88cd1ba204346d38dc704fa085c1d186a1048a090c6dd867b0481002608683ef053a36c47e884d31182263446e88cd1ba2369c6e3827d042e11846dd87130012377424582491682375a004c3ef1b623f4426988c1131a37440868da71b8e09f42308dbb02fa379414e87131382230c4c788e9119a085c24f83250f061c6c00482470d761afc3bc8de310b21a9c34c870b0e1a1e9c30e881c801302c46cd8dd1021a369c6e3827d07de0a7423087131fa2134c24f8b41058a02b46eb89c1118e25dc452804b001202cc0b3803f004111860588faf1b3502c61f78db11fa2134c460898d119a37440868da71b8e09f410b82d30ce6) (ReplayFast.packedGroup 6 0x13728acc6e71267256c465492b89ae415427c892b126607942a051578bea180c290515589ce04042bf515383b206b40fd5151865e2c4a8a7c5ad02b54536570914b90ca2b8a7d6c1d91f5945260eb8417105244d28a3c44b03422f7c0eb89030cfa07c28a2c2031521450e34f8fba91ef407c0bd8415065e23da4b8c88f12e145062bb85b2a27f00dc06f456b8a5215aa89ec20f144944ee7f6885ca273191c42f50638362418a89bc10303f944d6197844b1fee2f7a899c469020607fa898c5f30bea3732897c46d10b944b601b90988bd7199c26b85eaa003183480085cc97bf06845ef48a39226228a895c4d7113d44a6197844b082e3d3a893c0f10adb15b40f851258f7a39ea86fc651097e437a5efc44b17bd448e2e688f791ee0dda44aca371129448647b88dca23f1edc3da8bcaa23b303c4328c10836f058c0db4aeda23a2bb422d845116052bb6576845316e9447688e844d08b22bba88ec4550892115c58a5033808a3f824a6c6510a52253228ac4d72065141e28a85070c0d446e36486c70c0d44662bf83030af9445e3288545126e173288ac32f1449444e08281f8a22319c43378480a21f12fc2e5510d8fde1fc45f9510b98c6219463348f7929e23da46ec41711b944260ce8ff5865e11343f9903b1fea0eba6e5cdcb11d1441e04981ab1f4d44163b38860832f1ff448c4191832e00440c8507b8ff2217483d8860a2071b2c1325101801e025a87fc463095143f6305894c9a8715fc6a1456da12a15b287dc4bb0c9943e63b2857ca1ef12fc7bd50f58d8a371a879c85d10c240ac4108839106e1b143548698a1e3371c42d50ef849a0a72876c6af21d71c6c34c50e986021dea873c707104143963b7876b0d31438e35884ce9317262c40941db82f64152085c1db021607e2870c4e90c0d437e2e489370a8d4376414891ea1b71a3c3f250d98d6a132a3eec8310cbe186c2ea87dd20d6216a86bc4df0af943560d581cea1a7246c4b550d1811e071a836c73720d9433e294891ea19b010426650cb89ae2652864c621218f1c0c41050c5811a0a92861c10100414306381881a821f04240878020a17f1fe441050bd8f861c3285dc08d038d42e641890b78ff2216a296c08d039d002e296800aa16b1bfc34c451f8e0a16b428f82a5008a1ae635c8fe0a0830c4482050b38c0a073a858c1a7039d42be3b8876d0d0142b602c829ea15718042c250a988e607ea853c98b09fd233625f8651119a172a852c041099d428e30281faa143194c0bc87bd0b99427e0d9880508e60f0284ec03d012d426e402847310c5426602a8096a12f005c0c65095928622f2849c601104124be400833d0f5917ae2f5892f09fd424634787e28a031404463c8c70b91408e0d79022a11f3fb442d508d8e4a15e429a508b89be15fa844c8351099421e01e84cca0ef21143264fe38122187438390768acf3f8c2b3494d897e172c29f8937926e2532842c475202d415632884bf20aa172a833c4f9118a14fa831c1ad004140d63248584a06722844d08852a0470cec0b647eb8f5e21023f3c7eb0d121f9a7ddcf8b1fb20caa7dac5290ad13eb60d6816c9f5320c442f4887910e1a0a76ac80510b9374612583c49b7309447dd4bb39062216a4cec7dd10b526562948566931f14bc2bf498d8ffa09924c4c65d1129260e3fe881e92fb137c28d4979807200f42eb4977836a25d602d860692e714fc2b3893d12691a863e486a092d7186c83149698c42415a4b3d033206925961668fb487e30a141f849638ce23eb24b0c7f32045257e3388ed492af0f245d9436f86de419a490c5a31ba10ce63368fa8844b1a9411242ab84320aaa19bc27b1b71090e10c8242843b087419b4335843a0cd2158c21d0671091e10c8246848b0864122421b84360ac2156c21b05590abe10d82ae898b12cc26244c78966131a111c217044508a610b82288ad3199c2b445cd8b7217322e4c5b90b9107c633581f090a719a4429456f8cce15ba2b6c6670ad9159e33385668ad7199c2b54227842e089a110c2170441058649081609227248448948f9924223e24aac96712a9227e4b3889e9167259c459493192ce24c232ec9830cb922364c1888c9213260c4844939931e255a43dc98f10f5230e4c788c2926f25f449c48d992fa2362450c989114122264c4888891eb262447a4927932a249a441c995110524ce4ca893691e72654479491f933a24ca485c99d121514b648f852c92bb247c4bc495b923e25ca26ec96509b922764b2889c911f259444748a592ee22924acc98d12e9226e4c6889a8d0725ac341495792d21a0a317c9610c5d25564b1862e92672574317492792be18ba2f5c9570bd5228e4ad85ea914325542f5489f92b217aa296c9330a59137649384dc82c3228c0b0488991420582441c89f02c1002e444800a90ff220c005465d90fe002a264c6170cba1322841c1a703f51f0e33787c2a07b188481e50438c3e410a7d0c5a31f411176338845c9f1b086c7c644cb896e132a268c4b709a11eb62e087ac82db170c0b645dd8b7a17722ebc5bd0bad176e2de85da8a6b12ec29a44cd896e1332267c4b7099d15fe336857e89d312e427445818cda16022bec66d0af9160e33685828b0b19b42c248638cde218a42dc66f10b5217e337885ea10306ac7cd41ff8ce207fa0fcc67103f1))) (q (q (ReplayFast.packedGroup 6 0xfcc674874d058e19b4337867119c60c2436180ad08f61e2c1cc82451f96239c19388d18246046402a814319050fce67483f319ca19bc338847d19ea0b2c2488b8a87e7120c672866d0ce233a41f98cff0e320b3c468811d1976029c6e5895f826a33ec2a9879f0b65234616787190cda19c409180d31b960c8c00380a711d632ec468812100be338c277c6c3048d0fce336866f0f321df206bca4f23ce327c06b83f309de478c67e8ce50cda19bc0918ce9053e0a94742814b19fe32ec3c380a72385203e23e8cf489df33943368671023a32ec27782cd19d113be336866f0ce22be45ce80e51439035e5278cfd23ce339464f83f3101e035c2778ce50ce219b408e8cbb014e120c337895f053e33a47428133059a33fc38c8dca92bf19c4336811d197633a409982cd141113be2ff85ef01ba400c0e781cb19d202340a58151031232ec67d90cd059a33dc2778b4281af203c67e895f0bfa19bc2ff86710bde072c06b837f08fa0f0206bc5ff0bde073c67785fd0cde19c4679849708fa2d4c1e2825101ad257e4af89098cde19c4576480f901e3394337867119de11f46748cf5093e0b2c5be845315e1203e67e8ce50cda19bc338848323b20a7c1528ce91d0a016467f8719059e1e1c19288e718723e3410d8cbb014204821f9ca4f23ce339464f89fb058633f41f9829f19d2129c17e82ff197633fc05381330f0e470a1f9cce919e60b1c67e91d907e633bc6798cfd0bfa17fc33885ef16a2072c1fc8ceb070e340440f880f15d228441028aa287e706e46778483069617fc2f781230646072c4758b5112120fe41f98ceb101e0e1c68049fb949e327c8f389fb19c9281623d8cf493f733a41618cf319de12541638cfd16a60a7c152824d01ae27ec091814b02a20c8c65d8cfb11ce029c3c98c3923860ab467f83f705fe33d24fdc6710cda27ec0998cbb015a04624fdc9fb13bb281410189fe81af00dc67482c319e633bc24a85ff0bde023404981cb03020624514855301ae1d0467d80210f262772514c0370cda45ec2d884cd197633ec67b813309de28a28f5c49f19dd47a62458ceea3cf293c15d8c9e8e4f19b433787270da21e028f2c66d0cde1c9c3628780a3c719bc5b351e18cda2d742c68b5aa3bf17f42f791d79042207437689c0a3ab015408c4a4f8456476452785ff0bde072c8ea82b71945293e11585ff0bde293c8eb91dd839647668ec91db153d475e1c48cab23ab475c11591d523b2476e1018a64a3b319c457351d5845617fc33885ef039e06045738205138a475450651d784562a7a8eac0d31ffd293e11585ff0bde47548eb83f91a620e0c0e58cd71a6e079c0de8a4ea3af08ac5a84dcb9b960c8a8eac49904562d4c20684b0a3a71b447ee51d18f1604f48e351cf805a0882892c66d0ce244928e6c2c70cda19c416582d71a4e3334892c0b700be04826b4d1251ad234dc1408cee8dbf1b7c18983d91e55472e310882086c30d841b28ebea24b44946a4828519d1449613e828b19f90eb60bd912487570eb42f483aaa3931874310809a836f070c0db51c7814a470a874c71b0da21e6c2bb90e89f1700b47c551c59b7a133c01e82a4a3871c6416783271b97372c10d51c180a61afc8dfc2d3064e3ef67de8246a2130f34884513788d244da8dec60510b6217436882ff07720992733ce671cde3abc1ac8f46a2f700dc0a5917a9d530d941a88e969ccf46f473383651d5146f61a783511c9130ce2c5858f186546ee38d874aa37315f42c2814f0b6d46de02b81c3235146d630c865f0fa6366a8d9c76109ca15f28d8c5130d5600f426850df8c16437a8d7c6a70d5e20620b2c165016a00828d6c1b308ca07fa8d5c7f10dc6204a8c7c61b0106061c0e45145807a1aac28984ce9dd308e422b8ee894c70f941e783e714c536ae598914515bd36a66d58eb11d2609dc6d44dab9b5609ac1418db29b57374c1368eec9b43197c3308fe0986b13bc61a4d9f9b420a0413a828d1b3d36866d0828704de36aa6d0d18f1b413efe7df80dea35300e404d51a7872e46960b38348a3471b7c76c51a184de09d474d519f8f3209228cec5530b65466e0ee864ca33300647f6519793da277c2c789e6a32b283454f820f14c923e63dd901f02f6254447c837aa3272b0489e8a70a323289c1028b10a31f09ec743515196024544584518d979e30341978beea303075c5ef844b2301462e00d81949eb7285c555820f14cd39067ad918b1d560da4720518b86ce0d947344f5b9e9a398c1b88ea29e93462c7ad880d1e91462e408880b1e994626082877aa30f1eec8005185807e06528c1c0131fd9460647e8ff30805383e707880b1c1545fe42f88611006371a8bec04122f702b406f5179808617728adc6910d2a1dea2cfc59f22b526764ce884ca2ef1abc3f251739b3645cc2ea5175868a1eac3d4885ca2e701140c651718b5a1c14291516f87de09928b6c603036215fc299802087eb185c1fa516b8e3e14d28b4c8e70655459e01f80410bad159e3aa84d70a52159c42940f7a2a603da4cec83120da26728b2c6a7054103de07b8faba2a607fc0fe81b11f55458e7f68860a2c303e407f8020a2bf021403e8020a2bb02b408d515b8eca14bc3d0857d0de21bec30090f09fdf371c314c85d1fde217a26ec5a30eca1e82028c6290a5214ac4a9868300a2) (ReplayFast.packedGroup 6 0x372c475867507e502ae0188ccd0ce6345401b866d0cde19c40558d8b0d3e088c46088c3187223a44b783f907ee356c6c183b508f6120c19287830f2613168ce8d868157016414c80990a2e361c09a8a0c806319b433880aa801319b433888d10012349464a80310156332a018c8d11af219b433786731a263a1417f84c51b02239c1fb8c3912dd0026336866f0d3e088c46088c3187223a40188c87191e002463e867312de32141fb8e8505fe3242004c66d0cde131c3c187930efa00242a9814d2281131e3368671064a0c9c243812319220c0c08e40318d3e088c46188e90cda19c4262850d006202ae05680aa80631a7c11188c311d200c426383248a1b19b42a9879b09df05442d940318d3e088c46188e900620c9c263c7931a4633243398d10898b1c6c336866f1d0a0c0436887770f061e6c1928031064d100600182ad01ae0d2c15d8cb718f6234465a869f044623047e584010917122c65082f50e4d122e33686710d7e091c0258053193602dc17d8120880319b43378671058e3a1465082d3193602dc1c343fd892a35aa1c3c055024102a6689895f1995000e57682bb0005028668582f11add00c624c8cc5026a35d2011c4870916357a003c4991a15000e1a580d7055a2bb464e8b9d000623044648fcb18722564492888f00460e1c352803501520ff426284f1000e154c20040078cda19c46918d750e323e346ef821b199235fc050800709de00c468844c5973a19b433884c50a6e10042638123025e051c66480ad0232012c02f84ef1a21131e19380750f1a001c69184238e32086a200c66d0b5e131c3c18123064d0ff6034866d0bf617bc275851d0a42154c3cf85b3024605341918075009a126466240a9870e00d43528c9d07fa13ac35e80a887fb2e7420084c50a1a1e341fe855301ba108a286c401173a19b41938123098e108c2c88c570e823112263c66d0aa616c2211c66d0ce2108a200cb9d0cda19c429b83fd064e048c2d884010847348c64987191f1a086c66480a123a91006336858d0b2e30da1fecb9d0cda19c43c1878d0b5e348c64987191f1a086c66480a10157052c8ea40a9870e13ac26384c50b72194429b8b9d0cda199421187191f1a0abc10d80a1000e02ac05484ef0a1a1e342a28935123e10041fe8d6f198a342c64782fd0296015408d450d8cca17ec2f783270aae161c286851a8aaf151449a893d123e20ac3ac87570d8215a2286c66d0b1a47843828c56884734746438d250a2e348c3c68325092a346a1c3c3870e323482011c003069601042ab86b1099e13ac21186bd0045000e1a582210006088a011cb9d0d6201042ab84cf00461c644608c390436028406f812306460c9c3c6850d093235e2286d1450a1a324a211cb9d069613ac35e80230e32009c2118fc10441008e692869b00451af634f87870d7a4564111442389d62e741a5802704422324465888f12b6108c34f8c7f8f0e1af43734b9d8cda19c416382cf05aa0b6c6818cbf00be02b409044238846349434dc50d1a461e340a38326884713ac020821b0142001c03a812301bd0e1e33686711a4235c41678f8d0436377c66380a1000e35f42778d0f0063017c17e81208047321c2898d2480071a8c34f86a50cee19d434d834b0046000c002802700622e74167821b11c223bc2118d7119be36141c38d5507f20ac2211c557099e31fc2118d8d228a326263fcc7f0a26338264ec21711d6239c51b8c39044a0884111800300621a6c33a86a305762e74167821a973b34846698d290aae174c8194aed855a035c527834b19560b1464e8aed0f063f1c4758a3713f708844fd822295db3274655834b173a088c46488c3124a23a4576849519512bb63368aed06461e340918cb30b6a16cc2a784eb0a6e32c401a84c4993b0b1c16a82db1942449464d4b9d93f6088446188e90f16126c576c325058e2bb24fdc6a319721a7c65a86a51962009c0188c7b13f63272576c66d0ce20c9419582db0246047464d4a1f80a60ba42774a118cde19c423e42ad855a035c1a5866d0ce2329469f8d41143e346450888c111963f2c61c895b15d22bb46a58f8d198202b4090805f0096341417084ee95db19b4337867111a21c6c3be8e850f0235243c1879b1a0a1aec34f86e71a8e19cc27b8cc11916052c08e4ae995d2352c17f83031a0a19cc6604ae9858e1c647c6821b1982001c17e84ef1a092a8e24b8d369453112c5c142ad855a287e15d8ca4943b0b1c12282430d86014c6a582fb19810ab606b834b0cda19bc6528d3f1a320fdc50888c11f9630e46ef8d4b055a3a1468282dd16fd0ab616382af055a19ec00380a7048e33041808d049423085c2fd85fd0bfe17bc1128221143e32bc0188d4d0aae108c66b49fb8ba646c24afc053048d0fce51b822281af293c64f91e701ae0fcc67f88d18d8a19b4337871b0f321dda1f9c3f3058e3394336871913f6120c2148cf319d2284467a88d11976029c6e5812312bd23462418719058e19b433880ad05fa338c36188d11b960c8c0038fbc94231d34163866d0ce210cc6ef830b060e30e4056805f11ce0464091832293f70fcc4fd8ce90e9a0b1c672866d0ce20c2c18380ad00be0464091814d029633ec641878d23860c9c001800711d6223467781bf00e527ee1f98ce519d227ec17e8cbb014e1e2c09991c293f7)) (q (ReplayFast.packedGroup 6 0x1ce1198073048a000c133833d07460b6416882cb090a342468a8d0305164794689448585b213dc8e6433d80e64442119c0732222000c0398485074501ce258850d090e08cc12280030cde19c423e82670bfa17fc1e08073067a358414582891b0232440be83f68a1b17f42ff8a11078909162588a110489121e13f8002848b12c40398d408487309c1218c7080e719bc3388009090e01cc12244f78da2097a263c51702a5131602f825c893735b41388d16890f126c004c009090d126e3378671048a2c3422d8bfe892b122c5d640e58cda19c450c8af501ca2e6a245c8671741121e3378671090e2e0c2238aee890f19bc338843908762be2242c66f0ce2242457c8a2916f50e8e1338d411ac209c4144828b07463432221c869174d10964328ba2880333cc69f82691a150ffe01c809887ef1b2c191427f9ad20ffc13f83f71a6d0ffe6b4826719d233bc138828919c603cc641427f84ce09a413e827f1a1203cc64643f784d60a0c1338d691a0a03cc64543a384be0974365805919290ab602c825c8443357c69f822104e2342a110c2671a7e357c144828b191e35e4079c05901531b2c13040079a7e20fc6a640038006001c25840a196ca21945b14003800e0e8c01183f7074603cc003800301820d2c16280a905e20be417b82ad0802088424a8cf3198a0ffc050422199d208847dc91ce880333bc6618d0907ff473c1fecfb9143d02a605483a287ef001c50883a30152008e0118d3f090a34da1f9c24b049a469434b802087472d4c1cd8ad30bfe17bc1028203145614b453f439b8ce22c6219bc213140d0cd6106820714010c96223844108762c0a054c00701523502191c26100321a62156cd7b07fa352a079c22b16a619c41158ae70456081c54f4007857e03cc0038429000619bc3388ce9055a33d423e830305ee33fc8e88ce4855b001c674848f0852001c0798ce9055a000c5a982b919ca474467f88d106020a7a158c459089a2c32156d1e9048a0b2c16c82d119ca33fc3938ce2848b19bc3388b7d15e2114c5c940f38006001c1928cbb014610a41a5866f0ce233a4156813d048a0004002802b19a247ac1c6837f0646340467588eb11ce1e94477889b043a0ac4079839908962812192c5ff0bde08ac1c491dc855b001c2148003197633a4051813d048a47ac19188e90cfe03342fe85ef03ca33441c68cef1a0220744068c24848b19bc33882c705ae203a110c66f0ce211f423d82f107322874682421b88962ffa068c671019e08840684073889e114458e40078006001c06b80a5054e0d2c8e788c9113223042128c391f9600b421480730436033412281e519ad09161a5838d06fe34dc6a68d3107fe0e6c3d283348437029461c8fcb0cda19c4091812719820474163821b0cf61c646a583011a0a34dc1d1824481af0ae468c40078696000c8e788c311d210a4003866f0ce20ae409e80d71a4e1e2c19382c705b211f468f40d791a2349406b8791064d035e336866f0ce20b1c23e8e851a3e0b4468140078696000c8e788c311d2232444c88c1187200b421780a5055a001c16580d6800f02948e788c311d2232444c802d027a001c3c591c2800f0294336866f1b061c6c00382c705923a1468642ad800602941a591cf118623a44648899118230e4016842f085219bc338847d058e035e8e8821b0e2a04f4003c66d0cde0c9c06787830a6e1d2c34286a70eee1e446c540038696035c00184290586001a039cd1900e63502003c9fb118623a400382b91945001e65285fb0bfa19bc2ff86710bde001c1568cad08fa0b1c1928327041a084c54c42ad8596123c1924221840a084c58c40738cde19c4574847c804f21bc43a8c74801319bc3388445088610dc58a40078f1632dc46887911969000e06b8a4f069619b433782ad0006002401382211182232446588c31f9630e4447895b11d2001c19b8cb70e42234465a869f09160b1c3be87810f061e6c35d807319650cde52780d7055a000c004834b004e08844608fcb1872232444788c311d20aec00342438cde21b4055c87318e902a624d8d6e80e713dc3734007804e01a410b82c500e602ac1f9824311a20a841fb8007025e332c19b8cbc800f1c6c468866d0cde0c8c19387830eee1aec0548337000d0fde46880690cda17ec2f783f706460c9c50680dd029a148c2008c3316b9100624c8d7487ef19b43388123028e047418183f70f061e6c1928d7f090e35d21fbc6710cda02b408c804b0e3619bc3bb86bb048e3444157c5532281090e336866f0ce235ec68a804f0486091c1cc867b055e0fdc6c1847b09060c8c1928123028e1e0c26243f38cda19c41f980ad00be0464090812306020bf41918d7b090e360a1f9c66f0ce20fcc6bd8ccd025e25bc19183f907ee120c6ad8d83076a11ea1f9c66d0cde1c6c36887770f061e6c193812f028e3322055c66d0cde347469388d11a4a0cdc6818e8505fe0c0468f8cbf090e04bc191407380d219b433882c7015602b4090811d0096017c09180730372100416483f31a4d100668a83f391a20a848ec400980060ab406b8a4f069619b43388401058a002416380ab015a00c40908c8700be0b2464240ab858e19b433780ab1d0a0fcc65f82c919790fce16682d31a0502ae69382cd199900260048d271af6325c0188ccd014e02ac09184990646) (ReplayFast.packedGroup 6 0x41524bec61512f90b4610382d0856311041584965885212b22ddc1ad03f10d861b4836082c316ec0b048898b762222441c5bb11051ad63378964880b1ad420249d38d8a467a0dbc0632379015e02b81b6939b06cc85449218c1e4282112c66f1241085e10b8224936b200c3ff8dc71302217a48ec5bd123925fe32680b981724232282c05b0a0a13a24b9c52912e51f8e1cb83910f4e1f8a4bec7f107b6204a4b7c1a7039e246c7ff49658b7e12e431087f90c0d257e0a9895b812216ba492c6910d161c3c3c3870a9213023438648ef885212c2471c7f92395238623584ae91973dbc79f82711df923260e1860691373904738834f1c9522663bc8584907f1d4c3a789cc8f0f16b43c3480f896e12e430f8520901b26ec10289aa8f4b10b42584793916a07b2360c8050d811e367998e35059a3c3a3c3c4b70972023c30f851c8ebb169c39347598b1243da393c4bb097243e2391c6190bad1c5631085bf09721ff4360c1ab0c0d1af60d983c48d3708ac15246758c3a439a316c6990bfe27cc31689db10de19d44fb4677834e181a33ac7f90cde276c2df84b90cea188430381a7073519d64d98673842226ea332c7d50c7f1884815439b873626ea31ec9b3040626ea318cf65073a3be2316c699096212bc316846b13ee219c21689f48c5b10cc20689cb085a27d443389f708da119c4df89d513a20684316832f0852273a316c9f51052075c3c184bb0972101c488867d03e2038407180f11356279c2bf85a10e9517fe00e887710d627dc4ed84af08da11ac4df82b5139618c42ff862c8c6321ac4fb887713b621c44fa84af08d6272c00c900d04ca11b44df8783097612e48ad862d01c2038c2bf89ab0b4216944f189df095e11ac4e5846d106219bc25b84bb0b7e007c00e8ec9097e27a432f919a8c5b21dc4ed886b13ee21c44fa84af13aa11b44df900d13a2451c7e889ce8bff12ec25c80e101e216144f345fb84560e4a2e9c0fb0a6615fa2b0d1bb0e961c7442d45578b4625f22a5cd9f1b5110162e984d08807101431684028a831bd485a450d8d8a1c8c34c449b85fa0a72243c2bb0615121602086b10a950e8e3b1875d0d3102860508b6a8737081c4df438380a646fa1bec05901290cf61038b3485b3084452f42458d96097a121c6a90e1d08ce25f85890a81086e14c823281af223c464403f80b2008e368826280132ccc003c2031525001617884a88007001425880050012000c011821b007e350406b800704860e3c1d14243800e19c4337847b1a7e099c6b482d90d52095c17883b50e163464698873f07f244745fd40d78ce219bc011803f1a8211ec0028d3f0436002400180d705b20bc41da8d191a620fe45fb403f8046000c122824301ae00fa121c00300460914002821b0012099c19e8d6905b2095c124873f0486126c612433d86fa000c0118245000a086c004863f0c7608c41cd825505e20bf41d182c1017e0cf40c089db00410df60018023048a001410d85fd0bfe17bc1e0850d07060df2122c66f0ce211ec122848481af001410d80230bfa17fc2f7839b01ae35bc6b083c10706072c66d81e7037a294a1cdc0050436000c2ff85ef090e0df206bc0090bfa17bc12a82f105fa2074118863f0c7617fc2f7838f0396408c1cd80d700420b0405f40d785a226d201fc0050436008c0048003069635a416c82450a1a0bc417e82ff076a0b141c986af0fb615841c8803f0a96155c06b4561800a33cc6758cff19ca1e2c1fc8c2313a61cc48ef455784fa1a9401a8d5f1a36330c6a783f912c914366b0827d19e9126e33788651851057e1058a98800f057c00344878bfa17fc16c838307850916133866f0ce211ec6a08d6104e20a2412244859ac20a2c6c043a38bfe17bc1bec1cb067b0e6c56982d1840629fa114c20914a908763658262800f001c121421b84361264551421b9a7e127c6af40d180b201541844023800a008c068415f8c7a18c442640d18736057c3378c28800b19bc214800501a20e6c614815f88a62fda06bc5fb0bfa17fc2f78cf7195e09f46b340d1891a123c69b407384362c72015c45317a90016039800500560b0c652402b80e60014001802b04fa0b0c654402b80e6001415f82c3193d001615f86710cde10a423d83990012000c00282d105fa0bc417f83b501ae03446808cbb19ca33fc1c68f8d19a2238c015889903ca25fa068c003069600b413e8d4f1ada330c6b58d1b071a3e340688cd881af0d2c6748d311a9a035c6608d4b005a0e347c68cd701a323840af8a3711de08a433b821c800b0afc338866f085211ec004800306960e6416382670cda35a416c82fd05e20bfc1da8257067a04f41be8cbb19fe33ac6778ce5014e1e941448f8d1906238447188ef11322274618821d01ea00142b080d119f614dc3cf85170b5d0df601686a304fa08a468d8cc31ad6230461c8f8c867b33a468c8cc11a9600b43518f8d1f8208a216cc2d91a6e33a41358d0485b30b64671827d1a110b66138826919dd0b462fe85ff07860e0424d8d4c80e701cc15f8cf480e7000c0398d60848b343464882338d960164131407384fa3502004c0030cde19c4039842908fa00241198244801319c43378073085211f40018b8b001209162fe85ff04fe0e8c1be83c0846719c4004823308b6114458642338cde19c458e844f17fd)))) (q (q (q (ReplayFast.packedGroup 6 0x3aae30d900e86ab0d547558f5506be3d321aac3551d7e0d3c7b34355869a0d5475950a1865e0f2c76e5095879608e41978edc89571194255509388ce201430c90f29dfb1fec3fb86990d023bf2847c57d0b02139c08b508d8c42207283fc0a3019d41e602982d3048d41ae02c829501353ac674c8eb104ea3a2a832ce4306ba3aca82dc3ef21c141562de85c10fd1356e3f883d91ab5406e4028862a027201415a872910b53e5e30181f89837069c0ff4c0786860d1400b868f04c92fd6609859b18452e767358e7106da390a5b6d01303b225ba37ec7f921911bce37e86f31b8d10e65b684530872306a5b6cbf5088e301a551c58b17390c965518324949f08445274a298c2228a205cc64901712c76235901a95d3182c574472b82962c722ddc1d90b7502f639580bc8c4f0ed41788b6d1f2e0ad2028c62700a125362c7894c87e7059c1f945678b12159a817c1ad22d9076e30581da8a03182c28050298b12416a2ffc6910bfd32fe3fc8cbea04742ac43050118de620621c2c385200f1e9c3f44fc78be2424a7e0c6f7103d3ef61ef83cd17c13ee63b390b69edf326c162496187ae2582610c52f18413cfe2a082a49e7716840aa4d9d8c323672793c019003a12e408b857e9dfb1bdc40d46f98df21bbc34c4ec98b7e43ea6efc1070b4237462978580892f093424b4dcb8aa615342be459d8a5e167486b4da9900a119c4304d9f8b4e43e26c6c74d0611362e0d490029b0b36ec4c04d8382ea1732657c42f195d36064188966936b26d442e4d7f8d623f826bec14b05890fae1ea83eb14e135ee25f8a8a9aeb2dec0a94405808a10124aec5f3216523564ae88d49ae3054c0ad85a5024135be2d48d0e9adb08ac6934d6b83da030465e44fb89ae162427d4d698356400a6b3c0c103d9358602f82629ab7068422a90109aab1ac43578d9a91570704455902e8adb163c26b80f10ad9353e42e885b0ece11da4c7c5a1131d35365bd82c49a9706840f84d49811a056a3a9c467095d15b622787530ad9351e47a890e9a8b41942044d4180aa008269bc413159534c62d5815a9a5300845bd80f902a5349e04681cf1a4b0a9414e81a9220534860448185038d347e046829c9a3b01ec5bd81569a372014238885c9a3316ac0ab4d1792aa244268ac589219529d63298a749a2745245604d118416081c52a4d0f81ba056a686c41b159d29062eb8a410ba911661058a548057116401545c9897e183432885c89a172dcc5818b4c9a07340c88f8bd09a13201c83c4d0586362d821f4c3e907aa2d3a681c34b223e1eec6324d018fbe1f3c34c4cff8b2a40a2271c4b909c5222e33f888a99fb2014238910499ef201442d4cf5924e22e2677c09119d71a9c3844aa3888e2a8a674cce917420c745a34ce9861e0c5c5b047e3872e1abc3f14ce58fbe1f3c5a04ce38b4a3512670c58b01e207c484a8b9c99bf14a449e891f0bc6265266cccd917ee111c6084cd98872114c6144c318eca30c266bc15b0aee054a669c68521b50dae7b3836b1d65334634586970fc9333613284e50da21612665c3ef04c51a36342868c998f0a7451e82a491331a4425c869509762262662c3d9176133060568cc0998745245f54cc180aa045a65fc46b22090ef61e283bd10020d1a65ec08f229d1ae602386b899771e6c42d4cb9914218ba65bc6b1099532d63e182489967010c11a4cb185ee3eba657c22b072d32b68d38392995702b408b4ca98d4e0a92652c167068d328e40388011f2532868dc85ae8c47097412f806307dd02f605e82b48a8f01f487745438a86188c2a34c9f993e114c2258bf2993f304422c8bd6993b08ac1624bb5854a0a743658f9494eb18348034a6d94ea29b41ed8bb494eb0f9c1e78a7499371acc11a468d8d1a1d2a64cc5f30bea0f02128c5f50be609441e14c9780aa025264ac4671da90fb61f68a6907ca29920d7c3bd078a06bc1a34c93900a2182648c5ef0c99323e34486930e953236534841714ed2c363358b0c991718343088c3a990f45245a8451f8122147a642c1071a89320e07d90c298fb22b43174c7b820e055a61bc685046930ce35b823488b730cc229845b16fd30ce608844f174d0fb61f383ed169930c62d38580844b1d941124c2189ce16125ffc769020e1602128c2510041089611284dd0c8e14c437c908e97b72f6c1524bfb8e621a625edd0ad012d2f5623384aa9787016404c4bbb8d6e1f9258ac5810b0a137c2db4aa3887e10e45ed4325864a2a8c58a4b9d8ea615aa5cdc00d001e045a378c6f10df6371a5c9cb930f6e1ed45dd4b9397861eec6104b8384560a725bec4b90b7e181a5bdc0d301b200825b5c61b030641fa24fc335153112662f9906a892f06a4033448f8bee17041a383c2891b3ccc79d85c71cb912262448497091a127c798448989123c9c24c8f5c8913123c2448f24924b023c492880e954710e45514b1d80aa00dc04c4a3f8b32162c51f48c78b7219444934079918e13e203bc1892175000603b800100f12c360eb90dc961706ac2964b0388e220140d58dd095f30e5c1c887a706912bd6418847510b92bc62d2908a95df06cc23781fe95db19240fc4ae98ca2443a551c43508762c2a527c2151401083652f820d13f928a61ec91aa943b09d48e04a11865e4602502c1d7226902e631a80b8919b182c46649fb8c16) (ReplayFast.packedGroup 6 0x11b458e809f0c96428a7fbcff7075547c612f84f710062eca8f7c1ff03fa1814325912ea3db097c262825d0d2200347d551eb88923b828f4c90f1d9323fc1d541dd803a007c0ee8ec8919b01c40ba88cca3cf0814521518782f619548c34897912e07024cdc43513353ff61978ffc933b05bc46e49718cbe20c44ce47598f922602374c4eb196e1d62026c04d09ea01d44b886e8986b14f461a508fa11e04728f2c6ab2149438e01e90e2a3c702347cd51e19a420082873c61d0ffa439a8bcc2111565011e0239178a1372734325909aa2cf040c5775063a0c6181a449c7fd0c4240f4449881ca04302340a94bf98ff2408221fc43f08962fe289cc833125d25e608180f722ce25e40a94d838caa360a811d1392045477e3ed8d9ca3bb00dc04b801501bd47663aa8852a3ab18845b651d18ff61fdc7c94eab8fb63aaa5d7c1a712362ebc7ff519b88d618848cd50afa15e42e28e7c08d0399473630e8820a33b1dec34286c52339470e22887551056214a291c61d0a45401e2bb877c871f1adc1c748b790d62d8233dc86716c90aae7e58c39116e19ec1554f6d8d4e1d2a6f4c475022a218c323864b0b0a180c1004d918ffa188481e881d0d52401a615c0931f4d307e0d2818112952ea619783cd068a3d0a5c7c4bf1ed92ce602c83fe965b069c0fc4a2f945e30ac18c8b8e949b2ea418a8a4c96572cb459c87bd16552cb63db87bb16592f0609681271b211b0633786c092eb06a44ba4b93972630bc60f87bd1781365e6cb81371bd147060d581a708ed1c9639285710a693f9e3b585408e171c3438587fd1fcd46fe30c865f0d8d46f614182771d1932d6362871b0c592e764338ba486df20c465a436b973a0dbc1b5436d86da3a8a1abc35706a93a968de835306ce3a928decead06b63d0a7cfc467100a19e47cf885ca373472c354863ea357188487351a78ffa0f028d2c1ab0781467e4919081007206528cec7e9103d449e26b9126927724ec42050b588da069c84190b503fd129e23484a6a16742cc0ff519b90c240ac42e88210ee21aa46e35181802e28ca8bec463095d45b6414841903aa101a822c6212089456e1d491598c9627321cac7af0729455e115914f8a820a7a856d0ad183544d60328260a24b1f0441b90b6a22b420449181ab0c421fe44189017205642dc81e84710f8e1f447e186c50d320f0c14c817c8d8f213440d881d0d8e20d2887c6a7103543ee3fc88609537308c6148867184d249654d8913124a21ac6144d098356187c6844df18482098c0318606952f276c4fa887313e50ff65d28ba310e62e2a113c3fd044d127e0fc847a866f0cdc19a8ad3040a28aa19bc49f066e2c6224fc49f152d37be00a800f013137b66f690fb03ca079c6fb82691bf937b66f78ded03d239126f7cdef03d239741348e509bdf37c41348deea1f707940f38df2a1f32a5454990ef90ca2a4282fca4b10ca292275fc015001e02526c5cf331d6e09a477940d78052035c03a4d71a2fa45ec28e4d6d8366406c271c64b0401020630f84e30042020428e4ce1820a169c7aa4c7785aa0eaa62fc05522b9314e0d381cf12de2ebe0a78b3783b207e2593c1a901fa07e2591c9fd042629fa589ca2104262ef2584ca27222a2882106c20d14fd14862708520942b18742db45318a62161218dca1506360c7c5c64a1594320c7450a4a9b984a31ac4378c72924b308c489c86d10ee31ba3c9c79312a11a361a18d9502d2072228fca9b17e103e60478d6f1f4e071c0d281a901f224945bd8cbd02a6147c8b08185008a455c2578ebf085a1a34124451f811e3e9c0d281a901f224945bd905f038e244c6b8800f164d03e604781c71f4e06ac0d289130c3e03e46b68b091a4d03e604789131f4e06ac0d481a520be147c0a98b1301f22c8c115822d1586008228fc08f038e35bc489851f1f4e06a40d28b7b0d2a27cc2ffc5ff13d92c9e477819496470a7417e84ae9627023c0a98fa70352069482f81c70c3e2c2c21684a7162635b46b8800f03292c4e17e829d04562c26116819495ef06847fa4913811e187c489892500ee2c2c82f87a5158727544e889f313ea273c8a489be81af035c10b4913811e2dac4898d8b16f52af632c865b189d251605b82b492271e94047815b0b4a054c0708cbd16d635bc7d381c720be06640d58189030e4584258840d1226251455e90dd03a62b0c22a8af710e22f348a38c0a95ef31b462d8ce1189d2b0e5bf8b7322922e9255ecb77157a113c5eb4a9b90e22fb24a2c94516f22f642278abc928b2a6c5c08baf0896251254dc4551536317c5728c5318ee074c6704a9b981a251641481d7196622e47f9918d080d244e5618b0916462c9c59c8a9b166e2c4c8a88af7154620a40ea8449080e244c4a24ac396662afe4388b2e957b2af40e98b7717d22f9c6708bec957b2afc5528abd15862ae40eb8ce0a1bb2acc8a38acaa1b7120425750d7854a0a7c02c8264a19b21944388c6ea19718345e550c388da12ba856d0ad03f537360d387f91b9942d66e685f3215942ce31090ad839e072c02a803902c942ae01d86ad8d5a08d2854c239169941de2e185bd0329403e42590769ecf11942574f55834e246c0fc815903b23ffa659c1d70342112c0f8438f871e32ca092c04d004a049403a4ebf9d7e32c41624ebf8086326a409c7b51025)) (q (ReplayFast.packedGroup 6 0x11a407387550f02046c1328b7481cb06f44fb89bb01ca0b944d98203218626fa177c89b1c820d4c1ad9064837b0e6c4ed82ef037a26fc24584ae85df039431e41bd909e03944f386950d220b1c3aa8781037a0e9c31880e11ece1d5422882c70d2e007c3488019069226c413287f32386268c47282ef073a3b9419783f9135e10a477c439d85923c841ce8f2c85df1a5400e82c7056a0bbc41f8f068c631a5400e82c7056a1a5c00f8691003246b41a489b104ca2dd43188f071d9620fe1ce8f0a8c630b7c1668eda874f039431e89ac837b213c3488695058e1e044f380e5037a18f44df41bd8eaa11441d386710026007c0d9846516de3da40c781bd1cf10e9e22889d10fe6470c4d088ff1292273c3f991c3133e3fcc00c8691058e09943aa84511fa227d44dd841922da10a431840e5913e26ac172883f1b9a007c34b80e507320d2444f89e70d2a00743488019167a2e5c90e83a704ca046c3c080e716ea1d544fb4b759c5638bc1ce8e1a967b1a5434b86910d16269631689ec907f227c406c80d137d203e23584a886db0d54407836d1d49203e1aa83631d490b961cd89da81cb0e6c4ed889f0c42279c34a85bf09720074348801916ea26944e886c10e2a1ff459e84632192046415a878105ca16d48cb80e485cb024c383880e81cb361c6648d23107e0b9407249a5934a27425cbc01d0032069c90e811b03fd2dd64e88b75134b1a5c00f81ab0e2a1ff44d283c096eb1a5c00f8691003206ac38a87fd08c609841e189a580060d1a44fc39b13b62dd434b801f0d2200644f684b10a5a2e541a489d104c610a45cb455f8fe6135c33385eb113e22844d2862f0abe214a5cbc9c500261a2c4e7823521412e5631087fd1246488c9138f028a5b188486486050a5919ce32b85b9097e2c3449a853e873719cc1cd439582de0e52339c67316ea26cc4fc89f713da21a439f89f496eb1a5434b86910d1618b24fcc1a70d6927ae25b89eb236a27e204fc7f9013d2dbe30c87fd16f92d2e30c87db0bb52d163ed861b24712d0e1978f4c9137390444d835106b23aca59fc29b21552cf63fe867103662df259dcba7086e3042055cc73015630a254ec73b17f50e1635b838489172a741d3846908da122c5d34a9d88d21e945d249c98cce14a448f9232925b182c44b8ae88ad3370c289c1331b3110b626b84bf0a5213ec8188568874f11a45bf83a7034e10b4232846908da2e9c5d18aab0a2621945d2451396ee27245cf861b0bb2197c5b983cf20760cbc20a8ff5121e17842f388f5125a2a743d7880b0baa366c6ca84bd039e3d24034851309fa2e5254ec3cf20960dda4e4c8f717322dca465c18920110e9e1d384691eb5228e485916c885b23bc2368469174e2dfc41583a7142e11945bb843316e6228c53381a7129612c40b78aab1f9e244445988cb085a2e92465cb7f15560754206865b03da032492248a388d22dfc2328b7716e611b491f8ba68fd71fac40d43a788ca11a423683a716ee2dfc5d388ef24810e9e1d3846914cd0e9e234846d174e11a44518ba317320e9a451c3a708d2272c8ea43a7a48617140d3846508d211b4923923d0c42252c8018b97039e365404182ad119627246298f55020a0e9c4518b3c874f0e9c59d88a39d221ab4619881a874f16e419792031dc635647a38b43168a2a745a583a7074a182c26b88a32075272600f81949197069c0e782ad01062dd44e48b6f167e314c1e58e911e523bac35682751195491e2348b7f08ca11a45bb924708d22e8a923c46916e6490c47b84691555490e0d3891b08d2272c4b58b9e973321947e88ba4972f069c8018469248e490c5ca8b990b1203745cb52478b0e069c08281f90c9207642bf85f1097225ba921c58702ae11a40d3924320062e542c78589174249163a08b96a48704142348b98a4832dcc91fd10915553d566298f54a2070a7488182a4a47b069c8f1523b8fa6213289cc26b1e551f3e3e79138a18f1ff48634949833a0cbc4a452398312176a91bc4751837040c60d51df8312477a4c4d0d909961aac40d40cd9312033291ac1a701263e6a919c9350a8947de3f984570acd421e8fb9087038d33d60eb8cf51965416e7ef905a80f3182c25f858909ae01e2850c3cb065e428475182691e3148c628b85b691531fcc415903b1152214a917cd951e3148b6415844d0fe63f3c7f9899f10a6244433e890f11fe0cbc0d08cb31fea0ecc1e58a1e81e70a6407951f5834247d276ece8b06b23b72915ce4f04d2396a914c6532415489e0d592259f860f0a911c1ab039e45f405952218ff61bb44104ed78ff61fdc90f4e919d223ca477582691d5d3a4676b8e9d04e23a4276bc26b04fa3b5a90fd0ed0f4125860ce89609b4737046d682691b45487623484aea43723ec7c852198d1e201c90bc3470781485630c87d3202923de3dd83cf11ed43ce236913121e5484e35490f4a2431ef40bc8921079a4482908c6191041483e3fc861d0de62082906ceed05023b3a905c60b0b9948268de8daea40f0e6411c920587960cbc8fd8edca4070cbc1e58f46a1eb1fe487d90f510b948063fc91252395466e3fc919aa3ff3b4471182df1e0147f625f9028a3f719bc27b86230c8642da8f5c23923d51b3e367857b0ef547e617f84f6a3ef01142664ee1a2a60d0c77051f5865e075c20b8ff8a3e7) (ReplayFast.packedGroup 6 0x2dcc04f8bce956310745628ab2882721cc43a841d15620b1c5ba84131062120c21886430cde2f345d88bcf0dfa18843118b4d04720c3c7684b75883a29a420e91789563192c4e68ab1083a2dd44398ab496eb1074562c20715fd2ac6241864b139a2ac442b8ecb05b12ac632589cd1d0e0b6253cc3ef16e929ae5a7832f16a11ade35b8dc6883b2ac44398831090610c45588e931c8a3a9420e88370c9627341a28acd1c5e2b1220ec8370c9627341a2841d107220944398a6b2106215c23a8ba3181a2fbc8c683c91f9e3d4c17491e894d7120c5358f43042229e41978a729d4b2ac44398e451d4a3b661038b309d4b3914558887315bd3916558841d1062120c21888371c8a3b6456582d91d4a3a1c1a2899b15813a964dd848305b22ac44188431106e215c68683451d493b667228acb106e192c4e683451c8a2ac4418848308623a967178ac09c8b2ac4418848308623b640f78e451d493b661038e4516213b2e33787151a193a96108864b139a1074321866f04262f5c53b8a270792420c310923d08ea188c5a88b7f04723b9a722cab1083a20c42418431106e192c72289cd068a0844752899b210629c2752c211106e192c4e68345083a3a9442b864b139a0cbc53889d110ea48045f64e45956220c4241843105b226fc7228eb19d0e215c6864e45883a20dc1a28e45160d3a962528f1a9d3f120c16c4a4190e631aa391c61b1481063600f8013096e06343914e93886620c4241843109113a2e32590829d0f20dc3108e41835619e465281ca9563390455888311ceb081c5994e4b8d664592558cab11062303a558ce41106e192c4e6834510622ac424184311c960cbc5f84e4b8c9627344188bf1107220c441283c9086a3f3c7a7890f10ae11d447f8f5307562e94174c2e905c2389e71389451e0939161e48e2a9c8320c45704d0d906e20e4321866f0356188481e920f2402150488d889284f7370c13d8f369563103c6864413883e104c5584e2f8792104c715c32f1e85345e41481d51a2e10226f4c43d08822eb26bbc20105b116fe2e085bf1bd133c667882811aed386e678827d1ab937a639090269b0709d46c14dd38da20bd413080150efd37261da88858da222126e0c5c10b7e43b26d9c2950165108e16784229b0f17042e183469b071afc83c4d6d807a35fa6a0c6a70f3e1c32648c6c5192102ae0558361184932462e085bf0d4e43aa469c5530b6d227601b85bf0b8602b46a046878bda324207ac8d3113a03d21b6c6850d0e1de2055c8090155045e00c801d022d02ae055836110ca309a1b5c60b1fe10d8e30088590af90d86055886d10d231c21afcc4f10e6305a1abc36b06be0d8472283671ce90d561ab8ea506a90d5e1ab836c86bf0dac1b0835f06c6392a03ac025027601d26acc167031d2c8e591831506422e82591ca17062e2912527ca4f14fe28ac1078ad2949f293c5918a549a4f439485c45c98f6a1722409c60d102501e6328807891531134454449780fe125a691c7f92371123e2e1848e9983052c6604cdf8c1e360a668c03b20d5332617c877e972f12ec5cb48999132039205cc64101711c9e39380e48ebb1d740724051896a014263ecb0b1a4d22ae30988aa97f7199c66f494d8c162532247c5f9091d2e6632890fc972f3c9c0724447812245c2015c44700552dd6888826500c63f7a5b7c7fb0d96472a5b4c6850d1e1fec37a8b2da4221fa24f3c1a7231e03da448c4911121278e23c848b0901277e18091d2935f29241078ae0935b2914547820f15b926a613982711b4519ee5b0867b16cd269e4d389a91f3a0a2c1448db29353269c6d68ecf051a3bb24d3c9a7135209cc13a8dd29353269c6e0827b1e55269e138827904ee3722137c9a704de3ac413882791d3d269e4d3920d04fa0a1476c49a79d163a1c1458e9284df09a41379138918f18f45b448b78c3e022c0e4445985f63f521dec1b307790b6616c82d108b22b4a16cca9905b22c6241fc7751bd11f860468fe48c5f11d43ba8115204517fe3ba81a708ea04546f482010c0240d22eec6212161175e5d2920716c9039607289d48adb33440c685dc885705ec73f43a7934e08444d441bd88d643ea072c0e513e606f434a85fe837b0e9c4f38667037a26ec4d981d50406083c4df89ab107e278c29486590fc2430c4fb882b0fde175c2b689e90b72231c317899f115a470c80f89cb139e10ac253489f8b7231f480247e193ea26cc10187e1137d20fe39e89f50fc3430c43289f68baf113422889d122ce272a2b6c56d0bae17d44ef91330ace272a2ebc6170adb197c25b8013003e175c2b68d9a8f0f069c89943498dc63bb20dec3a7037a279c3f0834913a21e1c4fb88e1137e0e9c4f389cb01e2451c47789ce8f0f1e9443289f48693279c1d381bd0f0e277c257843308ce118c4fb89cb10561fbc1a447e19ece069c89989cb2186274422487f10f0e277c4fb882b0693159c3a089e2837b0e9c34b801f1356203441f89f70fc20d244e881bd113d1f8640687e1074d227e5cb83a6907f007400c883e913711b4841483f88da47cc08d91ee8fc311945cb463d916e2d9a318c61f0d810e9e34b868b0d2a1a441d389a48adb1f840c643f982062cb21d3c0e50e7e2a5a1cec1d70ad90e6e2398d6c85cb11cc1d481b309c506f609189e70d2a007434880190916))) (q (q (ReplayFast.packedGroup 6 0xd14286862111c6192c44d8837107226fc583854123362b9c9038af28a1b18fc3d78d230c42238c3fc841903aa196c41b8647104a190c3378c8313a2175c379919b1b8e14342198be516ee40b43648199073a2fa42c280e103e222e446f8840990710640ea865b065e112c2038c77921626444204b9383a21aa44ea82e910aa29f431b864b113610640ea865b106e20c44128b931b220d1463b872302de21c48c68bef1662112c1028407148e243c48888f511fe22cc33e81ed19660304070902116c60f2c1d58373047209a45d1846b1e3931de5a187bd02f621c45d4c41903aa46345f78b31089608142038a4701f2243c61f88ad24512e4e325889b0cb6182430d875316861ef40bd85cd10e2251c8c68bef1662242c225916c9687318c6618b2894fb192c44d8a7d0ea6104a53ec9ed106e20e4471862114fa15048cd8ba917da2d849038ba0939b0814510485590aa12bc174485583a21aa44ea82e908ce215c2358bcd0c96226c57f8bb116e608140d08a21139e192c44d8aff106e20e441886470c8619bc4388bcf0c7e238c3108d23241e1fa43168bc522361b241ce81a5179215f42c2814f1906061c0e3441398d62fb48a48b2e85d321544e6841305d229f45ee42e9968621544e6883108621aa40e889d50832104c41b8399068a2e4c31087f9034e0e6432590831072190c337885705d12e4e35481d113aa106441b8399068a20c42188b43065e354c6a8885503aa196c2098647104a2c642259129066e276c7e7885708ee24447a9867d12aa32cc0708565183230c45788ddf0b0216146118c13182e161c26a84e50f0a076c5c98dc694fb19bc38a8eb0939b29f4209864b13992e4e3fc86371c823072541c253078929f641b8399068a1aa40e889d5106210c45a18413083231dc53f485588262ef453e8855082620dc32583450732273253ec855106210c435481d113aa1064209864b139a0cbc63b8f43079e2a0a53cc17b02e629f24e6c2d9139a2f7242acb930c6e20c441b8723194a05bc30d8b4308621aa40e889d50832196c209882510aa0cdc61287b7163245245ee88711616308c5a98cfd07ca2e2c227884103aa26444cc8997121622cc47a840903da0dec15380c1043e0b1242ac4191072192c321866f034e2734841885710aa0ba623a8a7917ba2e2c1978f5305d23b7a5c9cb4310621aa40e889d50832104c4128b93184a196c7728c1c9687104c5de49d588262fdc7178c0b1a3e1fe4354883713aa1f048e58a7704062d0c5884e418c32390268fc1d10d522edc68f82031c89347e6068a770f6e108432d88251a3e3024772d01f1dc722b476dc9971081347e325889b0c6e2c440e989d5106e20c430d872302de060c7cf8bd70fe20f3c0d08205144e35545bf84551db607c445c88bb11e623fc1bd8d5b0762087c5a882371a3d3b6e32380e101e230c46024d55907218dc23587671aaa458a745c4b901ca1d7408b87650b0938be5db841317ee27547178e8b0d5220dc41c820314ee238c310919b1b2215041228b7f17ae2d441e5907c9d17104c5fb8e45a1862c42720cd9b0fae2062717c1d11c5721c46064d13840629da354c6a915952dd63e088e28d53192c5ba86a9113620dc71583451566074441c8e2f1a26238c31090fb08d626ec5608aab0a82481c54f4d1395be344c54c46a98d522952717ce4516e938ae3a98b749b2320dc2338e4097fb1f0485f4ba98ff220dc418866f068a36447438d0c8d532acc0e884130d522b2420b8831086206e441b864b05b227345d48aba8d532acc0e88837104a238456584170ea60d14354885708da2ff263bc3cd1c552ff62198aab15822a641e6832f03ae3d2c203890f1e3223fc63b46a98ea61aa45598acb0ff2074433790fb13762b04743912115b52f863fc845e968720dc23690fb0e762602354cab303a220dc3548adf15961edc1f38be122b20d145a18ac097c320dc41891768d532dd40e8883710622b7c54c8acb033645245608be119a61f943548bfd172130be1048a0097fb2b2c0eb89bb106e33f46d48aab0e9a1d942278ad901e207c445e8943243e161c2b5874115ad2f865ba81d115962b7c54c91491582119c1f387b710e22b7467e8aab089e3daa5c8c87115b92dd62098ad295a305e456841fb8c9618dc0fd91530bea45ca4d7c3e702f21eec73841d19062074457045d7906e43ec4718d230a19107619783cf1e89074632589af0bae226c20e841310622ff420a8431135e175c0d38b75106e20e441286430cde426c1a28be1065e3d4c717843310aa11d40e88b9105d2243c76f88ff14f20eac31083cf185d38be2eb8e8b135d175e4d78b75083a104c4188c27106e20e441888251b520d147178bf1181e27d44718621233615042eb4e9385aa3c62713cf531e360b3c16d8e269b371aac3548d9a935f26bc74988311d97080c59949af9d2610742098831135e10c45fe841510622ff441b864b139a0d145f08fbd1c5526be20e8b751d2620c4325882508da43ec6078c71082a07541f389af226e27340fd8ba517e206642248ea5865e1fc47fc49af906226ba749c83115253a1e32586370c32117c41086c50d41391642b84ae9c5f303c5998c7117e210545024b7590ae104c41884af184d2ac60088098883b20c45e84413906210745e8841d08262ac443a8873179a) (ReplayFast.packedGroup 6 0x112c414865b0e5e423440d90190db21bdc3808b59138a188491087f70d3218045b381d3034207bc1028c1f119612644ae8a0d16be061403485b90c1612bc2af848116ba0e8c8b085308e5f106441487db16be253c3978b5a929f1ebc32d8205141a12c4420838d133243444a7836b16b11cbe3109221138a1cbc4e04ab58c7e1ebc41488ef19062d32546ca9f040e2d4a53ecb4d169e2d946438ae694e7133c2ed4a6f868a208c3d4908c94d704140ab488ba0b60f0a207c88b0836103c566488b956a10445dc420d94d62d32104c20d111629bc1048b1894df083410a888a94c721dc56e4393832235641c94a619522084456f435394c20d4c791834f1d410d4e1b383531d2d29867978e9906b63c6252cc61d0ff241ca4eec541103527567d28ae8921b1884486488b841a27741058a06819f02dc08d4075819e222c03a47c5987a12fc63047238cde19b43be46ab8f8e1eb2354cb8b174221dc5d1451d97162e84281c8751749134608282d8884f1b1438d877910b2215c46886ab09a207dc02e8b9b016a19342138da12375134635585030c0e1c2430c84d1196e2e6c0fa842680bb01743e2440b8c3a14721d6c0e50ef63fbc3bb41fb8da213dc13080650e1507460e88203157d07464388a8e838745cc0c84047808e2384174418d906e20e45a09162808f011c0c681910e460ba44ea86a903a2070c0fd8203151629c43de8825190507ee1018467106e20c45338a8b089e0eb435787e883870ba43a98047031a064439181c305d21aa40e889d503f6102c5f6912118c1102e2058b2910ab4484583440b82e620dc1a2841903aa20e4418864b104a11b4205832f227a21c45f781fd22621fe487d81052339102e7328e5910aa2fac5bb89210596251c485840a90ab11248908b9e83f720dc1a28a5f14ce29c4545846d065e11240bd8e64831b011c0fd885514be21540e1804705d2074431b8a59031a2a3c4388a9094b3215439180470d5207444ea84190cb629c4197844b229245b4485899115222f843d788251081215602382e90c6e215452c818d831a424a52cc1d114b221c4354820303f62cc252cc1fb0d52080c0e18b2e90ab1aa40fd81c3139e07ec0e886a910aa080c4388b3090ab1aa439181fb03a227544128be10f5e21544d4c203160d07ee02382e9106e20c431b866f08da26a40fd485582e6106432d832f079a21541bb41fba2ee07ea391c2e9218629620dac72314bd06be41b8805035e36a43688261002e06d490b4a5d88922bca4e7c203165d26a63fc90fb031a3a1a2b6c8711799070e17490c303850dee41b88391302458a0e1c1c3008e275435481d1106218dc4d489cf0ada296452d8203160e10640ea8839104a0cbc0ce83cd16621fc47fc843308920dec5794a5b94be36ac8a48a7094b3011c52c8a688adb007c00984b70ad92966354820315fd273e4d48837008e18dc0c6861917f926a617481c3008e1aa40e889d50c8e06444d48cbf1d16273c41b883110361cec3f449cf906e1f024e6c3cb065e13524d8c5d715fd26a641887e71352175c57d8afd14b22c041ed87b502ea39c24d4c419106e0d1441887e705de087c4d48203139a1edc8a489b114de05ec47c8a6310221bc474149cd94e62a34197817b0f7a39a24d4c7e7165626a45308a5d11ee296a4d4c1731cd239c41f3915092a7003484b489b84061c8e10289fc8baf080c534450d841e281a26ac44904723fda0e1c75305d1011e2868837008e273c5ba82e9008e273c2868839038611ac1bdc7670e76458a0e1c04705d22f3c325889b15fe143435481d113aa191c5b981c302de0dec30d81831f3e2ec41028a2109aa32cc45d88ff1ab62d3463e8563857e12c226ac0e101e230c45e4437b8c96226c57f8bcf0cd6196c3238bcb219616e453a87531762251c10281a10fe2047c5868953144232cc26a85631b3e2f220e1c64b05d2226c31b804715fe2f3c35481d1106e20c439187e7223e1d4c4e68bb116e642ec0e38b4d055a0f6411c8eee808f0ba428686370c96226c4ea86a903a220dc418804702de05ec2eb87230ea62d0a023c50d05d2192c44d89d50d52074441b8047137e2dd4325889b1662070c3a98b0683871edc325889b137e209447b83cf1652237430d88f112163f3c2248d5515e5011e28682e90c96226c35481d113aa10644188647104a011c1cc8a05089608147e789110cfa32cc07081c30c36175c5618a471862355462c80f11745070e4ea81d1008e20dc1cc88250d52106450282e90c96226c41881c30c7e348c3f441c396861ef45d4404785d21d4c174850d0bae192c44d86a903a2275420c8831104a2b0c5f787b7008e29f44d48beb0c36070c1bd83e5169e355417486a9040a12c451287e5857e31f20e1c21f0c6e20c42eb864b11362b0c41b86430cde186c39187e5169e0a7c6aa82a521ae070c1f74a7d8832196c42ac8f51db51f96133861b0c8619bc10f8d550c4609ba023c6370bae2fbc3db88310c96226c5618419106e20943788b4f07ca011c4d48beb0c36366c3f2885493531edc20c865b1dc9215637888371062190c31b866f0c361c8c6cd8d551b8e091488d81c31dde26a4797404797de2d3c1f2821f17761ab447c804717d5175e325889b106e191c65f88e31d161f02286c2e90d5207444ea885514fa2e4c3108d91106e)) (q (ReplayFast.packedGroup 6 0x10bc543884d0e361d1431a8639129a07945ca81051a4e369c0fc86ab067e2a1465b81b116f612fc7034b958e9a2a3c3fc8a890ef6162c29487c30a8a206449a861d127a3454542494d8faa20c4426863921721c6c5439085129a041480c81f8929b2a3c3fc8a890ef625343e18a85161f187440c4a7b8be240aa4d1c6930ef5263e006822d010a440a416c105131d1fa6331897e8d47104420f8a7a8c4b106c20f8bd086e72a3c43a8a9285532ccc43a8b2e84a32fb443a8bf08223042c0888020834731843f48c62833f10440ea843d065e3e447e7837312ae0eac201819f03461894416882f0d4608fc15481ed005a221a033cb0b0be242ec04681ab123634840c080f704a200841da80fd00cd1fa643b872d18391ce61348eb88e5b2b6c6048cc313461ce44f487e918c61cb45dc47e98fd2430c6338f6717d61134415921d173e2c3c5e583cf065e3f3c454890f11fe0eac25882d505c20ae477f4b0f9fa21ce65ca8cc313461fa4861873918922c3c90e88bf02de31a40ea865918ca319c5f58b9f083230ec52180c903da22bc477890b20762f2a61dc9e9034e400c6708c3b23ee3152587c7e921862c3a298c7150a612e567b387e8961f442c63247e98f4a302474a8c651986268c3f48c670cd231a40918b0f0f061ce46248659090621945948c6308a62e542578beb09021fcc74b88ef179629bc81d922d23ea0cbc7544e978a4e14a462a8bff8b4e2ffa656c1070586055a3f4cc651652330c4d1882908321d4c3f48beb18c6281475049a398c230246618e970e7231246568a430b323a648618c67105621ac63189e91ece14c45f5843309161fcc3a8831910a622a44d18bcb12f6414481c4cad99863a5c0d39133195a3a645cf8f671fa21d445f588a917953a6674c8cad9d2e430c633469b970608ac34d86cb195a1a243844e978f4a3a5c6304ea9879624447e5895511ce0cac6954c7d845631f274bce971d33219c6324e978f4a30246338c6119861ce462487530cb2319474b8beb083220a44388c630c4240ac3d788411322242c7e78ea09d2f2ca42258bea8f0313843c04e838ff235368d78560961f074c0ea8b0e962b2c542d945478456151c6a64cc399862b6a710c6350c8e2132661cc0915163a0c6618beb04062ca44778bcb221238846334cc395163d9c6614e839d063a6264ac04719293a0e56d8c6310ca319c74b8a8a8e731ce475849b5891614c239cc7410e711fa65f58621181227a48cd90570dfa2e7c4da8bca8e731ce456d883b1d5227a4630886718ce37348cd863f11c6348c59488ef008e1fa485b87c30d2608143bd8e8314853aa67548eb18e923192754cc6310e21d0463047398e821ce45458adb18c23aa46328cc318123d9c8618beb18ce44247e88bca9d532b6c4f4886718ce330c3fc90f29d4323bc5e54e998f4a319239ccadb0f4a318c632886518ce2a2c74c89e904062ca4236873906f53a666318c6110d63a5c6334d6782de359a4daca6f240e2d7a1bdc37b13693a5e8618cc29d2b479c5944e878ce21c548ea40f38c42207c0e680f307893a0e31085a11212073c0e381a5230a056a484c08f121139c686d8b95a07a1c0c3109221172939a601b809698d320ac4148c689c8b011c85b4e438b5640da720c1a708ba478271fc261016600340ca81cc9c5f161407240db9dae206a06ac0d501b5388623686f69c2f41ec37b4ddf811a42c2568c3b90776416a53cc61d012d294e53c8ad114a536ae571886915c12bb608287630b4e2bb46cdc159006e055a6accb631ab22d4a6c8cedd1c9d16062c08e2105be3b3a2c0c2c9059a385a19cc765020a169c2c083390c923e5a576c105004240bc57691549ab321b45b34d55898a0ab40a94d5381ca1d8c336810503b92e6e70a8e9b059a3a52026cf1505b63872014c02900991d8e25d8b9a8ec31d8c3b081209aa30a5c3658d609a3f12e425d857d01c9344e0788ad8993f327c5838b11089a2cd2377c7630dde1e820bcc07102f224b21b5c65106d5330e1018b288f9b197c41987cd10992e6e25c8c3101c90e8e3b480e50745116e5cd845b15e6114459a4ca594660f0a643c2d31d8d200654f8a6504062b9a1a0c80100420d043d64c318b4e15fa5fecd1316212f8654a8bbb966a080c57149a9a21226a25dcc62124421a0477e908c9193071483b88c89753080c54a479382f619543c9901e9737116c588410f821e3eaa5c9cde11039150e2ca84bf0a852dd605d81f896b71ff480c83c48e2f1c6c3cc8fcc80171c5c0054b5981261c1c1524afd82e62bf25a1c3ef223609ba595cb2b1686396c1ac8f1896870d941a78e5896573a647548e3e9603003c8c54afd87c6390a57dc6211e052b3634290909587259437b4ab58d9602cc55a4abf8ff2473255ac1ab21023e9c3884a8d900a06cc1e28a7da136277c0ff463d8c7a2d8a4ccc38f167e206a48ac68f1229157e2af8ae6929f010c6528689046906be0d78ed48e5f0ecc5b243bda2a606cc0ff83bd24323f7237bc7f9008e21722afca9f040a2832298c1a72166420a1d9cae7107607bc1d98a9f16c629f410388ef16a50ece5a783b316a11266214880e876707bc54f81a1151a20a422591db156a12645b38b4d041a1fcc7e788a9121e24443a688ff0cfa12bc1d98cb30962120411b80e105720c2224cc83b0cf6) (ReplayFast.packedGroup 6 0x1ec63d8800104a220bc24189ed04262914447d16702cd222e1098a4513da4752417c211151d1ec6109800110de1ec435e87f594960cf44fb86210b8a1efe0d3810303f2246c0ec8fff0392461444146bd90de1af23d8c6bd149627dc8ea833c8d7b084454a46838822106c5db45fb949627dc4b78b34872f06141cb4441888210ec51145df85660c220e7c1a900f6073a1cbc42f04620e5a1f7c42f0bf50dde30383ef22690c5e08a8dd08467084c525419f842629220b3c6212162020c07b8c53206e11e2021c1a70c421ff47438923233e41842e181671115009e0138c6d10d231ba000c0431db2010c0008213148d00061bb8233008e0ea40218bef079227cc20d817b062e264c32a8483246e2e8c4ab8c0d03aa177c3d887bf094a1d24626800103da067c0608c6b197a220c50d8967187e03844a38c5909ae162449e8fb480034634606812317de27bc4f8817b037222bc45888fb121622b41d58fcf15d208fc11c882f187e1a0c30f808f111e1a340008dbe833f010c1198047062e264c32a837708360ea45f783c902f630342ef8749189a1efc3d881d5231a48dc4ab8ba313e627bc4f885b903da030406580c5110603840828f8f18b22a8c294893f1282249c4798ff311fe20bc0cf83ab0bd21fd411e86bc9107069c48d81f903b23ffc0a946bd9106221a1bbc23300862f3a18bc37704260c5a1bbc04306ee3b64119804707510dde0218ed90466264c021923712ae103c60684a3231a2f3c63883771a8e45b218bc043148d08ce1098043148e08cc4c980431db206ac23986bd03fe29f408280e500cd08ce0218ed91326010c0d382330426291c5f78c71181a48dc0ea841117460c5c21789e516c647c4826441f93362932119c993008619542dc841f0426291c4f98c0d03aa20a44d18741189a33847c78c590a52247c4578935128e286c0b781e5208608cc61f4a1b8caa07b457480c1197a30fa4f2c655011a08ac85d8c2b054a0a740b78c3f147a054c06080dd03da275462646fb8d0a1bec86b431793e62e8c18b830f062a31ac5b18a470e820234115906119c2313415281c7187e316436c816f09ae16244fd495792ae2f6421e8b80934721d4520499b862e0c8450d4993808629824c8c055019d255e21b843516f11af640284730d7918be23a862f22a60394087485f97661cd47f646259c4636c4780430d88ea0c32271c86110be181427143a79c26395416f8e4c8087010c31283a6929f1dfc22c8b74929b07d43f448638cf20d0a312c62505d31fe424182e9216e1e648e54679802e069487046258c4a25a43ae880c8c4b27e44b443a784260e9c37b84830c4a11cc16c4625874e010c32a8625042219e43d78a6914e229dc3e0817b0bbd1f0653483c914e119e6108848305d242dc3b385c5032243045348a6714ca19e40bd830f1cb5189624182e9216e1d940728625132641221d3c3a71d3d1a8e25d8e8a874f010c3f583a70f82084435147eb88e6426c70b876501c90e9e02183a700861f063ea9049217119e653283d114e10e9e1d386790ff208445498a6714e229dc82b81d5105217c42fa87c10fb21f2c40b8981216e1fac3258dc703f2131436b47c1903643043e08a651b760f4419684d48fd742dc32388250ff21c0c41085f10caa16e453b89fd03aa367c3d087eb151216ac4c88667219e2a1a1d3c75d074d1f461088a928cf3120c04f82d88403279487241fb8d1e268a0e6c77501ca2d020d8cdc7216d010e0fd80430117084c522404383f606c424187d1066e022c591848305d218843fc81a7039a11cc80d8679078a405c1008267090610c431282e920361714798886302f639745808167032a46143bf80430589218e6858437176d073631084830caa084c5898a27144a05ec20d83c90bbe1ebc815408b8116120c19b408b8906171484284750c4a10c404582131626454c5138a250686266a045d085090610c43fc82e908ea218c2ff89f9034e18843378b030cf20f1435a8d3b04aa0bd4180905b12c63e6404581cd230a253c16248f187a20f245a6437782f61ef41bb47d183f606c433282130d8321d4524420188e6069c36889df04c2080403286450d811ad6190831d141907ee0fd81b1090625341748bcd0d6a2db412846b582f6302c208865518da081c3de8b2f247a456c5b08bed07ba177a349c471202d09461038b2e83f71a4c0d886210ff219bc24185c5129a0ba437b90b723821ad41288c3b08ee40f457d87c30f8e1f444848d27039a3f0c5628aeb07860c5c47881fb0b8638fa478c62123560a5c82d8d351a5a0d3c67345e18c8a07e22efc32f12ae448c47885e10bbe486a61dc48305d22db631f87d1247a18843fc882120c242f2128c1b10d2625342418625086221d45e8817b1cea2f446078ba50c4248f48ad91fb16ca094419782391dbe3654728494d83621fe44868b6d12992ad655a83c2977342a45d84b6d8c4227e45b64aeb840e2bca349c1b1094a081c91b8aeb0d262c445838aff07920cbc5caca6f1e312bae3fc890d129b081c15446938cde40f438a847124262bea19fc3b315d506c60d88483149d06c674f821106e620c485c90850752128c0d88a7114ee17140c88a6902f60cbc7318343068a06b40ec868f0d2646240fc41b18ff2084453b841106e6421485c8831136619542e287d50e92))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aae18a8b4887270e4c65746899a3a056220fc41f145d0fd632083f48c5311cc5464027804e2a6a303c7a51b0114ce1bf8d9489ab1fdc35540b98c7602e2021c809008513263af875b0eca039434c444588963ff220dc5370dd1100e3e991be87f31a9c65a43f58c6a1c921eec44516750dce1fa838d09910c760d388ca855311d403d406d80da375a06ac0d502a900061098043148e010c76c831d0002010c1548c62867b34948e7431d80862982174c7f3105623ec485890707621024174885285bf3fb465d42a993e609460d390d2831b23ec48583ab08060b7c70f411b897212ec717407b831a18a2021c251040e000424182a90c42010c19b8b291336046c03d847d063a2c1c3fe81ab1246420458583c503064864059431d840e266c57f811b166a2c44241831d066d01ee1038b1113362bfc20d811b166a16f44df8483066e188418e8b070ffa06ac8408b0b0fae463c90a900312d601ec573823508620f746af8607168613a42998bfe863b10ec241839907923fd4197847b094a066478e918f0d11046e4df848314460bb437b8afb08ed010e109821100860cf408d89ab0639046e19e884f0236069c33884831236463c38a84792106454c0ff86390c9603f46a98020867b266c2de86710c42084c1b98a4b13561fe43f58e450eb20cf43b2875f10c50dce08d81a70ce21884241891b231e1c5434481c913f20cf61768bf8839311e44fb89e68237084c0e489ab02360c764349215033d07261fc81d91115046e4cd8683013e069c3108a4b13ee2f4c60889e7206e48f48b381031c86075421985870b5a169c5d7811b17e631446218c5d0392054c197865909ae05bc06081ed115e23ec485893d0756100c4ca82e9846e0a9c6c640438c42120c4f48a430086475491e8beb17962d7c3df8b9f087a08e41748c0908f20cbc8f68ee0855309441088001151626cc1548211067a18644d9902b05db1fe43eb87db0f92260472242a9a42a2a4a128c001040e084c108837305da081c18e8251055221bc59a42a9840e0c7421682a8863b0c7426a81a7123621bc4f6896a89ab084c4378a44863b069c109831d13ee434c525431d885a135418e4689933618841a288230d1a3654344808f1b3a29ca26ac1a7123627e44b5431d8426286a176cc611652290c02182ed10de319a176c9e923aa2f2c20d923d16be0c7408d8beb034e48dc6048b9f03aa10d4197823909aa0eac414890118ca239485c91f10e9a0bb407081f903b20d0c766437384222a2c4178211124e084421683729447011c7dc43df87be2ec23acc7f91c8a1d6452c4a1b949221d452247598fae1d624f8c79f02b527be07285a71a3d1f5e30c87d71f81266e3ed9019133527964e090c09347319c4348c648fa31f445194321864234124cdc7db03122d148ef8fe5228a206a4c9cdbb039925be0388c00923f174c576404393d2010c54547158e2a25aa39ecbed174208e45b045fb8afe0392216c6190fa640aa207c7fd08c10d8630585890859007e33390ce8003007c76c801f06c22f3c2fd8c0d10d231c441581d502f627cc334840f000219542dc84830426298452389250e7a31344b7891f0a52338462c496f915e251c50d48f1966e2bb2447c20516610d861b0801f082230321b0c01f0002120c1b084a3094a1fd62178f248bf7007c0008c7288df3cc4045c4a11eb9007e3fa846f0bf6007c0458001040e23c44478afb0f8e188491089bf1bcd23c64348b32911f120c23d832515fe2c44583817b065e129478e8d951cbd1fd6103801f0bf6022c3fa8e75137e41123fac86908df081c000801f1669117668f8de0888337848eb42338ff61fdc54e41678d66435a00fc08b000217ec1198213003d046e4788b4f07ba2ec200fc01f02ce046c0d386210ce2171422e84410e7a1ff457d891921921ebc86c865514421a0c51d8a35141a05ec30584bf07ba448c6b2832d127d1106241844114de11e45848a2514420f247a2445d803e046c0d386210ce211743fe846f15f624641e083c51466361c3e8d05b022a3e6222ecb09144a28841e484a51729007e08d85c50906007a0b3c11b08ba1f4200fc1a70c42072c8588083032a007c0b3445d8fea046e310903f023618843ea8c1f111626ac80a42338bf6000411982130b8a120c22e89f51492059e021816688bb117443487d18b8a27dc5d38a4b008625ba22ec869090627dc4478a4a8237069c4a581850c4242c460f848308f207fc22e8055023604144d5802082371f4408d4233846617ec43489f523aa067a445c6212162069c081891b0ec63ffa119c0010bf627dc8ea82328fa303948ea46bd97e62d9c11c8ba68bf7022c39f85fa8aaf18742ab45fb800217ea222c44508762dfa2fdc2110fa20cf64348a94811717ec000833d0d7a09444f685c51116010c045488b91162f3420d8c6f17da0f2460581d510560cbc10984d5148a48f45b0488b911609423d8cd350c463b3a35ec33d105d17ee19e87b117410cf600085fb10de0cf22fdc5fb0d7a1ec4000886f12ae17144fb896f008608ca4b7cc1117a619c4310848308f22fcc19782132106454c5258645068648f431191eb16cd255e4378ba68087069c338862112de010c0ec91128bf71af431080010426081c60f886f0bf525063fe91a4927f0ddc1e146bd80021af2493c86f1529) (ReplayFast.packedGroup 6 0x4a471a443988722c5a4f3ca2b183a304c2cb90f6937f19c483149ab93ee27d443489da932b1294515498189e240f447c42cf859e0ff2417c82f145525d670582751bed25c64b88e1d059238624b8c2cd190d25166cc82cd1b6d04e60a381391c1104be0978dd7026a366247cc29f0da2435a278c4f105490b3e47c830f059d23e6515831116a50df601d837c8faf308c3eb8c6a90c723e460b44a390c63c942518ad292570b3c5a946439116009a2fbc5f70c86216a41cc8391b8e458c129824f08ed11160d08444892b12545d5492788e2324a489c5f10be6242e36b90f0920f36ac56948f998a221a462742d585aa3be41698e3a91cb453456f48d5816e0bdc02e48c19df63bcc2e38e5091630dbc492410d9b26050408648638962218a457c5f10b09224e82f8a468117124404548918d02378441085f10dad222e40d90b70ff220dc596487981320274310897490c71294569428d851a09cc77b485984e2373a144c2891dcd10965d384251749214e63590cd18d90b3e1678b62905f29244398a46900f3d947848f8d1c591fd63fa8dd905123d8a3fac28d0516373a289c1430a250b3e4398b64809b013416782cd1c751f7679b82851e490b5616a82db1c311f0642d87bf8da609923ddc4b91c5d04be0a3812f1c6d1e7671a8e231c7638cc10b8fd9112119de310871719821fe433b472980aa1ca23acc5170eb11d6e17f83ac8eb31e74392473d8f3e48c207ac2ab1182085a051c0a31b06014c07a4729829e0262211c0a508451c96362829b20b11ba635890a48d7b120c187831a8d6b2f745c5823916a50f7e3e083d307bd1a6e6748b5318460c4c5c5468d982e1a0e60e84bf18250c86341832118460c7c5a94683948a1ad451544e388ea1d9c271443d806e325a21bc6390c6e11d43414435887a10dc5538435154910f65648aa908922aea21bc437087a2ae2341d0a310b9195639489448c1330445f98449174d151e5438d7b150902f639080bd1fd20ad2298c6211d0514363fc8a151a99124e25882d8836b124c0da44f1806e2f6a249c2030a1910461018b3484ff09fc1bb43ef96de224a1f4c0c11a910f860a5829c87bb081452443bd840a2cca1cbc205148d0e4e1028a248693037468c433b88ca0ef2123c3e3079a2d3a108c4650ce214c2000c211000108be4038a82842702cc0aa420784560a820e4c22b085e0e4a0cfc22f0df5035629785a122aa0352021cdc31e6a13c47994001840e067c02180010e7e07220edc42f011a2e0c1f78397195e0fcc0c082b30a8d072643b8b2e833f010c000820710e62cca021c00110da010a0c6c0e5020a1d8c44c406783020cec7d6404380ce1c940008873008648dc2ff80e5033e2bd440180fd8ffe3e4a021c0430906020605580798e7e249203bc719009e1b0c170824711aa1d5a033c725042601dc03c915b220e069c0008043090627dc6088a4b1886019c20881d51236023485d8bd312d605bc1f08c670caa23e480f87bb043e254415288b50db207b480080c10bca24946a487410b0e076c628407980ee18a403b800112262d9c1098a4b13ee069c0008ce118ba01e482987412006319c62886e907aa310a03cc9f70426292c6708c5d182207542088b6700022f4c03c8c670e82195480f817b18a225441ea88b51ad6310a03cc9f704a101de10981a70086072403c818d082207541a4808100ee02346ef90bb185618240b780fd03461954000804304562ed4663869b02a6030406e81ed116222b42e58a75188212fc62740fda1760604046895d1a42069c48d875d00422c9c07e864b02b208ac152879d10b502060c680790102000420883e910e60f74217887723e21cf477343dd90ee31b2040c349031a01e400083390eba0fa4208831d0e8212943fa800110e61ba40d3891b16ca31946278c5b07aa310482185ad0e7606140c0903301010f5630686e3097e1624495434984260004439819f0e7e21dc522418d80f2084c0d3800100862f5c51387f107aa063403b822b011a42ec6158c09054a05bc32a86d920021ebc3da8c0f0e7e1a6a0c6c07916fe2f5c5a88239061e0004439849d181e10bc8f88ed080f30004021848307ba1af403c8b770d522dcc47b87dd173d01e635e83dd000221dc43984a500f2023424981a7123607543ad868300860d245f68b3d179a23dc19781a30c36463c5b588790d1a00840b780fd02a6063406080dd115e312c32c81ec8693000443983490e7e2f421a4c6bd07ba000443983490e7e2fc21a4c00111ee1f7439f8c6480f3069c48d80010eb6010c80183490eba01e43df8b7686932d846368c3d0e7a1c448f8834880f3069c2419003123600043ad86830eba0ce4792843123e23b3c5dc8759169e2f945f4896b0dc62fac3a087bb00f22f9a3acc00104721d623f5c671097212ec0728b7d020a161442c81fe8fbb1d74128475991ee25ac5af46bd87ba00043ad8213144a28844d58b090eb223dc5218877094a29144b887dd0a663c621eec00110ee21cc605873f181d0726000848313ee2fcc60883dd149611e420881c901ee454c633800d11ee21cc5e98c751c8210bc35e91ed1de11a6e217869a8faf21dc4398c6c8f7f2dcc4b588f7173d1d6e1f083d517611d664398a488e4b000443b87250e7e2a3a392c00110e62a4a38ac0dd1a611ba632a86591891)) (q (ReplayFast.packedGroup 6 0x3ea44188bb30c02037c39987431f6e372c8cc81f50231037e02d82c518ce0c3c06f917b0541037e353815d00b61f5c5d982c518ce02b439a918301bd052667586010be635c20a3cfed1215016e258805a80ef3c0479c80771b850346235830680b70574162830f028e1c0c85b86fd0f420a842a9803701a2016c84c84dd18bd016e32387f90bee19bc08d86d700b618741df405b812e16c402d858481a300dc184809f01a202b484c84dd0231051e3a08149058a0c3c39f83fd105e25c48bd82e105420b8c3cf8147161105261a7830e828b05240a244959fda15a21a7c2c50612312414e4053a28a1cf4029849517410576258815c844f12541a7415d82ba089a352c4a5169105760ae85118e92009a259cd1f229d12563c487951e710d3e79a878b1f05089e0ae830f058a319c0568a4082bb12c4187873f01561c0c14f40a7892a2e745d340538a223bd475c8f111f0638dc7bd8f610d861c6450f8053014e12cc01a86a5119e089c49c887b06960d3c3d1815d068e3d4258ad0fb17591c7e38f8b148daf1fe42fa8603235e1b5c6e34c878aa61432187c4b1061d31be357910e98d72a541078ae298d3292c522886714911b1e34086c6861f2cdc162830f18ce09b40a58c5298cf25c4184850298ab015406889710a05314e190826b84d63b42187c30f166d2de66ac8fed16f10c3e629826d050a1e7c68f830f0e7e31546be897098c341b45d9430f850a1e7c68f8c530e7e3154170830f062228aa170ced11e020b8479c4c55888644941fe4c5398a62cda39ccf350e723bd2629c2c504da0c24624c74122f5217e3a2885e98771a04844450397421aa428190b912af255c5c5406580ca0912312c6cb04910136026862498671b2c3698b6f0cea13c2463cba1118e291418886248feb1b4c6b0428f8fea3cdc792828f1b85308615682828fbb2e844638a4506221f7474d4b2d85fe12b24a2c27f1c3634ea014cdc31c463c947998f37102200a2098c9451b8504be09781311b85019636580a900ca2cb2385c6cb0152091403280630d4e1c2a428d03d16450bae17588509813420416c4bf9807601641be8d0901312fae8e4882097b320148f84bcb85122bea5d7c925175b3ea43eb4baba07a2dbc1324b9f94562e560008a008eff011c42d45698de2216a05dc64d01761dfa096c12d0ad12e364b88aac970700045154137826e370a289c0ab0ece0ff2169c2d31c6d04c60988f34825b144c0968e22955b2ab40008b8c9407280c0008a2c92e325c48ff4b81807630ca5bec80f125504de09b8dfc96db12b4233846d0e5d02860508b6d16c52de64958bb31ab12dd62588b3696db21945b3450b84ea09c47b14289902a205c144426b84d63a6a144c50b10f109de13b828884f709ec13a82731bb12d7e5af8e5c96d33bdc1458ee685133b441448dae96bf07946fe48599c02357488d81c503ca39aa13bc8591b8609dc792485984e621625a4c149145509ae13582691e492bae5758deb025a364a58bcb171741271e31689c68e5300ec3ac85170b6a02643948c2090a321445d64b4583ee0b625a1c1f905b121d6569887515c12ca66fb8daf02763bd24fcc66f007627e443c4aa196aa00045504b139846000456e490588ea0cda435cb2916c11f5e58987d690a721ac4294781800229fc1078a2a8a47187429189050f012d065c58b3b80022aaa59bca9f00022d4a596c0630e15140e2818b8a96532d4c43a8b64964f2dbc591c8210c3a027258dca9310ce2a52435c86b18e6219c638486b90d621c463a4b17974621c45d24b139446309443a8c70944721dc5114b099dea3c441708f8284db09b49048ee684db2c2413691bd1d592c266d2826b1b9d2c0602f80ce95770a1c87d892a8b2320bc266c4cd0b22316462d8873183113362668c1285cf2aec60942e39b6e0b8c6ed428585ce0a147b1826b1d75133661f88731881132e26684cb001a1a141304aed9f0a3e3471c4aa7954e376a13ccf7d1de609e47af48699bd6386471c869f1c290a1e5b28b5310d22d9a142d1a105cd0a0e1418ebb1b4a0a3c7564283850e0a0c1428dd8850f3d8c1438dce95d7049c09b8d98934700ec6d9805923924882499c9a318391ade3fc90b710363f1c36b86b68d7f3af470a82eb1d691a7e35f869f0dca24cc7c54ac98caa42da562d22104c92aee620886918852ae666682650c8e1b4c42d4aa79b6e3e346cc44439716110c5d242e385c236ba16ecaa705c63be416e8f14954f3c347bc82e11de121862fb866f192621842f98622954b1cac2d18c5e85cf3bdc74682851dcd0b8e17382e31d8d2a8e34184bf13450d7e1af8c4c95370be403d4a8d9e6e3c94254827905fe3b42541c76b134a43924c0c98121ce23e20a2c1451b8504c60988e2294fb37f453ac1271c4529ce0a882a090db2b4c56f886d15c529863ba80e505f243d2520ca4101bd296600a800f013529363e4845e821b04e40864a41806e0a7251ecad315be21cc57049c189622492392c09304111af636286cd10411aae35586bd06360c4451646ab941e1aac5aa46ad80761ab440d89c118651ab601d86ad0e4a14644e0902a946b3c441648ef4945f19bc14e9103036e3f7a165cf0905963d7221fc491087e2c6a511c871184d2876258802694372da440d49f98ff224624fbcf7d1c6a287477949e99c0e) (ReplayFast.packedGroup 6 0x14c35982c10e7e0adc3a080ab12e2218c6f0844307460c3435c891905ce028c5518e3489471e6414f441b9f320b62051c93305ce2a8c20d8f331c0e3bcc7be89e901450c3630c87c9103104ee25c84bb0bf5014e01e8799053e014a09ac1351bd5014e01e8799094500f62588053056e04ec0298569162a32c409d856900a61c8408d803d05aa1f5c85b8837229d0b5608d885e807b046c2b4813b0bee19bc02987210dae21ac3eb82851eda09b43fc90b70d4e1bcc31b86471b8e0aec3648585007a011c186850305aa09aa186c11b05660c3416c8c1f1ffd00f643c803d0b6a156a36bc569027642e4361c8b1094515a609d80530ad21cec17b45698ad2014c09d872102360a7c35384948ad31cec09d805305ee046c39f82bb0e8215a48928913217d15a6495828504da15a43cf91450e72362c29e835e85ef1cfc2be8a9715920bdc87d457d996245fa095ce2302563cd2200c08d05b104ee258813a869f273c547413b82760a341a780530e42249401389ed080104d66fe81351c111006637840089bb2914515886f14950d3e02982b70af904de09b84dd069d005600a91008afb04ec14f857c8c830a147688e9b0d3e3cda2c8c13d14e915f639f813b050a12c414344a3850a2cda200c891103504ee02982b702750b864338bd2827712c409d42779d36108c7118f33005a085c44a907e828305040948e3682770b8435380530e42020409d80270e9215f420087070dea15d42d7814f04ed10062be82e10276009c3a4914500a60aec04086a7166e10046c585690b22145c2d7814f0e1a1fec36485850c6a1904323884d102e40b48db8ded09451ade252904e8b23089c39c853d189515f6170813b004e1d2439e8575844e2c4a09dc08105c2014c3cf813b0e721cfc15d8741228a218c6c5853d0ad337f46fb82691be50b8625882e089cb1a5c4d242e184da0a7459b413b8e062cda09cc2e102763cd409c8dd6827704ec0a08dc289bb04f409b42e19bfa04e46c9428d851a0b8216ecdfd1bee09c47004277823620d43408de1109a207431a88ae80ef1fdc4e38de080a712c403b80530d660b7413b803b09ba319c0138c550ff242dc2b086370c8e0b042a6829b167e13940a78d1f0ab61bcc8d88eab013515363fc85310456222a298c03b17d5139685b803b053602643948d1f241d1376029827700ee137427289ef224a1ada272d0b70c8e1fe42fb803b13f20a6c37e86b7157e42643dd44dd80a609dc01d82dd00ee26ac26e805509ca053c3d087030e021bb459f809b153a08cc285c7cb2119139602a89ab00760d8c27082331232432484c44e180764724119882086c71c0c380809884ef014c16e83630d6601dc01390b70e3a09dc086886b0456011a13bc027106e09dc37a845d934a150213bc27710d50d8e16e807700a60d8c08682a308b913764b88309088512ce3c0890688bb0a1c54f800113861ada1b1c2dd00ee014c35987030f3e1bb468f81b104ee0a1a16ec07700a61acc16e873f10361f1c39a88910d22269213dc03b2072326a086c27b021a3b4216ec0772172014c39f8c670e920d8c14d870708ba12cc2d78107020a140c16e8c0908fd12ce02980770e7e0d8c14d870708ba0b040ad445d8e920b042db80d1044e29121b1c73500a61cfc63380770d6611741b1803b18aa2cfc0a791c90faa347c5c9445d8e6a1d2439f8c6700ee014c359836300762cfc64b873d08ba2432211cf330a7a3cd21dfc7c51c0d0d8e13b8b36861f0004118c86f15c501de258823100ee0b8e3eb8b3d10bd0b8679c87851e6d0a363c587911f09043613d810c846301dc4e041479c1a37ec7c68dea821b0a346d740ff8a162da2068c10d1b8637f409d8f3480ef12c402986b300b603fc03b89ef04561cc47f6877e80ef034407f805b109e014c160873f152e20bc03b87a10d661d043988fed028e216c2ba8dc709c216c203bc2670f060a6c3cf810d00ee2ca2068c05b0236034207fc05b00a61acc39f8a9706f603441b187410e623fb442d8647106e28f40008c1701fe0ff4118814f0f420c3c58486f901bd08c6029805b0e7e03fc1fe82e112560d8c17183bf051903fe029805b0e7e1acc160892b152e03441b187311fda216c51e8001008e08c46e381230cde1e0c16380ff22c212cc0a787a10dde026c0d2818116be0ca442c88e704e230e477c8ec7084637da259c3630e7e24ac4d383bf858227c21b1c6b30e7e2a5c1bd892b058220bc3a087311fda216c3238837147a000460b80c91bfa25d43cf86f91c120c3c2c8434f8286364a187c57d06c61394878415d945600044364053861e0b14029815d077e12c41a743bf8e0629cc3d0415d8962014c162830f02ba0d3e1f08c6682bb014c162830f13de016c068814d0296392c08cc7a113de1cc424a40df9826162460c40d192e20c2463083fc80b71cfc05540538962057402990b7106e1c7485c805b058a0c3c63380d10aa612ca068c7f91d0614c42b0861d225a392a029c05b02ba0b1406f80d100a615342a9811912e20b74056846d211d046616285531a3e2c5c5d987330e863fb2029c15d01be034402d82c500a62c5c4b882dd015a11b47df405382ba037c06890c300a6045c42f405382ba037c068805b061e25c450b812d053e25c4133805281bf016c0ae85f70cde0b1463387d7015a))) (q (q (ReplayFast.packedGroup 6 0x1f6091806104ce00f438d880902d201f416284d10ef61b14150823501221d2422c86bb21c601d418a886907063bdc6fb8c351de9134603e82c502d200bc01e871b0ede116409d843f8d02388453d857e80fb05a40178061007a10fc0ab87490e361dec3629017106219bc0ad807d217e206c2f6884712fe3ec40fa8120887f05a403084b1005e00f438d876f087e040607d810502021dbc359901710621c6c11684e50d02349c1a08476887f04ec0aa86810536206a0b4c061007a1c6c0b4843f0ef61b14246c2a101221d242d7443f82d20184258802f007a1dbc2b8857702a60234162802f007a0a7c80b85bf064e18e44239019168505a60178061007a1c6c0b4877b0d8a1d2415941698d6600bc3fc84b1007a1c6c3b785a11fc615dc11582b71b7a25c411691b513961a042918b3b170a2dc45c38b89155212fc0bd8a391ce50186258802f007a1dd43b88169087e11743a485b300c203fc181805288bb29145158877148d10fe01e802f0eea03943b88831087e117407e885c88bb0c0c0ab443f807a00bc3b887750e3610fc16282f9075a1d0c4ad8e4a887f00f401787750ee2014c181874912bd10e653f83db17b90b4e0008ade82d300f4017877501ca1dc441884b10cde1c6c84287f9202e0c0c17c8471058a1acc0e68c3b0d02170426a866104560d0c0b482d302ae0cda169c5af0a0e12ea13bc71b0d8a21f43bd857b0815029614f829d0d8a33ba03ac2771bf9013e3ca82d31de9009601787f9007a0fe421c8a4d1da23c046e18dfd1e6a311c0528025009e010c03a44398f2a28d21dfc48d11820b247878e570b8e3c5a193c66f10ae02ea159cabf0b5d08be637874a812b1fe45874061858a0bec07f40538e361acc1d6402f80a612c401382b308720254030803d0e3631bc151829f1036033c0468091108e1f4c3e38c47056e0aac3a486cd104217d422e82351896108c017877d174213444b8402f8246099c1638327077e239c474867f005e0c0c081822f014610fc5f6402f93ee14f40178e3688bb014c258802705660184151829f012a206c3a4803d0e36211c63787c7055610e415b8091029e16bc4b887730aad0ace25882b2883705a41a142b38a42014c01e871708721c6c3628777020e018404a86a70ad2023414d82c505f2117415986970836457a2b4c52100a600f421c871b0d8a335c3bb452180a6009c01e871708721c6c3628777020e0254030852102a20aec18285690c02205471091188ad302540298027007a1c6c362871708721ddc083830502761a9c61d86810c6a20742f891188a430b0414e4439812a0184029803d0e36148438b87790d9a10e4151854f853e20848e5803b0c3a426221cc03d0a421c5c0308053053e10e401e85210e2e018404a829f00a61c6c3bc86cd0cea153c15b874912e216dc07f82351431153e01e85210e2e033c0304521896202540308053007a1c6c01384dd0ad20bec2e182c50d66148402a803b0536206c42387c705561b3441091cb14f1148638d80d10aee45043bb85b50a9e1b1430e85208b8715a402980270e9245ec160829d00c115a602984dd004e025401e871b0ad22bac07f87450e921cf450a85b30ee61394823456980a6009c04a8061007a1c6c63780cf0d8a1c1c3a482c10b6e0a7409d91dd0c42156e3408b928557009c4d28c3a8283210c343409580a62702030c4b100c20504029803d004e2cdc2ad82ab05821acc013871b0e2e1b143bb8107022615dc26e8139167e00ec04a890d0fee26946f0455b966e1c6c14287170d8a1ddc0838c5280c301845ba44b98fa6121211ac4b90f2a1e3c79b4061846a0504029803d050a1acc04282b712e2156c81c8061014d156e81c80268aaf255c5564523906a1eb47c944bb81ca16bc6f08b0e89733cd43c88f80846b08d40a08053007a1c6c35387170d8a21f43bb8de30b4a2bc43a5813b088718d461d4439856e25c4053407780ee20643e389c70d0108d62588234874704b450642358282014c0138b37046a0a14155c6b32072021211ac05309ba00f411a82c115d61d6407f4235807a1c6c02986c50eee21f47d18b3704da1cf439c8b130f2a09aa0a0c03d13a6014c31e82850d66214c0428fd1124904d675d82171ef904ae6f982171c0d00be017907f0a7a3c441558ef481ff04d40a0812a819f0b0414f40b78c8237f2042c285021a00ec11a406181fe2a32029c4b1007a1e6c3cc805307461cfc39d8741015626ac22188630872015403082c1056e1384119891910424714173861908462a8c77982c91e1d0186029803d074610e402a873f015620243a08863017226ac39d879b0f321e0c38d8285050e312416280b70466033c042809122be018487182e70b860c545518619061a26fc3b08698862b381c7798eb70d3e3df2067c05510c6110c4d580ab019e46cc34c830d1ada108c4ca83150aae279a21cc73f0e82218c055879b0f321c6c0868523050e0a841608dbd01a2108c0ad89948747014c070803d0f361e64181876901ca1cfc39d87410156218c25c806900aa12ec01d82c109c20e8c119830d2192208448c881b1fc224cc2fa82e721320e1405183610782040c19284388977014c25c803d0e820bec8bd82c489731cfc01e8799021a0a8c1434423884637f2051cf771c0a14f47ba4053807a1e6c3cc871b0276) (ReplayFast.packedGroup 6 0x94258803d0e36018403b88b1166e0a1408686b3007602147eb8749056e1ae405b80752282015464b80990c3e1b3c28d40b788ba03fc4b885b30eea1aa203bc061004a12c4017803d202e1d2403b80b9228201d43fc8809014a08d435580b7019e015429840cf8272043450740a580ea1fe438d86c510fa32443bd861d0af641a4213840b11aa07dc1628b970d5901de01e802f0e92405c3fc806100ee1a1435986af235e0b1471085f1142a0be46a140778e92018425880a500ee03fc11a8a0280ef00bc3fc8025007a1c6c2d98a150ede01dc40c87d50109029601e802f004a1fe403084b10e361b1443e80a502761a04710833715ea422c3bd40a5807a00bc012874900c212c42d9873d0eea2bac50b8971056e09b454f8001141501860178831004a12c401e8061019e22c459b8235050a1acc0428fd70e921ae405280750d36108c62540cf80c200f401784b1004a029403a80cf046a1fe4404814900aa14c414280b7094a2d520a4c06102b5033e80b871b0d8a21f43bd861d020a056c04380cf08b23dba067d03f08ed02960ab8061804a12c4017803d00c222c459b8285021a053c3a482b712e21aa43ba830508ea16bc04782d880c300bc01e871b0e92018403a85770ef602942d74061807a00bc0128061056600f4017802500c21c6c3a280cf0ede16940a981490e8a00bc80b8025007a1c6c15b828500ee188452c8cc8829300bc012803d0e360b144b889cb0d59033e3ba81cd0f8e12ea030c4c710f9009601280cf005e018425887d7004a0524643807d007a1c6c35386c50e0e0aec117829b0a3a141c5fa800105f721d456e429b8eea0c0c1d6422f8d4e12c43eb802f027625c487a89050a39052601284b100c200f438d80dd045e1f5a05dc71b01ba3db2052c6c5157d01f652286c11455013e22c82c4804b01f41df803d005e013c03a84b100c21f5c38d86a70d8a1dec541869721ea009447682c4804b029401e80610e363db429b84b10fae1c1c017804f00ea147403e8267056e0a6c09c80251489029601784b1007a1b1438d804f00ea1dec08280a508020a72052c29b19ad01d63ba807480fb013c01784b100c21f5c01e871b0aee039403a877b0d1e1b148ab8a1a80eb1dc418182fb00a60b12027c07d01fe00bc25880610fae1fe4133803d0e360524522823507f21b147b680a50a3a1dec4b8804f0a5e0adc03a85550175029601e806100fa12c407f8149148a08d4017813b0d4e1f5c3838c910d8a0fe43fc866f0eea029453082a9058a32741168a4d041218840e386790329052603e8156814b1a9c14d8a61058901f603e802f00c212c43eb850d0a9215443fc803d0e361d1c052851d12e202ec07a85b50ef6187435e40f58ede2a0a05dc5c1106e0c9c42e40a580fa00bc03084b10fae1fe401e8775014a0c142da84752356082203ec4b100c21f5c017803d0e36054c046807d0e8e15442d0854901ca02ec28e877b12e21a3c8ab82d90dee0c9c2fc894e8177023401782a905b101f60a98091096201843eb802f007a1c6c3a58c8f1d0616bc34586b322ae17b430c87750ae20b1433780470cc602ea030c03d00c201f436280ce81a3052c62f407d8e9201f2052c77501ca2a6a03ec061058201f406882bb014a08d4150917b09622e32052c03d0e3603443bd8061014a12c4160807d01ea15ec0a486a908ba45ec15d81450a0d0526017866f007a1c1c14e8037213219dc69d86a51ae503d603080d10576029401e871b096200bc160807d027625c435487f90e0e0a748ee868121190346052806105820344150917b00c20aec258802f120a0c12068c03d005e1dd405284b110620184160807d05760344181901702922172068c267060a11d4068870708ba1c9409740d1a3ca28c477a8f7b1d7238dc07a8f10814b029403082bb09620b045a083e112e1029601e80610582029401e802f00fa12c48429017060610040ac407d80c200bc01e8553058201f4362876f09de0a8203ec0610aa612c4017803d0e3601f42d991410b6e1dd415d89710d52272c3fc8a150e0e46bc823407d80c20b040a8829c80c312c401e807d0706034416280610d8a08d422c84d080c30344162803d08b200f438d80610ef600bc1c1807d096204ec07f843f08b903461c18061096200f438d80d10b7d134607f8a0281a30e0c03e84b101a2117409c829b0ad1034615b803d005e1dbc1c1807d00c213442bd857901a20e0c1dfc23509622c4a068c03d0e36018403e83830d660adc268802f202e1fe4115829b1922109c27280d108061a04521908d142e06441df44d181fe107e4b88a16870701f4030802f106212c4337803d07060b143a485b3228216dc3b7857109a21174575873d083e21346e080bc883f117442385911bfa383c20f44d1a02e1c1c04a88471b820c9a1c1c07d00c212c4017803d0e361d2415b85b3228216dc3b789710d52272c3838681012901f601e838300fa02921c1c38300c212c401e871b09a216fe3bd86c50ad308d45894521987a312c2c48c568a0f28d479a44d180c212c403e86a907061234082840102b5123615b89708707018401e871b07061dec362848d007a1c6c03083830ef61b14258807d0d520adc4b8814f05450e0e03084b100fa1aa4017803d0ede15dc2d2897119d60adc14f431583fe0b620b4cb3d1f25)) (q (ReplayFast.packedGroup 6 0xa419588eb11ce22044468c39028e2a9c02580850d3a13d463f81251c7502167bf91c71e1d012e5768f12808300743cc804b054a0234020876711f20b942494041803a1e6c3cc80250da21c6c3b180b91d0a02dc25880ab13ca43046378de11f8e20848e58041243e1e9c3e48c310ba617d41528649010a457a016c02d228502e600e879b0f32009438d8763058e093417a82ff095202dc2898c6f1bc220848e585f500820a94162803712c60b6205bc73f0039012e00e80250f36010614a8158803b012c00e811b0082009405b84b1162a1f5c28e90b718de0294026871d0d962dbc15b8627056a206c4458391001e006c3ed818e816f093c052880f0fad029663781b08097010416a801d8082009400e804a80ef2cb4012404b8da21c6c02587d718de46ec06e804f0ef6168429781550afe0a647e3404f8da21dd43ad404b8da21c6c25482ff08ce1dec44280170032016406a874b1eda059a01ec0191109007638d80250da2010405288310cde007459e803d0e8a0adc0b48fed0b82217403b8847017900f602088310e361d1489d80410962029400e86a9004a1b4409181690f9a00f416084850f1a01dc02582e505b202348838bb480972e6c3688267110a23e4025805919d613ac02740778e361b443bd8e211b762bc41da8ceb11f100f601e82c4803b010405280250da21c6c80b8c6f00ee189c030801d056901de637871b004a1b4402080a50ef63f8c41d80770d2e12dc09d89cb0c5a16843c6820113d612fc4f0407798de1c6c01286d1008212c43fc8831036e1a0461d908d00ed029601286d101331c6c3ba82ff0e8a0eb2027c0d70261010650e80250082226402e804f057601d602684b10a05013e0128041113201742588557009a0adc3a48721124a099c04c86bf009e1a3c3658f3f051a024487180750f39026639087450c4e01841298478810b06440b6407580ea3ce41758f3080eb0b6c16b8f7880c33784340852280bb1c6c368836d122a1a62020c025049e092c02082bb00ba046c18584b1124a009c39a87450d0230ec80c8639093d01760208025049e1c6c17f84ad124a009c3a284e501b21d140698025049e09345bd8681106a3e4c7cc901909aa0fcc3f082d8808300941278041058a1c8417a82f1023612a44928027009f00bc14c81528083009401ec29502a500be340881a804b00bc01e80250eca1d9c027807501a21e6c3cc804100c2017414282bb168e141c0a28a0c80eb00f4012879900ba0a140178767009e0aec4b88b47004a00f4251805d8582013e020802f007a00943b28767009e01741628991007a00943cc805d050a1e6c07f829f010901760278041004a00bc01e879b0e4e1d943b3871b0d6613247f6837b0b82017408e846d00ea27e439f882f059e37f409f8f3480eb00f4012802f0eca01043b3879b0e4e1acc1bd805d009e1adc38d8fed0f32153c08e846d08b21cfc3a080750a26305c28380958b1a306202ec03d004a1e6c07f802f00821d9c02e404f804a00f43cd87990272043402782a1010b0104506404f807a00943cd802f0082013c09c80758f361c9c359837b0ece1d9408e81f508da13242e0871b1fda1d7c6e387990cde1cfc3a0882f061a1fa2027c03d004a1e64086879b027201040178767009e1234504405d856e107a027c03d00c20092020c02f007a00943b3879900ba01d402082c10576052c1428084808300f4020804f09620094359805d00ea1d0439f802f007a1e6c39387990082015427082b70a26141c495835f06f61c6c7f6875f0eca19bc35b82dd01be14f404782790d7214145a2891c80eb017401e80250f32043459b802f007a009402e8799021a1e945b6405d807a0094017876700ba0aec030814b12e212c435b8b8a80c31e64151405d807a0104027804109620174048803d004a1adc01787650f361cfc3a082b700c2144c60b80df0a0d018601e80250f321acc3a0873f005e13242e0879b0e4e0dec3af8dc70e363fb433790bf21820c342fa8385078625346a7405d804a00f43cd815a8083009401e879b02ad0096030804100ba0094258886b00ea0b046294075807a009443e871b00823db436286a70962017403e87d7005e025403a877b0aee2a0c2978697014a43d204ac0ff0a2e2baa02ec05d00c300bc25880410fae1fe4012886b007a1c6c142810d056e14c400c805512e214743b886ac80bb00f4012887d0e3601047b685a9096202ec362802f0fae01743bd84df105a1a9c05b85a902b5017636286a70e361dd403a8a6101ca055435682c480830094258806105821b0c0128061058200f4020805d050a025404c82af046a2d8202ec041005e12c40128061202e1fe401e871b0d8a21f430e80b90ef6033c056805d192241a2067c2bb058202644b8831b04d502e601784b10082421419b40418962009403082c100820a1404a8099029a02e204ac4b1004a0184160802f050a20c401e871b0eea1dc40728681109a02542ac85af017308d45504099857602164b88b46808300bc258802500c2405c418803d0d4e026405c814b060609dc2428041010902e601e84b1004a018404c813b10fa1b14353871b01721dec2218af08173018401e86c50d4e009416084b1005e421459b826d016f242416c4099858205441368b36810b368491d40778c722d0a030c02f1062) (ReplayFast.packedGroup 6 0x46c007892510be1f5a007c11b004a0a6435386cb001a1c1c0d884dd001e2baa00ec4b1004a0a6435386cb001a1c6c02784e5124a009c26e855b187604bc3308a14801f234c097400d803a0034160800f009600b415d804d00ba1e840a88283168d017600e802d004a003c3cf86cb00b900b6025800f0ec6007400682c1005a018c3d081510506014c6308b7c80c7003c012879f00c633f403a4063805a003c031805a805b012c0078763003a0034160802d18c2138c67e8cbf224a1e840a8828307662a7c0008b56805b012c007801d001a0b0401687a102a20a0c03b873f050d0106020881a80ef007400682c1001e012c3d0815105061e9487f84a70e5d00b6025800f0ec6007400682c1004a1c0439f8063050e01dc12a802d057600dc185809b0772248c57d8405010a0b9c3a080d310c625ac55140859ebe3ccc13e8eb680ef1e7c03ac21b02b1018e01290ff043600b4007404b801e007401286d10f36012c02ec0b302b1014e6ac87a50141012e0078025058e0bfc0258053095a144a029c73f001d012e012800f0ece1e6400e800d0582012c03b8287050601640119167207a0b62025c02505fe003c3cc86d10e361d8c39b87a5208e30ec2fa86210c7235da007c01d001a0b04012804b05760174007804d026a140c5a38b171b52014c610400f8096007400682c1004a1c6c368877b0166003c1418b37010a12ba007c71b0d4e003c05d405d801a012c15d80251132017403a40538d961a9c05482450e1a018c3fe861d1289012e00e800d0582012c01f8053023602f43eb846b090d02f60128053058200fc0de90b70ff221ac05e828300b200dc5f540bd8d961a9c379870c80a70b0401f802505fe014c25687d680a7009438d8c6f009d00fe337802511c220c40db803f0bee249c85c8bb3166e22c42f9828300b2332a01fc83111c2009438d82ff009e21743538b37100a00fc141404b943a003415d80dd003a0b04012804b02360c2c05b828d1626118c2348241017a18f456e828302a2014c07c834e817b02dc39a87451bc20364160917d239609045b0828300b205448e4809b103212e428d40b78e6a1d1408e862480971cd43a2800d01b2007416080250da20bfc3bb800f009612b4492404b804a1b4439a87450096139459b9047050601648e4404b8da21cd43a2917d2072008c00b801906860182007c6d113a6033c43e400d8096003400e8025016e21842fb811b017a318433781310f42169c2d684b10e761cc47f6885b1b8e04941628fd3056a2b4412d800f02822de4141809b0c3607143f18046828302f40068025003a012c09887a10b5a1cc405b811b0e763fb409282c5056a003c42d8dc71fa6096c33788610b4e17dc56891c902a5049601280bd001a046c05b804b003a318425882b7009a0ff44d18152809702f400680250e76046c05b87311fda216c6e386cb0f4216b412c864706f60bc432580bf058a318416384b10f060074091812516f20a3c668803b0d6e3ffc64d804b147a06045af40b7896202f4006811b003a009439f874101560a1c431823312320b9c0a091cb051e208466890e30c322a8c05b8f32828302f439f84b10156003408d802504662464173874110c6007414387310e761b2c3cf8a9d02aa29348a28aa308463d7c13e8eb719a22cfc310844082631b2c3cf8212800b0014162411d8d961c3430e855a817b003400e802509620474281804d017a04d409887d6826b2f645d94131804a19bc2fb870b10c2189c15b811b217242dc63780a5157e3f4c43586431a1a096c14191a9072102f6258801d166e009c492811d001a140c0268721023600946378221021a378440d8821108e210c2f680bc824b15340a9411d804a0034258811d162a0bc4162811b003a217c171886b014a1fe412c86cb0a620a3a08ec4b1003a2cdc0138925001a046c0128c6f021a206c14787d517020b1439082f1005e37845b788210bea0c52029c0530b061482086cc6f0236035e365870d0c3a1cd42ad40b79efa0a0475b40539e6a3ae41408f8080970ca44738c3900960a2c403400d803a0094368800d0ec61e643cd815500b202cc131876705ea0b14270873f21fe02aa006c025003a374c368871b058a1acc05b800d00a6013c492802709ca198461d40538da21dec0598f3a801b374c16286b30e3646ec02986d109ee098419187cf001a3dba029c6b30da21c6c17f804f00a62494067887d01ab206c01787c71349033e2d28af10c3a04ec31a86c6816f009400e871b095a021636891f905fe245a020c141104100b63cf815880530214703401d808200743b1878304ce048c012873f0e761cc43a08029052a0a6404890e30f42054416284b10d6e00b405b80b906f63fb4313885b104a371c41c82b50d76246c02385f503320d2c82b83fd147a305c7138abd182600b426080cf11d60cac69e8d391bfa3cdc74d8f250a7613cc27681df07e20e8465c40cf946e220409581351f161b944088eac81731d0439f80ab10c608cc9088682816f1d0439d873f049e0bc454e917f0156218c119830d0d0500b67038eb71efa00b47994029803a1cc439d873f00821d8c012802905820a9424a8703096202aa014c7410f06099c09181550f3e16b41528dbd056e00a405b84a11eca38048e38f08816f1e0c1338123058a055414b85ad1b7a)))) (q (q (q (ReplayFast.packedGroup 6 0x36002802505e60c0417e824f001e003414c8295051a0b14254802f175e1cfc0558a970e7601ea017d0fb1036005403b873f0fee26ac54e4015804e27b402d400d800a009418082fd001a00545d7802f054a1a9c3cf8d1f00f60202017cbaf0d6600a40558a9706f500a639f8bae802b009400282fd060243ec006800f05e6005415282c50e0e1c0c46984dd09122fd46eb81431e6900561608025000a0bf4006800f026e1224515400d804a0034002400f804a00141798015020e039417e800f00f61acc654400f804a00141798015001e0034040401582960a54162400f804a001417e830121f6003408380e502460bcc133800f002a0a3415280270f4216ac2d6814d1b7a122405c801d80523cca00ac025000a003408380e5049e003c39a802e801f092c17e830105e6354438182c5029a089c2448c22801b0bf42564005801e0074002800d004a005405982ad0da21b54025805907fa02ac02685f720263afc3188dee80b3009400e8005002a02cc369805901520ab400688508097009400e8005002a02cc36882ad001e00346d48023084a0284449804d06220aec53e402381661b4c02c80a917562c8a00ac00f003a001400680250532012c011811b0f420054258882f07fa02ac02680850736018a042c2bb05321e843c1829504ce016486b8ab90d761d042d884eb0a1e29f405189e90d3a1b9c4b688c30256085c05b40158046046c025801d004a001400682950532016400a82c51866263403b401580b20a645d5872101760052011c04b003a009414a8299001e001400688f90f36008c258882f07fa02ac07f876505ca0aec1048093099a3cd478882cd1c6d008e012801d0532001414a871b001a008a025c00f0096015e25887d6809700940068005003a003c01e829900b22eac25880270a3a42dc55f804d0e3a005600a82b4807b0a5414c871b0da223e43bc802317aa1f5a011c8f9207a439c4c08015056a0b12007c025003a0164002800d001e008c05980a90da204d439f828d118e0adc3ee40238e7e003c011811b0962217c4924023803a009414a8299001e0164002800d0e361b4447c87230ef22014418885d05ca37240118b3d0e921d140b485230b82211c057913e80470a6414a88f90e361b443bc900d08ba1d2407f87250b6d003e012801d00b20014006800f016605f405486910109003e39f8025003a0a640068005002642e408d8c6f007a008c281804d0e420aec6f080ff104218740074023804a007402c800505322eac14a800d004630cc27890e704c9008e00e8025000a0a640068013217200f408d8c6f052a0b1407f87210046378433a403d801a12c426e401380b20a645d5881b052a1c6c36888f90d02439c009809680473f1c2db85b50e6615242c286d10ef200bc80b84670079003e3a485b6800b003c0068025000a012c258802305822cdc14180bd0132016401b90711786187c06787d70156138c67e8ccb036e015c0d28af9008d008e012800d000a12c4011804b058e2bac02c80cf152e1f5c05585130cde33f42fb82630d0a1b4c1bd885b05e2191c32582c5017e0df401d80211786069430f8cca819f0014258804b0e7e00fe0128925007e1acc39a804f05c5008e0ae845d004620ba05bc1291c29028e70581291c7102666788d3a8097001400782c7004a012c2588a970fae02ac28987a109c6018e39d873110720b7a025c73f004a093c00284b1124a012c08d80fd1765012e04c892480471d9c08d8c60800b003c012804b00c602dc0028059207a18849108262800b0094006800f0096018c0028023014612ca05ecd791a7e0a0467940bb98de378448c40b781460094006800f0096018c0118005004d008e011805921f61fe41788531058a472c83840a3804a0034007804b00c601640519071207a2dbc13140a3804a0034007804b00c609ec011811b058a1c84042cc6f005e3784593402380b20bd4011903d20e20df41624005804a018c02c804b001e003487f82630da6472c29890710009018e025800d001e018c025800f001a2bac1478a0c80eb218c35c84230922028a031c2c105060e8a025c00f001a009400e82950096018c08d8075046601de864891909e101d6012800d001e007402580630236093c05284b1103631bc14a824d058a1c8434c8de1005e1f24864891905ce24cc84e8075097e1d0443140759e6627a44ca406390360a54126879b05ea04ec76b82c521922464734404b801e009440d824f0962012c08d80a500bb009c02dc7c71f25012e637871b009e0354013401d896204b400e402d95460b9a00ec00d173d003e0068025005a1e643cf811b0962003c00e812f0436249c02d400f805a1e6408d800f0d4e0094365800d0e02012c02c809d04360d8c57d803b006e0b1439082f10d321e9c4a0404b801a00b43cf812f09622e7a016c00f004a1b2c12486a7005a012c08d81b1016e009a025c6cb04921a9c38d804f09ca0474013402d801e009436582490d4e003487f821d0436006401681b100ba04bc0258c6880bb009435386cb001e092487f821d003200b40d8821b001a01746348aeb0aa61c7c3a5405da1fe012e01686cb021a0922016c21d00321b2c12486a70e1a187438d8c9111a237846f8400f801a009414c84b1001e1e643cf8703023604bc00ec82f18c20572007c4b1003a) (ReplayFast.packedGroup 6 0x72014cdd502863cba012d153021d00761588b04801f11d4081800f01b23eaa00ac7f120dd004e1bf83c0801f040c0a9400d8ca247f2002d05d06d5000e012800500be00344ef800f00263f7426280a90d0a1a442588003003a00543d0814f154a0b140268b01207a168c04e401593be1f5c01380150afa0b1200ec73f004a003400289df002604d400784b10006249400a802c80073f74369805f015213144ef803b0a62326c001801d01561f5c2fb87a1029e2fe200ec13500f1004e0078025000a00344ef805f05e60bf42588013058a00c40a5889d087a1cac30f8015175e1cfc0558cfd220a18146654015829610f444e8037006200540d58bcb207900560a5843d16de3582009c025000a003400784b105fa277c0098015003a33f43fa9104803b1acc398803b1936017c05589ab2392110200acb15004d004e006800f0076326c01280050962017c39f803f04f6472481f8d50801f009400680050026017c054800e80270014258802505fa004c00682c1002a277c493801d157600a4055802705061c04173879f0ffa26ac12b8741153a218c37480430156022c52689e6805300f4055401d804a001400689df05fa12c4014873f003900f60818c08803b009400a8257001a004c16084b1000a277c4938b3705061a9c386861d0ffa20743e388470e6a0aaa00ac00d00260b0401280050962017c10e8283166d004e012800505fa0bcc258800d13be0b140098257124e00540558abb004e1ff400e803d032e118414782e71a82311c0218139011628aa01ec01d002612c40128005001a277c49382f3058a095c00a80ab0ffa26ac01382fd1f921cc43a08a9d0962218c4d58027001a009400289df157602ac14780bb149a1e7c03a89e6803b004c2588025000a00344ef892705e60b1412b801501561ff401382fd020e00f40cb8461188e12c44d5801d004d00f60028107002612c4012800d13be249c17982c504ae005405587fd1356009c17e8fc9003b1cc43a08a9d0962218c4d58027001a009400289df157602ac14780bb149a1e7c00e807501be3dea00ac6b3002a1a5c34a873f1349005639f84b1001a00944928b370d66035c1474013800a0094006805f043a003e258800d051e2cda006c025000a00340078015052a12c4009804d058a034439f80ab152e167c8bd4013852a12c402f87d7124a20c47d782c519820ea40c98012802b003c0068025000a017c00a804b007a010402682c51956457439f80ab0eca426c8814041807a00540068025000a017c0208057195500f60258015001e003400280250962013416280ad029a0164055803d0f421a9c08c403d80be00f40c940598e7e012a026c73f0e7602ac22c82f68097003c0068025000a017c020804b195601643eb892510620ea4026405980820094002805f001a012c655801500af12ac663404b801e12c402587d6809b064c3e0404b804a003c2588925106206dc002800d002a0a9466386cb0d4e1c248ad900305b1010600a800d005a001201ed15b0eca048200ac2c1001e010400a84b1026e20ba00ac041002a009414b800f096202ac54b803d0f421acc398822b1fda011c65d40418e7e00560078057001e0034012800500be12c44928831002a2ecc67b87be802b12c40128297000a43a42b440138f7e2eca007c00d004a001402f800f0e06004c14a8bab002a1874020814b09e1010601280050026003414a802d9f5e0b1200ec02d10c5004e0078703054a0b040094015a18e2b12009c0150962004a00ac00f0e060a9415b801518de12c43c18267024600f43d089ef0b5616b48e286b7003a31bc381822b111602e201ec025000a43a40ad40158e7e003a009c1370d6e2e0c4ff400f801a0094002805f001e0a6414a8bab002a12c40098027007a2afc85b84f10caa0b12009c025001e0a6400a800d00260a34002805f175626b200ac025001e0a64002814f077d003e0068025000a017c637800f096200546638041004e3ebc162915d1956426c1d4883701e901060068005002a331c87382a5001e12c46378041202e1c5c2ab84dd1f5e0b146da88d3044e347c20184850d6e050c0218c14808300340028015198e003c01283b5008242e441884730e36135408b8f3e808300340028015198e439c152800f09621c5c26e8faf058a234c84086b7044e2fd460a806d150100560128005001a003c258805f052e206c00a802700fa01043fc8265104218641c28c9908e632ac09b4015804a0a5c00784b10582001401281370d6e137451690b921d208d2007c00d000a12c40078cc7002a4204017d15b05b100560068005001e331c873802504a60a942588c6f0e2e009c2ab8015076a3ebc1628db5029a089c68f908109122a0460a8403090a010c0df82ca802b31bc0028015058a05342ba4015804e1c842728060801f12c40068025052e003c00a802f008308ac50d402f8ff231bc2b08025000a00bc14689ed014900be8748d0e802b009400290b90e361b44080877a801f0094002805f001a0a5c5d5881b0962009c2ab800f0faa0a3400a802f04a62fb40208de908dd01066168a81177e115c1e68f5c805f27b414b805d103500560128297103612c401388470582003400280150da6094c410847f0c3a04140fa815b008215242d74015804a0a5c006800f051a0052007c71b1fd5)) (q (ReplayFast.packedGroup 6 0xcdc60f91cb211a1f641c68067038e11dc026821b01063ffc8b085de80cf1f6487a404d8ff2142c0e64035801e01340d387f912960e34846400f88520b6400780350c5101862de861906ed003e16c8bf714fe00d402687f9001e134c48c8b53182601c45ee83d7033a00966098c1d15a61d040ba892d182d003e01a804d149e018430e8bdd14fe2d4c1eb800f0d6a1a6c8fd8ece801f276c23a8025010e003a030cad318462f7453f8b5307ae06743fc8c1300ce0184527406798462d4c37080710c262f741eb819d17161ad434d84490526235c46d88fb016224c41d881c10bca05bc0ba84fd183a12f45a540618dc201c44ed883f08ea040c60c858f115605d40fe81ff183a016631c85f512f100361b0892d001a03bc075817702e20332026c02f184900de01b804d01c901063e5892e806b10a453f8041005e309401a87f9104217d440d838b07020e347d689db149e246c8af82a4806b29fc01a80419632080c5694035805e309437f89db05521c0c61186f50362293c01a87cb07f100d63fc902b0be2158438d882d0ef500ce20680c101ba07b44ea8c16805f2024214802f0063000451e402f806620242148c2715a62fdc32d8031005e06ac8298c1d006a18a419b90030fae304c03a87b51052103477185c8806b276c6138809006a0cdc03087d6806b201423980671b723902017c031085200ba018c80908522b4c5fb803500822d4c3eb8031066e28ac18e8741184e30743da88090fae196c4ed8c1700b230641128c1d18261a34371806f0b2e140202cc0c90b720754414865b0b1a2722018c809085200cc6138bf7006a01043eb8b530d6a2e2c5ee844915a6075441489db081a00c458c84771ab60dec47e89030d0a3fcc33e825f081232cc1668ed2808300d4019880908522e2c5fb8bdd08921fc456989db184e08ac3eb86fb06f6470423b88cb185600c460e8c13191628ac2dc87b50082305c2cf8c19099a039c26b8059102201b40348143038e331c1c68e2480db135c27f85eb12520e7c45140598f6a01640e3838d005101663da880900d2016456690d70db2429c40940599e5e38c409e80d11c0501063da8a2b15a603242cb90de806b00cc404842917162fdc5ee84490fe22b4c0ea8c27105219bc2068a7f05b2293c21c8615033a3fe419687d70672306401a86b516a6005447e8903120223ec37580b111b226148028c1d00e6304c03886e31452070402c8290806b20242148a4f05b21f5c19c8c190cce29fc5698bf703aa309c414865b0e82305c2948035113e307201ac8090852293c3eb8741182e0b6419c8c19144629fc30a843917ba1fc461380330cde01cc03683391832304c26b866717ba06745698bf703aa20a432d840d0a52037c65c8041006a0e3403b40418982010203bcb8b17ee2f74224840d15a607540ce8ff9065a3eb41158267041e276c1a5807700f2329c069915e80db18545ee87f117ee20a4569865b0f5e1ecc01ac33918321d040368c1309ae199c3c1822b04ce2e2c5fb8bdd0892103456981d5033a3fe4196820f13b60d2c60b8529197201f40c586fb19da34cc2678fbb006a358a03ec267041e3eb403b807900d2457c814891b097a17d42ed407980f20cac4758a370446333c0dd8c8080f333540dd8c8880ef07940658cd51f76333a036c61700d9018658c8bf713b608ac0468061054a307438286f11826259c60c803b00eb1d0460b4031901210a43eb8ad317ee075461388290cb60c748308339183a1d046098c190b72305c01885c880e72e2c5fb8bdd089210e433388090fae16f453f8ad303aa309c414865b06e6185c60b806d0a521ad431180151a0e284a036c091088e1c14292820680c3062430d822b011a402c19e4033901210a4030803300d7018c613406180c20004570887300c311d44048429184e01840d385ff1836306451590830c5e192c0c28d21116e232c68d885d16a6304c6458c1d17ba1fb41ec86e3203a1ed44c54061885200cc23a8a4f020607f40ff864b0c0a2172019c2c70852213c20687d710e621c454b8cfd16322fdc5ee8ad30cd6074c41487f10896068432d8337024601b43a08c1700e60ecc1ec8ff90662018460c852900660ca447588e712b201ac6598cf5117222ec45e85e31fe623fc4a183b10ade08ec3ab8719081101ae4eb89d901c203b407490250cba304c065806b0986184481440338e82305c0308c190a5233f45ee83d915a6196c5fb844b0cd610340198d331a2d01ce67e822b011a43144ae86f11a9d00ce60c8bf719fa2f7456981d30fe220a420681a108960f647fc83310cb619ac3b38529006634cc67a4033983214a415383d90372196c0d087f103a619ac4eb89d90696103407080ed01d240941848c1301be08dc30883d50dc6135c1d88c1d197223f4481818919aa237c4988073006613e2039c87f114a05fc3da884080db2b4c1688b1880c70004570406192ce191c5ff405f97fe306202ec20321862cca02dc2031661016610f839480af38ac605403f8372171401f404d8eea249a01ec4bf0ca200f2025c8291905010e0b78de514a5010632b893b0a7d00fe0c887e7135d00f626b8972807714a42c48672806f11c403d401d864a0072018c01f128d00b63fe87130356004a015c02b1782365a015c143026604f46c7401d803a01cc5f1401d8056) (ReplayFast.packedGroup 6 0x120413781a7117e1774380803906c6015400c82328173001405c80a7047212bc88887b1079605161708bcc828700a42588005002618848158dcd23f6208c8c88143027304e458341438726081450b9095144105066058867182104ee5f6886717e502864338b2e805300a405084b1081a001490e8ab302672b045718acb153204b61e58100821f188404c881b103a2cfc4ae40a18052004c31084b1000a28045598a6f01b64884257825f0902278c88881a7117e1774188803920ee2664137828906a500a60098621158611ac8fd84b1000a29bc5658aab158242545594013805202842578465002502860148f67021e0284096813187ba2cca096c893040a04b2087c8e501431d4c014c13100520cfc4e290b5014100a6098802913a22c1c5f790b5015900a6099813100522cc46388c0d083220a40ea8003000a2f3c90e810e805304cc0988029095e11a423580b1166500a61ec84af222204dc09c846d0916224c188823911de1ec4767861b055a1f9c6818028827307545998af3083220a400189cd000a2bfa09bd11d08da2c42099c13111ca430c54c413183de04c44778132826b0f946624133840a02fa098c1ef11de0342097c7351f263784808412d90ca2cd2095c82914ce29c464689cd14d102fe05f8a46823b047453b41258ada2f3a090d10918e503a60ea910d015a0cbc884819d01d23fec63a411d94b62a4a080c82b0201046e03881198b12184c22887550ace2fec2f488a70381045e5348a5f15ee2a52086c10d160e113c5bb411388262f32087c9cd174504362258a5c82031fcc22240ff979e21945e940fda1de2a5207bcc0f18ea2fc45e89109152503d64fe8a4b1442442451240f398d6083c87740efa23a3032076c465015d03ae0568bee81d3115c30440db95c22b744338ae281b32b8456584171565035e28f8bee81ab11b405740d3819e000a068ca9915c22b045658ab322922b7a067c0cd181e10545e840cd884210645db40bf944e29245108a072292289205ecc0f174a11245f840b98172285c18f8ba08177183c2e640b986220c4c52240b78ea231b2059cba9166902c659a88651661004e0098ade815f02bc44d8c2f14a902be0da8a98815b2fcc4328bf081572b7c5c88ae0802f005c55840a5a3a24232051c46b0ded027e2d1809e812f044c04b409f92321c0406d409d9c8a1e644714099871e2e040e3409789ce125a049c5730b69015601c867107fe21e402a85e08123069c89887eb2169022e0b790090e59021e0ea89cd105220ac63c896b010b23dc396408391de01e43c3818d0ce2188445f85dd039e488404784e904660132040c233219101f60d984650b7a19c430c87fd234e431c0cb83c508be1f4403040798b4e01e430181ad123d01e6082891b11e101de3f9845723b10166234913300b244da027c767009d01d61f5843880e71bd450d406f8c1633fa01ec589007900561ed801480db18ec1fa406b8fee2932034c0051fad019e002843080c720cc26a405b8002298a026c039119100c623381ae804b1a5c1a04005885e001200fc60523822172006c7110dbd00160318005001a01340068005085230a2006c429000a00340554013872e2cc2007c05b15210036214802d000a10a40188013003e0034007890700022c6401a805f0c42266c60f8c1d066e073c5bd8cbd1826182c0128c190b4e31ea007c00f003d00c6006801f0852017c0d3894b071a08cc8464013885200c40098336806310a400f8621001a001402f803108f2069c8564031924642041c6837f00d1004e00f80050852019c23e80310025017e4dd800113b5004e00980351682188460f81cf18fa09741d982391dd23b4c1e8827d15a6276c7478b7b071237e40f28e52806b2f740008ac0802706ac3fe8013006900ce5608393160d00c666c843b1631007e2148005003e241a012c453104e194c018401f8852293c21482d9000210a45fb8001085229fc00f81d5004a196c4138005081a1ebc3ed89331dc6337a012c00d17ba113453f819d13b6001420690c1050e0f5c019810306920ba460b8929114e00941198918804b304c3098071004a070430c816f0bb6175425e863509f6017a019cbdd0fe6276c5a0847912c203dc47f80d9134201ac8e18c18803f10a432d8827000a103c4998a4f000229fc16c81750b720004006819718262fdc3a081d5182e00cc574894700d6007c60c403183421fcc2dc866900621452035c5a714d501a631081a71d0e1ff44c1907507861c0c59c4067831a4752031c42900d501360008ae2806306842dc81d70c16135c4508cb911761594659402f960e080c538402d959600045fb400d88520032007cafb071a248a006c027000b0014031800e800b003c0008acb005a00bc0078001137625a452a815f001e0004016802f137625a452a89b9136e20a43fc809f00622aac2698ac115b606741e9860f000a2a7c48c8ad5042a01c450083390e822b640068ad6800b194c3fc840d218224643d78ad50e8221040028ad6806b06ac4a0838101e500c684f862907024302017c00f0002120c17d402d801e120c018400f8852003c017802d184a276c4b4402d809a003c0178c250c4200d40d5880500ce00b4491838d06fe2ad440f406795a62c643108205161628aa016c62108e200b2026c02f184a1fe400789db006a))) (q (q (ReplayFast.packedGroup 6 0x1cb402c80bc805f002c8a98343137a2b1c5678ab715ca10742248aaf0f0e016452b803f0e59003600784b1000a011c5998ae117a22fc46078203152623842578ba5001a00bc85b400d8962303c0028bd117e22b84599820315260cbc636840d001631c407c83cf228e284400682cd245e42ea017c02f14de1cbc8fc9094805f001405180810015003e2588005192a015c2588005008e003c3fc86f7225e10cc045809313620244017840d0cb62ff44148c771f9d024e3fc8675008e44bc85b80a315962a6403e8aab15822b744dd8ad503421cb41ce861900d62b647f3882081231ebc3de80ec811712c4002800f008e1fe489780a300ae1034397808b01132ff40ea80890271022e5658a9915562b04559882903ae2732007c057218602ac0e8800e8113080c095405789620014023800b00ae028c85b86211a46238c35e8909010237146b78e82810318843f24057801612c4002840d015612bc47087530cb602442198b1701ae015c09280f5065e0754414916d229227344888b63116642ec6b3800b01f20014023808d2042257442d81931f661f0c151407f8b2a1b84466407d95662b2c52a8ae122422b0202ac1d31a95013654480f114cd0036006872e80171e94005404b81fe2f42009c135179e0f2c5f7400b91de004c0058a4915c23d9c1de40138016004c025803981ee2b82009c00b0026012c01c807d17a22fc452489f5181e31d445482051666020405b89b48073012c00588e517a22fc46388c0f01a631d401c88f7079e0cbc81d844d1152069c257872d121e122c30d88ff03960eac2998e928097002c861803982622b82019c34510461ea440e402186aa36541ab400b80163d9c05780130112002c31087fd15f640f40d590d50e260a64912400b91de002c90e807d0112002c051801300aa02bc864880d0465002e0098089001601cc381856321ad002e005802100fa12bc2368033041e008a005c0210ce201f40668089002622fc2ee92350c4237340d3800302de365401c807f095e41dc8b78433091601cc005870300570afc86b400b819a196c634813b028205140ea8829065e3f3c4878911116607b409e8127018e04fc06180c91a5e34ac78c8ecd1c3e3c7c4aa8219074a08f42da9007096a22242ae800b1e4100860448013004202bc37e90da804302bc03e80cd0112004c00184af009a1204888822d057a01cc023863f11c642dc3d78b3f038e3e6c0d481a5032a17440ee80210d4202d4015804a809b004c0448b5900fa18842578481222229bc02387f90c7e348c85b87af20aa28bc025820516222bfc5838af3165e2c7c19783190b362cac78f80930099012e5128a07144e012c510408991de01f4044808b1ece02fc44940d5840603f205fc2050161022e64a808980fa004c05f80ef105203ac07f8893095e10cc7e7890f1fe623d4456899f01aa122c0798829034e30ac04589f318e630fc03b8c590216038c396861b2162072c03f80890a11038e32d817b0f7a482a045c7b7079e23dc04588dc81ab043405740bf80fa038c05f80d5095d02fe86180bf008e2c748618017021b081407ac0cd16622c4457f8b070f6e0f3c3f888f703aa20a47e7832f1ff21cb448781990c3623d44ce81ca81c701f4257846d017e015c0898871111d01f647780e3002604440868703218203d40d98465032e084403e91a714660e140088bda81eb004c071810d21821ebc3818073022203d441189bb15c62acc56580d915820204197844d0fe629544a483cd11fa3d14479846906ea087c86b411181c6004c08689bb010202ba086c8e501eb23bc86180e30ea6004c06886fd015d038e06d80e3021a11a407a410d81b602bc00980e308d62b0c581896501a1038e06d80e308ce03d2071c0db01c611b407acac30155038e06d8a990156004c3fc867514022aac56580e315822b7456a8cb30632166c45e897b045226ec4718d230db21bd40d8874d0f2d03b622f872c813f206c4d38b8104dd006624c80471639005e0868b11021a2dfc22a8bd68027005c00980ed095d005e00991950026464c00c8013002e23bc014820f006703d45134029952629dc53481d5079604ac90e811680472c6c54740178032005c0098a55159628045708ae307ae12c4477840d095e2acc89081010e5a2a642de86190ce2487424586232081006600b801301aa2b0a00bc0132326004c00b88e521f203bc44988ef01e631d48848bd0802f430c05780138026006400b82110abd005e00c801309621034002872f034e22fc2ee8dcd02de365401c8a9f169e2d444e28b65141a2d9c5a6820d03aa20a44da865b089a3f3c454867b12221d544598b5d03da027c09e8127002e044470f40198026188400c81ab124642043fe8f0322fa008c9124019802600a400c84b1081a00145f889f517a2303c1e581d500660b1c05189b5017331d40808b3280672fc40028bd1181e10343108ba5047227344158c7514de481200cc029002612c420680050032028c0878a6f095e10cc23480330172081457f8b11166a0f2c81d832f1e323a8c48782691d9102e65038a27149604b4510405598d208140508b34803312c400280130c42050c0878a6f00322ddc5128bb102760c449108353095e2cac12f848104de069c2ee8701102a015200cc013096200140a1810f0c4202e491084af04be) (ReplayFast.packedGroup 6 0x10cc81d832f121e23fc0074053801a1c0490e87a50e5e2f945f3805317d101860068701243a1e948be872f1802300c02c8c0480bb169c6564059801a1c04029c5891a823a42018cc1121422fca004c03100a63d9c004802395fe175c559400980a63d9c018880100621e94011800915c1008e018800b001a004c029875300ba02cc32d8bfd105207543fe8091032e12bc040817307c6080c58f807100b219b42d380771642008c1dc806103221cb465b84bf1cd9008e1f1800b001a004c02987a501a61ff40cb8031091e027c011881701060f8c0b98b3f12ee46a49158afc80b32c7c579800d00162c9408c805916410206005800d0026014c3a9805d095e00c422d80b308422ff441481d50f4a034c3fe8091032e297c044866d00ee020404583b5077201845458191196e151c0bd8cdd1cc239fc49f828b102e39f2045c00d00ee002c2d3866d0f4a034c0458013001a027c0298197006245140498619102e2a2c0c885470855024e009800d013e2cfc029848f0ffa065c0188f0312ee46a404d801114662cac13e82711d120d4471e40818cda299c3fe8081077201845458191196e151c0bd8e6c8103169c33687fd013e008c40b808101170b0c0ad4081891e25dc040809b033200446524089950a297c533800d00162a240438059150d017600980530ffa0244565882900160034009803114aa014c0cb8ad500e22a640cd8acb03ae0f8c3a98ae30f4a0364555845b0ffa12bc02e866d0b4e01dc56b8089077201840bc872c8113002c009800d0962014c3fe81970062027c01188170102020e6d182bd02b5020624781d7167e25dc8d4809b0022366c51980e11b222cac0f882c91a8901de3a0800c80bb2b5454c8aab001a002c56c808715ae016606e8d31069229641c340538062002c00687a500a62f445598a6916e62d345d8805917a6209c4b088ff1342080c03b8aff00f22f2202cc05300622acc86189b080a700c40298a65153e2d3c1018ae721862d9c8848b5080a700c43d2805315c22a4c01c87a500b9014e018800b001a004c02990c300f212bc24584b100b2027c38087410102196c0418bd714e22f9c5f98be517d20754414824702e6046a041c00d0026027c38087a504720f2c01481731c9e254c6ca91a9212a25bc6d6408195962b045718ad915aa2b5c41491f680a700c43d2805309621034044803f95962b0401f8a9902022b8a029c03100261e9472286f70ff247e4048808900a600fc411802280a72aac54f8ab315964254560403f87c60f2c5284031801600340098031010639c2018c09d0019004e3d2803f0062004c90e8009243a238402b4013807e00c4470800b0f4a1e1c2578463019e1cbc009804b01d603bc05c87a5019e03bc075804b095e10cc07a9149020231ca018c03f0f4a00c402980811526022c101833b1665022e3d280388103014c018803f01020cec02b408180a600c401f87a500ae07bc257848b009603f40758081024203ba040c7a5019e0fb4074813680af03540584053806200fc005800d0f4a03e4257843300a631c44fa8bd1174a31d45b28c4107ca1fbc371918718ca094486d81ab181e25ac41580570e82316c2b38c4e80a7002c018803f095e10cc07c800d0f4a196c0408f670356033c07780b1009610943a081d51052014c4f98c3f189a31cc0438c590b4e015c4b587e70e5a421c2dc87bd01c605ec25f894712a23e1c58688b50a7207b2043c5890ace1d542f4912680af006c2d380fb0d11014e005800d006212bc04087a50e82014c02580f910ca1edc1f28c511886015c1dd80870fce1cb42658b8e810f06ac00585bd0c36463c9118c3704fd02060058031007e12bc3d28081031a122c0d380cf123603bc0258053010e03aa040d0db006300fc3d290c300621cbc04089b1023a022476540818062002c3d290c3007e1cbc00980cf096201640408c7117a22e945f88c0f166628448a380e10b010206005800d0f4a430c01f80310e5e004c07c84b100b2015c00b80cf008e03d40e9883d01022f3c5d18c0d139a2fba040c80b0f6e2dcc5dc8eed0f861cec38740598586355202bc02319a60264121826e807f1e945708adf007e1d4c8a5403f8f4a0344017c7a521862392011ceef1e5e09a413982751d66375459f8f72801b1e94006805900462ccc5708c6d005e080c58d402380b20034017803f0046015c10180a080af003401f802f00b202ca017c00d10a600bc0058d690356015a02ccf67005d015e49191e30ffa06ac1f7922515f500be00684b1000a00bc02b8c7515c22f446368bf1181e22a425787510915015e005802f001a12c4002840d007e12bc429814502760504219848b065e0754414916d139a243c33d88f511fe48f401183cd02e6252446e87ed012100fe00680da805f00342588005081a002c0178c7516662b8401c89f517a231b45f88c0f115204043a8874f0796214c0538c5b0cf6041c04b808d23c606946ba402f801a12c400281450962001400680db193e1034429813b02820cbc0ea8829095e101c240890f122223d447f88b3005e008c8848410805f196c005800f217602340b7895d03da024406083792042087c24d400f94de1cbc08783cb1d463c6413483aa801b12c40028c95001e12c4002800b001a11b48a986f7068600bc4fa8bd117e2303c63888f7083a)) (q (ReplayFast.packedGroup 6 0x418b8ad8811300c4000805b14020224018804b000216642c6808315b23e8454c40898062000402e859715a9017602d8b950063001c00c805b0112023402e8030811b28ac2cc808280bb020c60b859d00b9016e0468019000e14dc04b80010096024c041858b0b2a016c0818ad919c62b5202dc58700b6321458f40978b0e0b0c003809718f6037a04bc0190b0e001c04980830b16321460c4093800e022200cc019011b001c03380070e92003200cc08d0ed200642c382c3000e020c2cc8c7b09b9023600c808b011a00cc048c73f01050236003800d0b160c3c60c408b8e9200ca02ecc190b2628aa02bc08b0b26015a02dc05b0b16022a00cc08d0ece1dd402e83030066161c161874902ae0062014c0070e8a00a2046c7450065022e592804b1831016e590804b182d015e5038a2b0097016c02581ef0002120c00280350ffa022c02b8ae308fa34440d58941078a02344378082811b1ff457d903d21924604054405780b6120c033804b006a0004105805714a9022e2418067009600d402d8693061e022c041405b85a6016c045c48301131cfc033404b8096005c1e48001081a2b8c0808aca809707bc00084831a22022456f80670c420e642419017009611da044c3351a2206843358001002e001420688730fe2016c5708acb21ba181c5ef8a0501c22b64481862b204a2b54308912a8097012c8154017800a001c00b40878006021c5708d3715a5021e0008bf70832309a042c8331086004a041c0071625004e3a280128103160477f407d8c9a3f1429a4013802604ba03dc013014901e6009852280ef004c0ed407380260aa2038c013110501ae009885e80c3004c6f0405f8026277202ec01300f501660098d0080af004c88a405580263392029c0131945013600985408097004c857404780261a0201fc0131fd900ee00989628073004c7c9402180261a6200fc73f004218142fa834b00722114425881d124a2ecc20d82ef0f5a058c3a281cd003e070a01cc03300430d2c0104033800e019a018cbf5145500be22f908d032100ae2f785fd103900a663787d6804733e467d864c8033006462b80230b1a312a011ca45003328fc00c85931475006651f8c44802f2ef40008ab28027001c02f400f893a000a006cc1700022b5a005cbbd001310545fb400791de002400687a5000e2acc00590c3243a12bc069846500961c0c039802a8017001c55987a50012002c02580291361002e0038ab3001e26c2003c00b001a1e940098ae1000e2ccc8618079243a12bc63a8c5b181e2e94232875511522fc2003c7a500262b8400480170052001a00bc0190026002c00687a5002e31d457081d3001231c460780cf1056114c1018a9301f22c2c3a084af1882186c62784630e5a2e943c980870182008c62d401980261e9400b8ae100122fc400c803900530034296800a803306843d28c7518e20f3c7fa8c0e802f1e940098ae1001e001a009c009001a1e9400980170e0601cc2588f67243a00aa00bc0131ece005c0dc801321861e940178029084248746088c73084a29b407440178026003400580792186002400b923d095e3d9c90e8a5514e22a545448a770032278a00bc013002e3d9c014c013001a002c03c90c30f4a00bc90e80ef10ca10940758c5900331d544544017801a002c009807901ca430c3d28ae318222a546398f6704a202140564013801200343d280130052006438190c11f8e1ebc00b88270062431c30c872d0b72194c4908947115a265c0198421108100ce08f800d00162a64565819b08a6075c58681f10a4e03848be8c311a262aaa018c03113522ff2018ca991596036456083cd0201005e00b801317c1006600b802900262eec02b886515bd005e01480130012002c00687a500321d743a9801700624304176872d00fa080c42a8bfc80630344210820317fa2cc4583882903aa0f9c0ce8ea48053004c004800b001a1e9424189b314be29dc4148029152a03f48608073006201ac54e40318f5e29dc4148a550cb61084133878302462a2c0c8817b0062439c5428ee301c500c653b8a7110460cbc9168e591f9645a2014ca5514ee297c00687a500321d4c023801714e2047485b8fcf0eca2444026867d00a9004e004800b001a42ec046800f02de257438a90c901f2004c206802910ca313461f8b3115be27cc60684af0062318c30d8b6b030e2c2c0e78d29090100c60e9865915d200ec4a88c59116a169c1f481ec8053004c206800b001a0024046895d219203e438a800f15c631cc6088b3518a2310c0ea914917e62c2c30d872d0f2600ec0608c5d0047169c6a44013801a0024005808d12ba432400787a501a62392007c00d0012002c046895d21921c5485d87a50cde430c47086a30ea6011c258885b033e263c29990771b0a1f9c2e885cf0306073c6ba816512fd0026004921d001e008c0078009243a2004004917d00260024051921d001e12c4206803f01662ff44d480130012028c3d2800f005229c2007c00d0026002490e800b0f4a12c4310810f0e8245f491081cf0e5e098c04f870100ba003c5e48bc500b22f1a007c00b001a004c00484b100ba48743d2917d0e5e18840e7922104c6027c3a0810f00a6004c004800b001a043c3a086212442073c8be8263243a1e94397809f096201740518033006201842068133095e) (ReplayFast.packedGroup 6 0xa439f8007001e1d240068007001600240008c250c3a006c003800b00023094014800921722b4c0018005210a00b40fd8415177a1f540094005800e2c640038ad3000600b420a8203177a199453f4001800e2b4c60b865913ae020c00287af101200a40048831001613ac00181e703d200441d48bdd0fe200b420a8bbd00d21f7c0d180730c1a2e2c00085cd128e1bac47d8987002e29fc03a819d002a25f401383af047e1b6c3c7833300a2445a00bc007005220c41d480831012002c0d38c2b166e0dbc8f886b50d36468a008c00700122b4c16c800b0c3e0cdc04790d517ba2c6400181e7182e196400287af101200a40168415177a17640d1860d0b9a251c47d801100aa01aa008c007171631f46ad8b36800b001c005800505b20cdc30f808f21aa001c00282d900160cdc0478029000e2b4c4048009000600b403587450e6a105401f8bbd1fb611dc03b801906062cdc1b781530582152a002c00715a6020c60b800303d207844048029001220c4010865f034616e43278633000a002c1d48437005a000400e861f034e4184008801f002e306200ec00717ba1fc453f8a4f00ea06746d38c190b1614a44e4854507f6377449a4017800e14a400488310042193c569880908ba03242a28935127a01ac3a2874d00e615ac0738b8a802341a43ff88030071002e014802b00160044012806b0ede00e2008c007001a1a3460e8029196e002c60b802f15a619640418c2518261b74008802b0006008c2f385e509b6136400e81eb03c6032c0628b990a5601ac0038c25182618442e5895101061b744ec89d700061dac3b780310f5e3e5402c9001177a0d343a280171eb100c667580391f121e8c6dd87b9110e0cb40b0401d800e304c60b81e70039008e4fd81eb0045002e003800d182e00bc56986590106309460986dd0c22004460c852909ae002c34690668017001c0068ad3005200ac418800300d2002a017c007001a304c014802b182e020c0018ad30016001c569842d183a42e43a688310cca1f5438d8a7f007a05d403f8c19003a2cdc3ba80c900be07245158041131d00ae00380088037006c014c007001d009e44b80ba800b00147104025800a1f32010c0051099000621a800117ba2d04224802c80070014001400f800a021a006c005001d0026041830f15a61e0c013802100121e0c013802100f600940008783004e00840158c1d001a0014014402b8c3246d432f8de5005601142678005010a2132006c783004e0084006861d0e6a1d14030881c801b000453f8175004a003400e8c1280571ac48da400980021f545de80050012000a014c1e9000500963c185108047150c462806e80431e0c492401f94560254006401d95d224dc2a1401ba17240ac35e876b008d00663b6804e802f1e9c010400581260012008c5951825001600882bf05860014003802900662124422884b0e921cd400b8091124a0184015881b08be4064846881d005e1c5c2f8861d1312012c0298019003607e4527864902a632840ab401b8bda212c4228fb103ea403c527810522d50066030881d2032206c0158b5b004601346dc8299009200947d8803a802f00cc39a874910962114424802900220ae415f8005002e001c337806b007e00c400f802f2056423417785ed06860074603801b201e25fc0368019010600143ca803507be020459d4035802e2e2c02183a6803f00cc00b8849057e001c018801f000a00a439a803f00d62114008803511f232443e1870900f21dec8348c070a320a7201ad1f113a609bc59b4031806621140148735007e2174035884900220afc00383a900a600c459b89d304de0ed4368807880631cd401f885d00d600c401c87c30da20a7a018c68f0b821eb40fd83b5076e0a7c14e87090a3241a2011c0650b820fda009c61d0025004604580108033005c0028e671046006200ec00502d60d0a008c0930021006600c8e491d8a0da4757401980323a041b38e6e80330d941b88f70802300cc0088849003a008c003892500a6006200ec745132601aa00cc7350e8a212415c82bf000a005c003801d08f624940318061007200c400c8035103218643108190806b1b143658306806300c4761835d1d4d00c61b883591ead00667328e4706b639ea008c02300320afc1618005000e361c01b8823068636541a2801b002205ac64787ab109600d4048801d08f600c46f28d7f00ae397c66d8e770f16403c0368e7880af005c02b83711bea3b042e381e515b5015e79e8e11094a079456940378046001c03388490e8a00dc492805395f60b6201ac66f00d61dd403e4031800a45d449240238ce2006415c82bf0586001400b80070066212439f87450e6a01cc0188103022a04242d98535004607d40ec81f3006a014c1a3868f0eee0c1c12583211d3a3d041b38f2880a7014c3a283c700f100d60168017000a00d41a1832f1e3e37fc09e84dc806300cc3a2800500e61cfc0418007005a1cd400c82c3002e2bbc2dd803506860cbc02581a700e207e401886450b6e16cc30f906900c22492025c035005a005c025800114fe4424614404b84622b4a018ce291bfe3c7c09484dc8047212c4228849002e00148078d870c9a008c6ab835b1b1100660038089001a0174018804b00b600642c380070e82020c2cd8593011a015c2ce8b1e811b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31544 : (runProg 6 (evenMask 217) (s31544,get4 s31544 0) p31544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3159 := (m.upC 61 0 [60, 63, 57] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 17] [40] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 17] [40] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [40] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [18, 27] [40] 0 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 24] [40] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [27, 33] [40] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  intro h16 h48 h64 h78 h81 h86 h88 h92 h93 h112 h118
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u22 := (R u86 Z1095 86)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31544 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u107 Z3041 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z776,(R (R (R Z4763 u48 48) u78 78) u112 112),Z776,Z776⟩,⟨Z1481,(R (R (R Z5720 u48 48) u93 93) u112 112),Z1481,Z1481⟩,⟨(R u107 Z2238 107),(R Z6992 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z176,Z3322,Z176,Z176⟩,⟨Z1002,Z5017,Z1002,Z1002⟩,⟨(R Z1624 u93 93),Z5969,(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u49 Z2499 49),Z7281,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z333,Z3577,Z333,Z333⟩,⟨Z1193,Z5244,Z1193,Z1193⟩,⟨Z1863,Z6344,Z1863,Z1863⟩,⟨Z2671,(R Z7569 u88 88),Z2671,Z2671⟩⟩,⟨⟨Z488,Z3847,Z488,Z488⟩,⟨Z1340,(R Z5539 u93 93),Z1340,Z1340⟩,⟨Z2046,Z6612,Z2046,Z2046⟩,⟨Z2839,Z7782,Z2839,Z2839⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z3103 u92 92) u128 128),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z904 u22 22),(R (R Z4833 u48 48) u112 112),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1538,Z5777,Z1538,Z1538⟩,⟨(R u107 Z2278 107),(R (R Z7108 u88 88) u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z194,Z3405,Z194,Z194⟩,⟨(R Z1038 u88 88),(R Z5084 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u64 Z1643 64),Z6048,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2530 49),(R Z7432 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z352,Z3620,Z352,Z352⟩,⟨Z1221,(R (R Z5287 u48 48) u112 112),Z1221,Z1221⟩,⟨Z1887,Z6424,Z1887,Z1887⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z7640 u88 88),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R u43 Z531 43),Z3883,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1364,(R (R Z5577 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2079,(R Z6781 u88 88),Z2079,Z2079⟩,(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3183 u54 54),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z956,Z4885,Z956,Z956⟩,⟨Z1579,(R (R Z5809 u48 48) u112 112),Z1579,Z1579⟩,⟨(R u109 Z2322 109),Z7191,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z247,Z3488,Z247,Z247⟩,⟨(R u118 (R u86 Z1140 86) 118),(R (R (R Z5133 u48 48) u78 78) u112 112),(R u118 (R u86 Z1140 86) 118),(R u118 (R u86 Z1140 86) 118)⟩,⟨Z1743,(R Z6124 u88 88),Z1743,Z1743⟩,⟨(R u49 Z2587 49),Z7461,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z369,Z3683,Z369,Z369⟩,⟨Z1296,Z5330,Z1296,Z1296⟩,⟨Z1965,(R Z6464 u88 88),Z1965,Z1965⟩,⟨(R u118 (R u86 Z2776 86) 118),(R Z7676 u88 88),(R u118 (R u86 Z2776 86) 118),(R u118 (R u86 Z2776 86) 118)⟩⟩,⟨⟨Z589,Z4260,Z589,Z589⟩,⟨(R Z1409 u92 92),Z5614,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6819 u88 88) u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2968⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3262 u128 128),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z985 u81 81),Z4934,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1597,(R (R Z5853 u48 48) u112 112),Z1597,Z1597⟩,⟨(R u109 Z2363 109),(R Z7231 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z300,Z3521,Z300,Z300⟩,⟨Z1161,(R (R (R Z5185 u48 48) u78 78) u112 112),Z1161,Z1161⟩,⟨(R u107 Z1818 107),Z6216,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2647,Z7514,Z2647,Z2647⟩⟩,⟨⟨Z429,Z3737,Z429,Z429⟩,⟨Z1319,(R (R Z5408 u48 48) u112 112),Z1319,Z1319⟩,⟨Z2006,(R Z6540 u92 92),Z2006,Z2006⟩,⟨Z2819,(R Z7735 u92 92),Z2819,Z2819⟩⟩,⟨⟨(R u16 Z674 16),Z4608,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1426,Z5670,Z1426,Z1426⟩,⟨(R u43 Z2214 43),Z6863,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3052,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u16 Z782 16),Z4785,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1490,(R (R (R Z5738 u48 48) u93 93) u112 112),Z1490,Z1490⟩,⟨Z2242,Z7003,Z2242,Z2242⟩⟩,⟨⟨Z181,Z3327,Z181,Z181⟩,⟨Z1006,(R (R Z5037 u48 48) u112 112),Z1006,Z1006⟩,⟨(R u16 Z1628 16),(R Z5981 u88 88),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2508 113),Z7400,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z340,Z3583,Z340,Z340⟩,⟨(R Z1197 u88 88),Z5255,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1870,(R Z6364 u92 92),Z1870,Z1870⟩,⟨Z2675,(R Z7588 u92 92),Z2675,Z2675⟩⟩,⟨⟨Z501,Z3861,Z501,Z501⟩,⟨Z1350,Z5545,Z1350,Z1350⟩,⟨Z2050,Z6666,Z2050,Z2050⟩,⟨(R u64 Z2848 64),Z7825,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u45 Z3115 45),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z908 u22 22),Z4859,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u86 Z1556 86),(R (R Z5782 u48 48) u112 112),(R u86 Z1556 86),(R u86 Z1556 86)⟩,⟨(R u45 Z2306 45),Z7122,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u1 Z211 1),Z3433,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1056,(R Z5105 u78 78),Z1056,Z1056⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R Z6064 u92 92),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2550 113),Z7438,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z356,Z3652,Z356,Z356⟩,⟨(R Z1225 u22 22),(R (R Z5298 u48 48) u112 112),(R Z1225 u22 22),(R Z1225 u22 22)⟩,⟨(R u45 Z1892 45),Z6444,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2725 113),(R (R Z7646 u88 88) u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z547 107),(R Z3980 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1371,Z5581,Z1371,Z1371⟩,⟨Z2088,Z6788,Z2088,Z2088⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨Z87,(R u118 Z3202 118),Z87,Z87⟩,⟨Z962,(R (R Z4896 u48 48) u112 112),Z962,Z962⟩,⟨Z1583,(R (R Z5823 u48 48) u112 112),Z1583,Z1583⟩,⟨(R u109 Z2326 109),Z7196,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z262,Z3495,Z262,Z262⟩,⟨Z1149,(R (R Z5138 u78 78) u93 93),Z1149,Z1149⟩,⟨Z1768,Z6148,Z1768,Z1768⟩,⟨(R u113 Z2604 113),Z7494,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3708,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R (R Z1306 u81 81) u93 93),Z5336,(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R u118 Z1972 118),(R Z6476 u88 88),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u118 (R u86 Z2780 86) 118),(R Z7692 u92 92),(R u118 (R u86 Z2780 86) 118),(R u118 (R u86 Z2780 86) 118)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4380 u93 93),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1414,(R (R Z5633 u48 48) u112 112),Z1414,Z1414⟩,⟨Z2176,(R Z6824 u88 88),Z2176,Z2176⟩,Z2975⟩⟩,⟨⟨⟨Z141,(R u64 Z3268 64),Z141,Z141⟩,⟨Z990,(R (R Z4986 u48 48) u112 112),Z990,Z990⟩,⟨Z1606,Z5862,Z1606,Z1606⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7246,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z315,Z3546,Z315,Z315⟩,⟨Z1167,Z5205,Z1167,Z1167⟩,⟨Z1833,(R Z6304 u88 88),Z1833,Z1833⟩,⟨Z2653,(R Z7523 u92 92),Z2653,Z2653⟩⟩,⟨⟨(R u65 Z446 65),Z3767,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1323,Z5412,Z1323,Z1323⟩,⟨Z2018,(R Z6552 u92 92),Z2018,Z2018⟩,⟨Z2823,(R Z7745 u92 92),Z2823,Z2823⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4676 u48 48) u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1431,(R (R Z5688 u48 48) u112 112),Z1431,Z1431⟩,⟨(R u43 Z2224 43),(R Z6889 u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3070 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u16 Z789 16),Z4796,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1522,(R (R (R Z5746 u48 48) u93 93) u112 112),Z1522,Z1522⟩,⟨(R u43 Z2250 43),Z7014,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z186,Z3372,Z186,Z186⟩,⟨Z1013,(R (R Z5048 u48 48) u112 112),Z1013,Z1013⟩,⟨(R u64 Z1634 64),Z6000,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2513 113),Z7405,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z344,Z3595,Z344,Z344⟩,⟨Z1207,(R (R (R Z5263 u48 48) u93 93) u112 112),Z1207,Z1207⟩,⟨Z1877,Z6380,Z1877,Z1877⟩,⟨Z2679,Z7599,Z2679,Z2679⟩⟩,⟨⟨(R Z508 u78 78),Z3873,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1354 u92 92),Z5549,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2056,(R Z6719 u88 88),Z2056,Z2056⟩,(R u64 Z2858 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u109 Z3134 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z926 86),Z4868,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5789,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 Z2313 109),(R Z7135 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3454,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1065 u22 22),(R (R Z5116 u78 78) u93 93),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128),Z6076,(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z7448 u92 92),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z360,Z3658,Z360,Z360⟩,⟨Z1266,(R (R Z5304 u48 48) u112 112),Z1266,Z1266⟩,⟨(R u109 Z1930 109),(R Z6452 u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u118 (R u86 Z2764 86) 118),(R Z7652 u88 88),(R u118 (R u86 Z2764 86) 118),(R u118 (R u86 Z2764 86) 118)⟩⟩,⟨⟨(R u107 Z556 107),Z4076,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1385,(R (R Z5593 u48 48) u112 112),Z1385,Z1385⟩,⟨(R Z2097 u112 112),Z6800,(R Z2097 u112 112),(R Z2097 u112 112)⟩,Z2956⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u64 Z3220 64),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z970,(R Z4909 u78 78),Z970,Z970⟩,⟨Z1587,(R (R Z5831 u48 48) u112 112),Z1587,Z1587⟩,⟨(R u45 Z2334 45),Z7206,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z272 u22 22),Z3501,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1153,(R Z5151 u78 78),Z1153,Z1153⟩,⟨Z1781,Z6176,Z1781,Z1781⟩,⟨(R u113 Z2614 113),(R Z7503 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z392,Z3715,Z392,Z392⟩,⟨Z1310,(R (R (R Z5368 u48 48) u93 93) u112 112),Z1310,Z1310⟩,⟨(R u118 Z1983 118),Z6497,(R u118 Z1983 118),(R u118 Z1983 118)⟩,⟨Z2796,Z7699,Z2796,Z2796⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z4496 u48 48) u112 112),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1418,(R (R Z5645 u48 48) u112 112),Z1418,Z1418⟩,⟨Z2200,(R Z6842 u92 92),Z2200,Z2200⟩,Z2983⟩⟩,⟨⟨⟨Z161,(R u64 Z3275 64),Z161,Z161⟩,⟨Z994,(R (R Z4997 u48 48) u112 112),Z994,Z994⟩,⟨Z1616,(R (R Z5866 u48 48) u112 112),Z1616,Z1616⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7255 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z320,Z3563,Z320,Z320⟩,⟨Z1185,Z5225,Z1185,Z1185⟩,⟨Z1850,Z6314,Z1850,Z1850⟩,⟨Z2661,Z7531,Z2661,Z2661⟩⟩,⟨⟨Z463,Z3799,Z463,Z463⟩,⟨Z1327,Z5511,Z1327,Z1327⟩,⟨Z2025,Z6576,Z2025,Z2025⟩,⟨Z2831,(R Z7757 u92 92),Z2831,Z2831⟩⟩,⟨⟨Z750,(R (R Z4699 u48 48) u112 112),Z750,Z750⟩,⟨Z1435,(R (R Z5700 u48 48) u112 112),Z1435,Z1435⟩,⟨(R u107 Z2228 107),(R Z6905 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3099 u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4822,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1529,(R (R Z5769 u48 48) u112 112),Z1529,Z1529⟩,⟨(R u107 Z2271 107),Z7086,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z190,Z3378,Z190,Z190⟩,⟨Z1025,(R (R (R Z5068 u48 48) u78 78) u112 112),Z1025,Z1025⟩,⟨(R u16 Z1639 16),Z6024,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (R Z7424 u88 88) u92 92),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z348,Z3602,Z348,Z348⟩,⟨Z1211,(R (R Z5272 u48 48) u112 112),Z1211,Z1211⟩,⟨Z1883,(R Z6404 u88 88),Z1883,Z1883⟩,⟨(R u49 Z2694 49),(R (R Z7633 u88 88) u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z512,Z3878,Z512,Z512⟩,⟨Z1360,(R (R Z5567 u48 48) u112 112),Z1360,Z1360⟩,⟨Z2065,Z6739,Z2065,Z2065⟩,(R u118 Z2867 118)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u109 Z3145 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z941,Z4876,Z941,Z941⟩,⟨Z1575,Z5798,Z1575,Z1575⟩,⟨(R u109 Z2317 109),Z7140,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3462,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u118 (R u86 Z1130 86) 118),(R (R Z5127 u78 78) u93 93),(R u118 (R u86 Z1130 86) 118),(R u118 (R u86 Z1130 86) 118)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6096,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2558 113),Z7455,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z365,Z3675,Z365,Z365⟩,⟨Z1279,Z5310,Z1279,Z1279⟩,⟨Z1947,(R Z6457 u88 88),Z1947,Z1947⟩,⟨(R u118 Z2772 118),(R Z7657 u88 88),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z565,(R (R (R Z4171 u48 48) u78 78) u112 112),Z565,Z565⟩,⟨Z1403,(R Z5605 u93 93),Z1403,Z1403⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6810,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2960⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3255,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z981,Z4924,Z981,Z981⟩,⟨Z1591,(R (R Z5844 u48 48) u112 112),Z1591,Z1591⟩,⟨(R u45 Z2338 45),(R Z7227 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u86 Z285 86),Z3512,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1157,(R (R (R Z5173 u48 48) u78 78) u112 112),Z1157,Z1157⟩,⟨(R u43 Z1792 43),(R Z6196 u92 92),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2628,(R Z7507 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3722,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1315,(R (R Z5385 u48 48) u112 112),Z1315,Z1315⟩,⟨(R u118 Z1989 118),Z6511,(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨Z2811,Z7713,Z2811,Z2811⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4571 u48 48) u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1422,(R Z5660 u93 93),Z1422,Z1422⟩,⟨Z2204,Z6851,Z2204,Z2204⟩,Z2987⟩⟩,⟨⟨⟨Z167,Z3318,Z167,Z167⟩,⟨Z998,(R Z5009 u93 93),Z998,Z998⟩,⟨(R Z1620 u93 93),Z5872,(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u49 Z2494 49),Z7269,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z329,Z3570,Z329,Z329⟩,⟨Z1189,Z5234,Z1189,Z1189⟩,⟨Z1858,Z6326,Z1858,Z1858⟩,⟨Z2666,Z7536,Z2666,Z2666⟩⟩,⟨⟨Z475,Z3825,Z475,Z475⟩,⟨Z1332,Z5529,Z1332,Z1332⟩,⟨Z2038,Z6584,Z2038,Z2038⟩,⟨Z2835,Z7773,Z2835,Z2835⟩⟩,⟨⟨(R Z772 u80 80),Z4716,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1471,(R Z5713 u93 93),Z1471,Z1471⟩,⟨(R u107 Z2234 107),Z6951,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 Z3031 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u107 Z3042 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 Z778 16),(R Z4764 u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1487,(R (R (R Z5727 u48 48) u93 93) u112 112),Z1487,Z1487⟩,⟨(R u107 Z2239 107),(R Z6999 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z178,Z3323,Z178,Z178⟩,⟨Z1003,Z5018,Z1003,Z1003⟩,⟨Z1625,Z5972,Z1625,Z1625⟩,⟨(R u49 Z2505 49),Z7285,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z334,Z3578,Z334,Z334⟩,⟨Z1194,(R Z5247 u93 93),Z1194,Z1194⟩,⟨Z1866,Z6352,Z1866,Z1866⟩,⟨Z2672,(R Z7571 u88 88),Z2672,Z2672⟩⟩,⟨⟨Z489,Z3854,Z489,Z489⟩,⟨Z1341,(R Z5541 u93 93),Z1341,Z1341⟩,⟨Z2047,Z6620,Z2047,Z2047⟩,⟨Z2840,Z7784,Z2840,Z2840⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3104 u92 92) u128 128),Z35,Z35⟩,⟨(R Z905 u22 22),(R Z4838 u93 93),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R Z1540 u22 22),(R (R Z5779 u48 48) u112 112),(R Z1540 u22 22),(R Z1540 u22 22)⟩,⟨(R u45 Z2299 45),(R Z7109 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3410,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5085 u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u64 (R u16 Z1644 16) 64),Z6052,(R u64 (R u16 Z1644 16) 64),(R u64 (R u16 Z1644 16) 64)⟩,⟨(R u49 Z2531 49),(R Z7434 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z353,Z3632,Z353,Z353⟩,⟨(R Z1222 u22 22),Z5289,(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z1888,Z6428,Z1888,Z1888⟩,⟨(R u113 Z2718 113),(R Z7641 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u43 Z532 43),Z3884,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1365,(R (R Z5578 u48 48) u112 112),Z1365,Z1365⟩,⟨Z2081,(R Z6783 u92 92),Z2081,Z2081⟩,Z2893⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u118 Z3189 118),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z957,(R (R Z4889 u48 48) u112 112),Z957,Z957⟩,⟨Z1580,(R (R Z5810 u48 48) u112 112),Z1580,Z1580⟩,⟨(R u109 Z2323 109),(R Z7192 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z249,Z3489,Z249,Z249⟩,⟨(R u118 (R u86 Z1141 86) 118),(R Z5134 u78 78),(R u118 (R u86 Z1141 86) 118),(R u118 (R u86 Z1141 86) 118)⟩,⟨Z1744,(R Z6132 u92 92),Z1744,Z1744⟩,⟨(R u49 Z2588 49),Z7466,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z370 16),Z3684,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R (R Z1301 u81 81) u93 93),Z5331,(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨(R Z1966 u54 54),(R Z6466 u88 88),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u118 Z2777 118),(R Z7688 u92 92),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z593,Z4276,Z593,Z593⟩,⟨(R Z1410 u92 92),Z5615,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6820 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2971⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3263,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z986 u81 81),Z4940,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1603,(R (R Z5854 u48 48) u112 112),Z1603,Z1603⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z7238 u92 92),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩⟩,⟨⟨Z308,Z3524,Z308,Z308⟩,⟨Z1163,(R (R (R Z5186 u48 48) u78 78) u112 112),Z1163,Z1163⟩,⟨(R u107 Z1819 107),Z6296,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2648,Z7516,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z434 65),Z3739,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1320,(R (R Z5409 u48 48) u112 112),Z1320,Z1320⟩,⟨Z2009,(R Z6541 u92 92),Z2009,Z2009⟩,⟨Z2820,(R Z7736 u92 92),Z2820,Z2820⟩⟩,⟨⟨Z679,(R (R Z4632 u48 48) u112 112),Z679,Z679⟩,⟨Z1427,Z5671,Z1427,Z1427⟩,⟨(R u43 Z2216 43),Z6869,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3063 64),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 Z783 16),Z4789,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1491,(R (R (R Z5743 u48 48) u93 93) u112 112),Z1491,Z1491⟩,⟨(R u43 Z2244 43),Z7004,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z182,Z3352,Z182,Z182⟩,⟨Z1007,(R (R Z5042 u48 48) u112 112),Z1007,Z1007⟩,⟨Z1630,(R Z5984 u88 88),Z1630,Z1630⟩,⟨(R u113 Z2509 113),(R Z7401 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z341,Z3589,Z341,Z341⟩,⟨(R Z1198 u88 88),Z5257,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1873,Z6368,Z1873,Z1873⟩,⟨Z2676,(R Z7594 u92 92),Z2676,Z2676⟩⟩,⟨⟨Z505,Z3862,Z505,Z505⟩,⟨Z1351,(R (R Z5546 u48 48) u112 112),Z1351,Z1351⟩,⟨Z2052,Z6680,Z2052,Z2052⟩,(R u64 Z2849 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u45 Z3121 45),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z920 86),(R (R Z4863 u48 48) u112 112),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1558,Z5783,Z1558,Z1558⟩,⟨(R u45 Z2307 45),Z7125,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3436,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1062,(R (R (R Z5110 u48 48) u78 78) u112 112),Z1062,Z1062⟩,⟨(R (R (R Z1674 u80 80) u92 92) u128 128),Z6068,(R (R (R Z1674 u80 80) u92 92) u128 128),(R (R (R Z1674 u80 80) u92 92) u128 128)⟩,⟨(R u113 Z2551 113),Z7442,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z357,Z3653,Z357,Z357⟩,⟨(R Z1227 u22 22),Z5300,(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨(R u45 Z1898 45),(R Z6449 u88 88),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2726 113),(R (R Z7647 u88 88) u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4032 u48 48) u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1381,Z5582,Z1381,Z1381⟩,⟨Z2091,(R Z6794 u88 88),Z2091,Z2091⟩,(R u113 Z2937 113)⟩⟩,⟨⟨⟨Z88,(R u118 Z3204 118),Z88,Z88⟩,⟨Z967,(R (R Z4897 u48 48) u112 112),Z967,Z967⟩,⟨Z1584,(R (R Z5828 u48 48) u112 112),Z1584,Z1584⟩,⟨(R u109 Z2327 109),Z7200,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z265,Z3496,Z265,Z265⟩,⟨Z1150,(R (R (R (R Z5143 u48 48) u78 78) u93 93) u112 112),Z1150,Z1150⟩,⟨Z1778,Z6152,Z1778,Z1778⟩,⟨(R u113 Z2605 113),Z7498,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z380,Z3710,Z380,Z380⟩,⟨Z1307,Z5339,Z1307,Z1307⟩,⟨(R u118 Z1975 118),(R Z6484 u88 88),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u118 Z2781 118),(R Z7694 u92 92),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z4404 u48 48) u112 112),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1415,(R (R Z5638 u48 48) u112 112),Z1415,Z1415⟩,⟨Z2177,(R Z6826 u88 88),Z2177,Z2177⟩,Z2976⟩⟩,⟨⟨⟨Z157,(R u64 Z3269 64),Z157,Z157⟩,⟨Z991,Z4988,Z991,Z991⟩,⟨Z1607,(R (R Z5863 u48 48) u112 112),Z1607,Z1607⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7248 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z316,Z3547,Z316,Z316⟩,⟨Z1168,Z5206,Z1168,Z1168⟩,⟨Z1837,Z6308,Z1837,Z1837⟩,⟨Z2654,(R Z7525 u92 92),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z449 65),Z3773,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1324,Z5417,Z1324,Z1324⟩,⟨Z2020,(R Z6560 u92 92),Z2020,Z2020⟩,⟨Z2827,(R Z7746 u92 92),Z2827,Z2827⟩⟩,⟨⟨Z688,Z4680,Z688,Z688⟩,⟨Z1432,(R (R Z5693 u48 48) u112 112),Z1432,Z1432⟩,⟨(R u43 Z2225 43),Z6892,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3076,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u16 Z791 16),Z4813,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1523,(R (R Z5756 u48 48) u112 112),Z1523,Z1523⟩,⟨(R u43 Z2251 43),(R Z7041 u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z187,Z3373,Z187,Z187⟩,⟨Z1014,(R (R Z5049 u48 48) u112 112),Z1014,Z1014⟩,⟨(R u64 (R u16 Z1635 16) 64),Z6008,(R u64 (R u16 Z1635 16) 64),(R u64 (R u16 Z1635 16) 64)⟩,⟨(R u113 Z2515 113),Z7406,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z345,Z3596,Z345,Z345⟩,⟨Z1208,(R Z5265 u93 93),Z1208,Z1208⟩,⟨Z1879,Z6384,Z1879,Z1879⟩,⟨Z2680,Z7600,Z2680,Z2680⟩⟩,⟨⟨Z509,Z3874,Z509,Z509⟩,⟨(R Z1355 u92 92),Z5550,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2059,Z6722,Z2059,Z2059⟩,Z2859⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u109 Z3137 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z927 86),Z4869,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1572,(R (R Z5791 u48 48) u112 112),Z1572,Z1572⟩,⟨(R u109 Z2314 109),Z7137,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3456,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1071 86),(R (R (R Z5122 u48 48) u78 78) u112 112),(R u86 Z1071 86),(R u86 Z1071 86)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6080,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z7451 u92 92),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R u16 Z361 16),Z3670,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1267,(R (R Z5305 u48 48) u112 112),Z1267,Z1267⟩,⟨(R u109 Z1931 109),(R (R Z6453 u88 88) u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u118 Z2768 118),(R Z7653 u88 88),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4104 u48 48) u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1386,Z5595,Z1386,Z1386⟩,⟨(R Z2099 u112 112),Z6801,(R Z2099 u112 112),(R Z2099 u112 112)⟩,Z2957⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3237,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z971,(R Z4911 u78 78),Z971,Z971⟩,⟨Z1588,Z5835,Z1588,Z1588⟩,⟨(R u45 Z2335 45),Z7207,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u86 Z276 86),Z3505,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1154,(R (R (R Z5152 u48 48) u78 78) u112 112),Z1154,Z1154⟩,⟨Z1782,Z6184,Z1782,Z1782⟩,⟨(R u113 Z2616 113),(R Z7504 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3716,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1311,(R (R Z5377 u48 48) u112 112),Z1311,Z1311⟩,⟨(R u118 Z1985 118),Z6499,(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨Z2797,Z7702,Z2797,Z2797⟩⟩,⟨⟨(R u45 Z622 45),(R Z4516 u93 93),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1419,(R (R Z5646 u48 48) u112 112),Z1419,Z1419⟩,⟨Z2201,(R Z6843 u92 92),Z2201,Z2201⟩,Z2984⟩⟩,⟨⟨⟨Z162,(R u64 Z3277 64),Z162,Z162⟩,⟨Z995,Z4999,Z995,Z995⟩,⟨Z1617,(R (R Z5867 u48 48) u112 112),Z1617,Z1617⟩,⟨(R u49 Z2490 49),Z7258,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z321,Z3564,Z321,Z321⟩,⟨Z1186,(R (R Z5230 u48 48) u112 112),Z1186,Z1186⟩,⟨Z1851,Z6316,Z1851,Z1851⟩,⟨Z2662,Z7532,Z2662,Z2662⟩⟩,⟨⟨Z471,Z3800,Z471,Z471⟩,⟨Z1328,(R (R Z5516 u48 48) u112 112),Z1328,Z1328⟩,⟨Z2028,Z6578,Z2028,Z2028⟩,⟨Z2832,(R Z7761 u92 92),Z2832,Z2832⟩⟩,⟨⟨Z761,(R (R Z4700 u48 48) u112 112),Z761,Z761⟩,⟨Z1439,(R (R Z5701 u48 48) u112 112),Z1439,Z1439⟩,⟨(R u107 Z2229 107),Z6937,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3100 u92 92) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4823,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1531,Z5773,Z1531,Z1531⟩,⟨(R u107 Z2272 107),Z7092,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z191,Z3382,Z191,Z191⟩,⟨Z1031,(R Z5070 u78 78),Z1031,Z1031⟩,⟨(R u64 Z1640 64),Z6032,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2522,(R Z7425 u88 88),Z2522,Z2522⟩⟩,⟨⟨Z349,Z3606,Z349,Z349⟩,⟨Z1218,Z5273,Z1218,Z1218⟩,⟨Z1884,(R Z6412 u92 92),Z1884,Z1884⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z7634 u88 88),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R u43 Z519 43),Z3880,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1361,Z5568,Z1361,Z1361⟩,⟨Z2068,Z6742,Z2068,Z2068⟩,(R u118 Z2869 118)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3158,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z945,(R (R Z4878 u48 48) u112 112),Z945,Z945⟩,⟨Z1576,(R (R Z5802 u48 48) u112 112),Z1576,Z1576⟩,⟨(R u109 Z2319 109),Z7142,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3463,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u118 (R u86 Z1131 86) 118),(R Z5128 u78 78),(R u118 (R u86 Z1131 86) 118),(R u118 (R u86 Z1131 86) 118)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6112,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2575,Z7456,Z2575,Z2575⟩⟩,⟨⟨Z366,Z3677,Z366,Z366⟩,⟨Z1283,Z5327,Z1283,Z1283⟩,⟨Z1950,(R Z6458 u88 88),Z1950,Z1950⟩,⟨(R u118 (R u86 Z2773 86) 118),(R Z7658 u88 88),(R u118 (R u86 Z2773 86) 118),(R u118 (R u86 Z2773 86) 118)⟩⟩,⟨⟨(R u16 Z576 16),(R (R (R Z4172 u48 48) u78 78) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1404,Z5611,Z1404,Z1404⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6812,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2962⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3258 u128 128),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z982,Z4925,Z982,Z982⟩,⟨Z1592,(R (R Z5845 u48 48) u112 112),Z1592,Z1592⟩,⟨(R u45 Z2339 45),(R (R Z7228 u88 88) u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z286,Z3514,Z286,Z286⟩,⟨Z1158,(R (R (R Z5178 u48 48) u78 78) u112 112),Z1158,Z1158⟩,⟨(R u43 Z1793 43),Z6204,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2639,(R Z7509 u88 88),Z2639,Z2639⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3724,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1316,(R (R Z5392 u48 48) u112 112),Z1316,Z1316⟩,⟨Z1991,Z6524,Z1991,Z1991⟩,⟨Z2815,Z7725,Z2815,Z2815⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4572 u48 48) u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1423,(R Z5662 u93 93),Z1423,Z1423⟩,⟨Z2205,Z6853,Z2205,Z2205⟩,Z2988⟩⟩,⟨⟨⟨Z172,Z3319,Z172,Z172⟩,⟨Z999,(R Z5010 u93 93),Z999,Z999⟩,⟨(R Z1621 u93 93),Z5956,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2495 49),Z7270,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z330,Z3572,Z330,Z330⟩,⟨Z1190,Z5235,Z1190,Z1190⟩,⟨Z1859,Z6328,Z1859,Z1859⟩,⟨Z2667,Z7537,Z2667,Z2667⟩⟩,⟨⟨Z478,Z3829,Z478,Z478⟩,⟨Z1333,Z5531,Z1333,Z1333⟩,⟨Z2041,Z6592,Z2041,Z2041⟩,⟨Z2836,Z7776,Z2836,Z2836⟩⟩,⟨⟨(R Z773 u80 80),Z4741,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1473,(R Z5714 u93 93),Z1473,Z1473⟩,⟨(R u107 Z2235 107),Z6962,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u107 Z3033 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u107 Z3044 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 Z779 16),Z4774,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1488,(R (R (R Z5733 u48 48) u93 93) u112 112),Z1488,Z1488⟩,⟨(R u107 Z2240 107),Z7001,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z179,Z3324,Z179,Z179⟩,⟨Z1004,(R (R Z5024 u48 48) u112 112),Z1004,Z1004⟩,⟨Z1626,Z5976,Z1626,Z1626⟩,⟨(R u113 Z2506 113),Z7398,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z335,Z3581,Z335,Z335⟩,⟨(R Z1195 u88 88),Z5248,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1867,(R Z6356 u88 88),Z1867,Z1867⟩,⟨Z2673,Z7579,Z2673,Z2673⟩⟩,⟨⟨Z499,Z3858,Z499,Z499⟩,⟨Z1342,Z5542,Z1342,Z1342⟩,⟨Z2048,Z6648,Z2048,Z2048⟩,⟨(R u64 Z2845 64),Z7788,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3105,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z906 u22 22),(R (R Z4844 u48 48) u112 112),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1541 u22 22),(R (R Z5780 u48 48) u112 112),(R Z1541 u22 22),(R Z1541 u22 22)⟩,⟨(R u45 Z2300 45),(R Z7116 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3417,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5103 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u64 (R u16 Z1645 16) 64),(R Z6056 u88 88),(R u64 (R u16 Z1645 16) 64),(R u64 (R u16 Z1645 16) 64)⟩,⟨(R u49 Z2532 49),Z7435,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z354,Z3639,Z354,Z354⟩,⟨(R Z1223 u22 22),(R (R Z5293 u48 48) u112 112),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z1889,Z6432,Z1889,Z1889⟩,⟨(R u113 Z2719 113),(R (R Z7643 u88 88) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3885,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1368,(R (R Z5579 u48 48) u112 112),Z1368,Z1368⟩,⟨Z2082,Z6784,Z2082,Z2082⟩,(R u49 Z2902 49)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u118 Z3193 118),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,(R (R Z4894 u48 48) u112 112),Z958,Z958⟩,⟨Z1581,(R (R Z5818 u48 48) u112 112),Z1581,Z1581⟩,⟨(R u109 Z2324 109),Z7193,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z256,Z3491,Z256,Z256⟩,⟨(R (R u86 Z1142 86) u88 88),(R Z5135 u78 78),(R (R u86 Z1142 86) u88 88),(R (R u86 Z1142 86) u88 88)⟩,⟨Z1754,Z6136,Z1754,Z1754⟩,⟨(R u113 Z2602 113),Z7477,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3688,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R (R Z1302 u81 81) u93 93),Z5333,(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨(R Z1967 u54 54),(R Z6468 u88 88),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u118 (R u86 Z2778 86) 118),(R Z7689 u92 92),(R u118 (R u86 Z2778 86) 118),(R u118 (R u86 Z2778 86) 118)⟩⟩,⟨⟨Z606,(R (R Z4296 u48 48) u112 112),Z606,Z606⟩,⟨(R Z1411 u92 92),(R (R Z5620 u48 48) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2155,(R Z6821 u88 88),Z2155,Z2155⟩,Z2972⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u64 Z3265 64),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z988 u81 81),(R (R Z4947 u48 48) u112 112),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1604,(R (R Z5855 u48 48) u112 112),Z1604,Z1604⟩,⟨Z2382,Z7240,Z2382,Z2382⟩⟩,⟨⟨Z309,Z3540,Z309,Z309⟩,⟨Z1164,(R Z5190 u78 78),Z1164,Z1164⟩,⟨(R u107 Z1827 107),Z6300,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2650,Z7519,Z2650,Z2650⟩⟩,⟨⟨(R u65 Z437 65),Z3756,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1321,(R (R Z5410 u48 48) u112 112),Z1321,Z1321⟩,⟨Z2012,(R Z6542 u92 92),Z2012,Z2012⟩,⟨Z2821,(R Z7738 u92 92),Z2821,Z2821⟩⟩,⟨⟨(R u16 Z682 16),Z4636,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1428,(R (R Z5675 u48 48) u112 112),Z1428,Z1428⟩,⟨(R u43 Z2222 43),Z6871,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3065 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u16 Z785 16),(R (R Z4794 u48 48) u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1519,(R (R (R Z5744 u48 48) u93 93) u112 112),Z1519,Z1519⟩,⟨(R u43 Z2245 43),Z7006,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z184,Z3353,Z184,Z184⟩,⟨Z1008,Z5044,Z1008,Z1008⟩,⟨(R u16 Z1631 16),(R Z5992 u92 92),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2511 113),Z7402,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z342,Z3591,Z342,Z342⟩,⟨(R Z1199 u88 88),(R Z5258 u93 93),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1875,Z6372,Z1875,Z1875⟩,⟨Z2677,Z7597,Z2677,Z2677⟩⟩,⟨⟨(R Z506 u78 78),Z3866,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1352,Z5547,Z1352,Z1352⟩,⟨Z2053,Z6684,Z2053,Z2053⟩,Z2850⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u45 Z3124 45),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z921 86),Z4864,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R u86 Z1560 86),Z5785,(R u86 Z1560 86),(R u86 Z1560 86)⟩,⟨(R u45 Z2311 45),(R Z7128 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3437,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1063 u22 22),(R Z5111 u78 78),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),Z6070,(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2552 113),(R Z7444 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3654,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1254,Z5301,Z1254,Z1254⟩,⟨Z1913,(R Z6450 u88 88),Z1913,Z1913⟩,⟨(R u118 Z2762 118),(R (R Z7649 u88 88) u92 92),(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨(R u107 Z551 107),Z4056,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1382,Z5583,Z1382,Z1382⟩,⟨Z2094,(R Z6796 u92 92),Z2094,Z2094⟩,Z2942⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3207 u128 128),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z968,Z4898,Z968,Z968⟩,⟨Z1585,(R (R Z5829 u48 48) u112 112),Z1585,Z1585⟩,⟨(R u109 Z2328 109),(R Z7203 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z268 u22 22),Z3498,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1151,(R (R Z5145 u78 78) u93 93),Z1151,Z1151⟩,⟨Z1779,Z6160,Z1779,Z1779⟩,⟨(R u113 Z2612 113),(R Z7501 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z383,Z3712,Z383,Z383⟩,⟨Z1308,(R (R Z5347 u48 48) u112 112),Z1308,Z1308⟩,⟨(R u118 Z1979 118),(R Z6488 u88 88),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨Z2787,(R Z7695 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R Z615 u92 92),Z4420,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1416,(R (R Z5643 u48 48) u112 112),Z1416,Z1416⟩,⟨Z2178,Z6833,Z2178,Z2178⟩,Z2978⟩⟩,⟨⟨⟨Z159,(R u64 Z3271 64),Z159,Z159⟩,⟨Z992,Z4990,Z992,Z992⟩,⟨Z1608,(R (R Z5864 u48 48) u112 112),Z1608,Z1608⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7250 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z318,Z3553,Z318,Z318⟩,⟨Z1173,Z5223,Z1173,Z1173⟩,⟨Z1840,(R Z6309 u92 92),Z1840,Z1840⟩,⟨Z2659,(R Z7526 u92 92),Z2659,Z2659⟩⟩,⟨⟨Z455,Z3794,Z455,Z455⟩,⟨Z1325,Z5509,Z1325,Z1325⟩,⟨Z2021,(R Z6564 u92 92),Z2021,Z2021⟩,⟨Z2828,(R Z7752 u92 92),Z2828,Z2828⟩⟩,⟨⟨Z696,(R (R Z4696 u48 48) u112 112),Z696,Z696⟩,⟨Z1433,(R (R Z5698 u48 48) u112 112),Z1433,Z1433⟩,⟨(R u107 Z2226 107),Z6902,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3080,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u16 Z794 16),Z4816,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1525,Z5757,Z1525,Z1525⟩,⟨(R u43 Z2252 43),Z7073,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z188,Z3375,Z188,Z188⟩,⟨Z1018,(R (R Z5050 u48 48) u112 112),Z1018,Z1018⟩,⟨Z1636,Z6012,Z1636,Z1636⟩,⟨(R u113 Z2516 113),Z7414,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z346,Z3598,Z346,Z346⟩,⟨Z1209,(R Z5267 u93 93),Z1209,Z1209⟩,⟨Z1880,Z6392,Z1880,Z1880⟩,⟨Z2681,Z7602,Z2681,Z2681⟩⟩,⟨⟨(R Z510 u78 78),Z3875,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1357 u92 92),(R (R Z5554 u48 48) u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2061,Z6725,Z2061,Z2061⟩,(R u64 Z2860 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u109 Z3139 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z933 u81 81),(R (R Z4871 u48 48) u112 112),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1573,Z5792,Z1573,Z1573⟩,⟨(R u109 Z2315 109),Z7138,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3458,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1094 u81 81) u93 93),(R Z5124 u78 78),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6084,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2556 113),Z7453,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z363,Z3671,Z363,Z363⟩,⟨Z1276,(R (R Z5306 u48 48) u112 112),Z1276,Z1276⟩,⟨Z1939,(R (R Z6454 u88 88) u92 92),Z1939,Z1939⟩,⟨(R u118 (R u86 Z2769 86) 118),(R Z7654 u88 88),(R u118 (R u86 Z2769 86) 118),(R u118 (R u86 Z2769 86) 118)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4152 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1397,Z5597,Z1397,Z1397⟩,⟨(R Z2100 u112 112),(R Z6806 u88 88),(R Z2100 u112 112),(R Z2100 u112 112)⟩,Z2958⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3250,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z979,(R (R (R Z4916 u48 48) u78 78) u112 112),Z979,Z979⟩,⟨Z1589,(R (R Z5838 u48 48) u112 112),Z1589,Z1589⟩,⟨(R u45 Z2336 45),(R Z7215 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z277,Z3506,Z277,Z277⟩,⟨Z1155,(R (R (R Z5160 u48 48) u78 78) u112 112),Z1155,Z1155⟩,⟨Z1784,(R Z6185 u88 88),Z1784,Z1784⟩,⟨(R u113 Z2617 113),(R Z7505 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3719,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1312,Z5378,Z1312,Z1312⟩,⟨(R u118 Z1986 118),Z6508,(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨Z2807,Z7703,Z2807,Z2807⟩⟩,⟨⟨(R u45 Z628 45),(R (R (R Z4536 u48 48) u93 93) u112 112),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1420,(R Z5653 u93 93),Z1420,Z1420⟩,⟨Z2202,(R Z6846 u92 92),Z2202,Z2202⟩,Z2985⟩⟩,⟨⟨⟨Z164,(R u64 Z3279 64),Z164,Z164⟩,⟨Z996,Z5001,Z996,Z996⟩,⟨Z1618,(R (R Z5868 u48 48) u112 112),Z1618,Z1618⟩,⟨(R u49 Z2491 49),Z7263,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z323,Z3566,Z323,Z323⟩,⟨Z1187,Z5231,Z1187,Z1187⟩,⟨Z1853,Z6320,Z1853,Z1853⟩,⟨Z2663,Z7533,Z2663,Z2663⟩⟩,⟨⟨Z472,Z3818,Z472,Z472⟩,⟨Z1329,(R Z5521 u93 93),Z1329,Z1329⟩,⟨Z2029,Z6580,Z2029,Z2029⟩,⟨Z2833,Z7769,Z2833,Z2833⟩⟩,⟨⟨Z764,(R (R Z4704 u48 48) u112 112),Z764,Z764⟩,⟨Z1467,(R Z5710 u93 93),Z1467,Z1467⟩,⟨(R u107 Z2230 107),Z6938,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z3101 u92 92) u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4825,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1532,(R (R Z5774 u48 48) u112 112),Z1532,Z1532⟩,⟨(R u107 Z2276 107),Z7098,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z192,Z3388,Z192,Z192⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5074 u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u64 (R u16 Z1641 16) 64),Z6036,(R u64 (R u16 Z1641 16) 64),(R u64 (R u16 Z1641 16) 64)⟩,⟨(R u49 Z2525 49),(R Z7428 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z350,Z3608,Z350,Z350⟩,⟨Z1219,Z5276,Z1219,Z1219⟩,⟨Z1885,Z6416,Z1885,Z1885⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z7635 u88 88),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R u43 Z522 43),Z3881,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1362,Z5571,Z1362,Z1362⟩,⟨Z2076,Z6758,Z2076,Z2076⟩,Z2872⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u64 Z3159 64),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z953,Z4879,Z953,Z953⟩,⟨Z1577,(R (R Z5807 u48 48) u112 112),Z1577,Z1577⟩,⟨(R u109 Z2320 109),Z7188,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3464,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1138 86),(R Z5130 u78 78),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1731,Z6116,Z1731,Z1731⟩,⟨(R u49 Z2576 49),Z7458,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3680,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1284,Z5328,Z1284,Z1284⟩,⟨Z1956,(R Z6459 u88 88),Z1956,Z1956⟩,⟨(R u118 Z2774 118),(R Z7665 u88 88),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4184 u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1407 u92 92),(R (R Z5612 u48 48) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6815,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2965⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3260 u128 128),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z983 u81 81),Z4931,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1593,(R (R Z5846 u48 48) u112 112),Z1593,Z1593⟩,⟨(R u109 Z2360 109),(R Z7229 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u86 Z289 86),Z3517,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1159,(R (R (R Z5183 u48 48) u78 78) u112 112),Z1159,Z1159⟩,⟨Z1807,Z6206,Z1807,Z1807⟩,⟨Z2645,(R Z7512 u92 92),Z2645,Z2645⟩⟩,⟨⟨Z406,Z3733,Z406,Z406⟩,⟨Z1317,(R (R Z5398 u48 48) u112 112),Z1317,Z1317⟩,⟨Z1996,(R Z6534 u92 92),Z1996,Z1996⟩,⟨Z2817,(R Z7733 u92 92),Z2817,Z2817⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4576,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1424,(R (R Z5667 u48 48) u112 112),Z1424,Z1424⟩,⟨Z2206,Z6857,Z2206,Z2206⟩,Z2989⟩⟩,⟨⟨⟨Z173,Z3320,Z173,Z173⟩,⟨Z1000,Z5015,Z1000,Z1000⟩,⟨(R Z1622 u93 93),Z5960,(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u49 Z2496 49),Z7273,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z331,Z3574,Z331,Z331⟩,⟨Z1191,Z5241,Z1191,Z1191⟩,⟨Z1861,Z6332,Z1861,Z1861⟩,⟨Z2668,Z7552,Z2668,Z2668⟩⟩,⟨⟨Z480,Z3830,Z480,Z480⟩,⟨Z1338,(R Z5532 u93 93),Z1338,Z1338⟩,⟨Z2043,Z6604,Z2043,Z2043⟩,⟨Z2837,Z7777,Z2837,Z2837⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4746 u48 48) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1475,(R Z5715 u93 93),Z1475,Z1475⟩,⟨(R u107 Z2236 107),(R Z6973 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u107 Z3035 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u107 Z3045 107),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u16 Z780 16),(R (R Z4779 u48 48) u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1489,(R Z5737 u93 93),Z1489,Z1489⟩,⟨(R u107 Z2241 107),Z7002,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z180,Z3325,Z180,Z180⟩,⟨Z1005,(R (R Z5031 u48 48) u112 112),Z1005,Z1005⟩,⟨Z1627,Z5980,Z1627,Z1627⟩,⟨(R u113 Z2507 113),(R Z7399 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z336,Z3582,Z336,Z336⟩,⟨(R Z1196 u88 88),(R (R Z5253 u48 48) u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1869,(R Z6361 u92 92),Z1869,Z1869⟩,⟨Z2674,Z7585,Z2674,Z2674⟩⟩,⟨⟨Z500,Z3859,Z500,Z500⟩,⟨Z1343,Z5543,Z1343,Z1343⟩,⟨Z2049,Z6664,Z2049,Z2049⟩,⟨Z2847,Z7821,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u45 Z3108 45),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z907,(R (R (R Z4854 u48 48) u93 93) u112 112),Z907,Z907⟩,⟨(R Z1545 u22 22),(R (R Z5781 u48 48) u112 112),(R Z1545 u22 22),(R Z1545 u22 22)⟩,⟨(R u45 Z2303 45),Z7119,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3432,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1042,(R (R Z5104 u78 78) u93 93),Z1042,Z1042⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R Z6061 u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7436,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R u16 Z355 16),Z3649,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1224 u22 22),Z5295,(R Z1224 u22 22),(R Z1224 u22 22)⟩,⟨Z1890,Z6440,Z1890,Z1890⟩,⟨(R u113 Z2720 113),(R (R Z7644 u88 88) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3976,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1369,(R (R Z5580 u48 48) u112 112),Z1369,Z1369⟩,⟨Z2085,Z6787,Z2085,Z2085⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u118 Z3201 118),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z959,(R (R Z4895 u48 48) u112 112),Z959,Z959⟩,⟨Z1582,Z5819,Z1582,Z1582⟩,⟨(R u109 Z2325 109),Z7194,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z258,Z3493,Z258,Z258⟩,⟨Z1148,(R Z5136 u78 78),Z1148,Z1148⟩,⟨Z1755,Z6144,Z1755,Z1755⟩,⟨(R u113 Z2603 113),Z7492,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z372,Z3707,Z372,Z372⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R Z5335 u48 48) u112 112),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨(R Z1969 u54 54),(R Z6472 u88 88),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u118 (R u86 Z2779 86) 118),(R Z7691 u92 92),(R u118 (R u86 Z2779 86) 118),(R u118 (R u86 Z2779 86) 118)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4300,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1412,(R (R Z5627 u48 48) u112 112),Z1412,Z1412⟩,⟨Z2175,(R Z6823 u88 88),Z2175,Z2175⟩,Z2973⟩⟩,⟨⟨⟨Z139,(R u64 Z3266 64),Z139,Z139⟩,⟨Z989,(R (R Z4974 u48 48) u112 112),Z989,Z989⟩,⟨Z1605,(R (R Z5856 u48 48) u112 112),Z1605,Z1605⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7242,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z310,Z3545,Z310,Z310⟩,⟨Z1166,(R (R Z5203 u48 48) u112 112),Z1166,Z1166⟩,⟨(R u107 Z1828 107),(R Z6302 u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2651,(R Z7522 u92 92),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z440 65),Z3763,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1322,(R (R Z5411 u48 48) u112 112),Z1322,Z1322⟩,⟨Z2017,(R Z6544 u92 92),Z2017,Z2017⟩,⟨Z2822,(R Z7739 u92 92),Z2822,Z2822⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z4656 u48 48) u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1429,(R (R Z5682 u48 48) u112 112),Z1429,Z1429⟩,⟨(R u43 Z2223 43),Z6872,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3067,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u16 Z788 16),Z4795,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1520,(R (R (R Z5745 u48 48) u93 93) u112 112),Z1520,Z1520⟩,⟨(R u43 Z2246 43),Z7007,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z185,Z3357,Z185,Z185⟩,⟨Z1009,(R (R Z5047 u48 48) u112 112),Z1009,Z1009⟩,⟨(R u16 Z1633 16),Z5996,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2512 113),Z7403,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z343,Z3593,Z343,Z343⟩,⟨Z1206,(R Z5262 u93 93),Z1206,Z1206⟩,⟨Z1876,Z6376,Z1876,Z1876⟩,⟨Z2678,Z7598,Z2678,Z2678⟩⟩,⟨⟨(R Z507 u78 78),Z3868,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1353,Z5548,Z1353,Z1353⟩,⟨Z2055,Z6713,Z2055,Z2055⟩,(R u64 Z2857 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u45 Z3125 45),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z922 86),Z4865,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u86 Z1563 86),Z5786,(R u86 Z1563 86),(R u86 Z1563 86)⟩,⟨(R u45 Z2312 45),(R Z7134 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3451,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1064 u22 22),(R Z5113 u78 78),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128),Z6072,(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128),(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7447 u92 92),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z359,Z3656,Z359,Z359⟩,⟨Z1255,(R (R Z5303 u48 48) u112 112),Z1255,Z1255⟩,⟨(R u109 Z1918 109),(R Z6451 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u118 Z2763 118),(R (R Z7650 u88 88) u92 92),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R u107 Z554 107),Z4072,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1383,Z5584,Z1383,Z1383⟩,⟨(R Z2096 u112 112),Z6797,(R Z2096 u112 112),(R Z2096 u112 112)⟩,Z2946⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3211,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z969,(R Z4905 u78 78),Z969,Z969⟩,⟨Z1586,(R (R Z5830 u48 48) u112 112),Z1586,Z1586⟩,⟨Z2329,(R Z7205 u92 92),Z2329,Z2329⟩⟩,⟨⟨(R Z270 u22 22),Z3500,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1152,(R (R Z5146 u78 78) u93 93),Z1152,Z1152⟩,⟨Z1780,Z6173,Z1780,Z1780⟩,⟨(R u113 Z2613 113),(R (R Z7502 u88 88) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z386,Z3713,Z386,Z386⟩,⟨Z1309,(R (R Z5358 u48 48) u112 112),Z1309,Z1309⟩,⟨(R u118 Z1981 118),(R Z6496 u92 92),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨Z2795,Z7697,Z2795,Z2795⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z4452 u48 48) u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1417,(R (R Z5644 u48 48) u112 112),Z1417,Z1417⟩,⟨Z2197,(R Z6839 u92 92),Z2197,Z2197⟩,Z2979⟩⟩,⟨⟨⟨Z160,(R u64 Z3273 64),Z160,Z160⟩,⟨Z993,Z4996,Z993,Z993⟩,⟨Z1615,(R (R Z5865 u48 48) u112 112),Z1615,Z1615⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7251 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z319,Z3557,Z319,Z319⟩,⟨Z1174,(R Z5224 u93 93),Z1174,Z1174⟩,⟨Z1849,(R Z6312 u92 92),Z1849,Z1849⟩,⟨Z2660,(R Z7529 u92 92),Z2660,Z2660⟩⟩,⟨⟨Z459,Z3795,Z459,Z459⟩,⟨Z1326,(R Z5510 u93 93),Z1326,Z1326⟩,⟨Z2022,Z6572,Z2022,Z2022⟩,⟨Z2830,(R Z7754 u92 92),Z2830,Z2830⟩⟩,⟨⟨Z724,(R (R Z4697 u48 48) u112 112),Z724,Z724⟩,⟨Z1434,(R (R Z5699 u48 48) u112 112),Z1434,Z1434⟩,⟨(R u107 Z2227 107),Z6903,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3092,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4821 u48 48) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1526,(R (R Z5763 u48 48) u112 112),Z1526,Z1526⟩,⟨(R u107 Z2270 107),(R Z7085 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z189,Z3376,Z189,Z189⟩,⟨Z1019,(R Z5063 u78 78),Z1019,Z1019⟩,⟨(R u16 Z1637 16),Z6020,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2518 113),(R Z7423 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z347,Z3601,Z347,Z347⟩,⟨Z1210,Z5270,Z1210,Z1210⟩,⟨Z1882,Z6396,Z1882,Z1882⟩,⟨(R u49 Z2693 49),Z7603,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3876,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1359 u92 92),(R (R Z5561 u48 48) u112 112),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2062,(R Z6736 u88 88),Z2062,Z2062⟩,(R Z2863 u54 54)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u109 Z3143 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,Z4872,Z936,Z936⟩,⟨Z1574,(R (R Z5797 u48 48) u112 112),Z1574,Z1574⟩,⟨(R u109 Z2316 109),Z7139,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3460,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u118 (R u86 Z1128 86) 118),(R Z5125 u78 78),(R u118 (R u86 Z1128 86) 118),(R u118 (R u86 Z1128 86) 118)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6092,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2557 113),Z7454,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3672,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1278,Z5307,Z1278,Z1278⟩,⟨Z1943,(R (R Z6456 u88 88) u92 92),Z1943,Z1943⟩,⟨(R u118 Z2771 118),(R Z7655 u88 88),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z559,(R (R (R Z4169 u48 48) u78 78) u112 112),Z559,Z559⟩,⟨Z1398,(R (R (R Z5603 u48 48) u93 93) u112 112),Z1398,Z1398⟩,⟨(R Z2101 u112 112),Z6809,(R Z2101 u112 112),(R Z2101 u112 112)⟩,Z2959⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3252,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z980,(R Z4919 u78 78),Z980,Z980⟩,⟨Z1590,(R (R Z5843 u48 48) u112 112),Z1590,Z1590⟩,⟨(R u45 Z2337 45),Z7218,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u86 Z283 86),Z3508,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1156,(R (R (R Z5167 u48 48) u78 78) u112 112),Z1156,Z1156⟩,⟨(R u43 Z1789 43),(R Z6188 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2626,(R Z7506 u88 88),Z2626,Z2626⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3721,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1314,Z5380,Z1314,Z1314⟩,⟨(R u118 Z1988 118),Z6510,(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨Z2809,Z7710,Z2809,Z2809⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4569 u48 48) u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1421,(R (R (R Z5658 u48 48) u93 93) u112 112),Z1421,Z1421⟩,⟨Z2203,Z6850,Z2203,Z2203⟩,Z2986⟩⟩,⟨⟨⟨Z166,(R u64 Z3282 64),Z166,Z166⟩,⟨Z997,(R (R (R Z5007 u48 48) u93 93) u112 112),Z997,Z997⟩,⟨(R Z1619 u93 93),Z5869,(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u49 Z2492 49),Z7266,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z328,Z3569,Z328,Z328⟩,⟨Z1188,Z5232,Z1188,Z1188⟩,⟨Z1856,Z6324,Z1856,Z1856⟩,⟨Z2665,Z7534,Z2665,Z2665⟩⟩,⟨⟨Z474,Z3823,Z474,Z474⟩,⟨Z1330,(R (R Z5527 u48 48) u112 112),Z1330,Z1330⟩,⟨Z2032,Z6582,Z2032,Z2032⟩,⟨Z2834,Z7770,Z2834,Z2834⟩⟩,⟨⟨Z767,(R (R Z4708 u48 48) u112 112),Z767,Z767⟩,⟨Z1468,(R (R (R Z5712 u48 48) u93 93) u112 112),Z1468,Z1468⟩,⟨(R u107 Z2233 107),Z6950,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3102 u92 92),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z883,Z4828,Z883,Z883⟩,⟨Z1535,Z5776,Z1535,Z1535⟩,⟨(R u107 Z2277 107),(R Z7107 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z193,Z3403,Z193,Z193⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R (R Z5083 u48 48) u78 78) u112 112),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u16 Z1642 16),Z6044,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2526 49),(R Z7429 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z351,Z3613,Z351,Z351⟩,⟨Z1220,(R (R Z5280 u48 48) u112 112),Z1220,Z1220⟩,⟨Z1886,Z6420,Z1886,Z1886⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z7637 u88 88),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R u43 Z528 43),Z3882,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1363,(R (R Z5572 u48 48) u112 112),Z1363,Z1363⟩,⟨Z2078,Z6779,Z2078,Z2078⟩,(R u118 Z2878 118)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u64 Z3171 64),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z954,(R (R Z4884 u48 48) u112 112),Z954,Z954⟩,⟨Z1578,(R (R Z5808 u48 48) u112 112),Z1578,Z1578⟩,⟨(R u109 Z2321 109),(R Z7190 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z244,Z3465,Z244,Z244⟩,⟨(R u118 (R u86 Z1139 86) 118),(R Z5131 u78 78),(R u118 (R u86 Z1139 86) 118),(R u118 (R u86 Z1139 86) 118)⟩,⟨Z1742,Z6120,Z1742,Z1742⟩,⟨(R u49 Z2579 49),Z7459,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3682,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1290,(R Z5329 u93 93),Z1290,Z1290⟩,⟨(R Z1964 u54 54),(R Z6460 u88 88),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u118 (R u86 Z2775 86) 118),(R Z7673 u88 88),(R u118 (R u86 Z2775 86) 118),(R u118 (R u86 Z2775 86) 118)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4236 u48 48) u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1408 u92 92),Z5613,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6818 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2966⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3261 u128 128),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z984 u81 81),(R (R Z4932 u48 48) u112 112),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1594,Z5850,Z1594,Z1594⟩,⟨(R u109 Z2361 109),(R Z7230 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3519,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1160,(R (R (R Z5184 u48 48) u78 78) u112 112),Z1160,Z1160⟩,⟨(R u107 Z1815 107),Z6208,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2646,Z7513,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z414 1),Z3735,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1318,(R (R Z5403 u48 48) u112 112),Z1318,Z1318⟩,⟨Z1999,(R Z6536 u92 92),Z1999,Z1999⟩,⟨Z2818,(R Z7734 u92 92),Z2818,Z2818⟩⟩,⟨⟨(R u16 Z673 16),(R (R Z4604 u48 48) u112 112),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1425,Z5669,Z1425,Z1425⟩,⟨(R u43 Z2213 43),Z6860,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2990⟩⟩,⟨⟨⟨Z175,Z3321,Z175,Z175⟩,⟨Z1001,(R (R Z5016 u48 48) u112 112),Z1001,Z1001⟩,⟨Z1623,Z5964,Z1623,Z1623⟩,⟨(R u49 Z2497 49),Z7276,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z332,Z3575,Z332,Z332⟩,⟨Z1192,(R (R Z5242 u48 48) u112 112),Z1192,Z1192⟩,⟨Z1862,Z6340,Z1862,Z1862⟩,⟨Z2669,(R (R Z7568 u88 88) u92 92),Z2669,Z2669⟩⟩,⟨⟨Z483,Z3845,Z483,Z483⟩,⟨Z1339,(R (R (R Z5537 u48 48) u93 93) u112 112),Z1339,Z1339⟩,⟨Z2044,Z6608,Z2044,Z2044⟩,⟨Z2838,Z7779,Z2838,Z2838⟩⟩,⟨⟨(R Z775 u80 80),(R Z4758 u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1477,(R Z5716 u93 93),Z1477,Z1477⟩,⟨(R u107 Z2237 107),Z6986,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u107 Z3037 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31544 ok31544)
