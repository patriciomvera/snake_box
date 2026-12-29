import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s28147 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 210263) (lf 8315766725174314) (lf 3589)) (node (lf 48582309) (lf 17061789073424) (lf 48582309) (lf 48582309)) (node (lf 17070641) (lf 17481623703598) (lf 17070641) (lf 17070641)) (node (lf 65918635) (lf 8315212405953544) (lf 65918635) (lf 65918635))) (node (node (lf 40178309) (lf 21915301904) (lf 16248963387452) (lf 40178309)) (node (lf 31855040165) (lf 12802240574488) (lf 31855040165) (lf 31855040165)) (node (lf 53843653) (lf 8950598866604086) (lf 53843653) (lf 53843653)) (node (lf 64349875) (lf 8596687921632268) (lf 64349875) (lf 64349875))) (node (node (lf 23794622093) (lf 34134096948) (lf 23794622093) (lf 23794622093)) (node (lf 15718443571) (lf 8738527338591262) (lf 15718443571) (lf 15718443571)) (node (lf 111255) (lf 14045649344584) (lf 111255) (lf 111255)) (node (lf 32828013) (lf 16374323247118) (lf 32828013) (lf 32828013))) (node (node (lf 15480331) (lf 10464699887632) (lf 15480331) (lf 15480331)) (node (lf 8471209515) (lf 12804940657708) (lf 8471209515) (lf 8471209515)) (node (lf 124579) (lf 28357195790) (lf 124579) (lf 124579)) (node (lf 198949) (lf 16242534570040) (lf 198949) (lf 198949)))) (node (node (node (lf 83595) (lf 207209) (lf 8316179847344176) (lf 83595)) (node (lf 61174449) (lf 8740312165951504) (lf 61174449) (lf 61174449)) (node (lf 28642218693) (lf 17479207775284) (lf 28642218693) (lf 28642218693)) (node (lf 16524545476780) (lf 16236078462984) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 7118946179815563) (lf 16518886776856) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 6589009423) (lf 8950594840072216) (lf 6589009423) (lf 6589009423)) (node (lf 54367887) (lf 17479744651322) (lf 54367887) (lf 54367887)) (node (lf 17075377129684) (lf 15961736378380) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 47003283) (lf 17479754382394) (lf 47003283) (lf 47003283)) (node (lf 15717386773) (lf 14040012199966) (lf 15717386773) (lf 15717386773)) (node (lf 65385173) (lf 8739907902151756) (lf 65385173) (lf 65385173)) (node (lf 34291182782) (lf 21513664532) (lf 34291182782) (lf 34291182782))) (node (node (lf 40446092) (lf 10877021469712) (lf 40446092) (lf 40446092)) (node (lf 8202775085) (lf 8458291189422124) (lf 8202775085) (lf 8202775085)) (node (lf 64346853) (lf 28364535850) (lf 64346853) (lf 64346853)) (node (lf 198961) (lf 12116655366180) (lf 198961) (lf 198961)))) (node (node (node (lf 39129733) (lf 213919) (lf 6697698987634738) (lf 39129733)) (node (lf 31590275755) (lf 10878110940184) (lf 31590275755) (lf 31590275755)) (node (lf 102985) (lf 26876088372) (lf 102985) (lf 102985)) (node (lf 34288291535) (lf 11015017211916) (lf 34288291535) (lf 34288291535))) (node (node (lf 45423237) (lf 17068644167710) (lf 45423237) (lf 45423237)) (node (lf 15183667759) (lf 11840968480798) (lf 15183667759) (lf 15183667759)) (node (lf 105105) (lf 8953897938382906) (lf 105105) (lf 105105)) (node (lf 8953906156129462) (lf 16789064443918) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 14433815) (lf 42793024) (lf 14433815) (lf 14433815)) (node (lf 25683650215) (lf 12804923350060) (lf 25683650215) (lf 25683650215)) (node (lf 128723) (lf 8742244632813646) (lf 128723) (lf 128723)) (node (lf 203659) (lf 6697282644239380) (lf 203659) (lf 203659))) (node (node (lf 82591) (lf 19341007888) (lf 82591) (lf 82591)) (node (lf 8740695583) (lf 8953896059334700) (lf 8740695583) (lf 8740695583)) (node (lf 62770887) (lf 32804497468) (lf 62770887) (lf 62770887)) (node (lf 209815) (lf 15964957603876) (lf 209815) (lf 209815)))) (node (node (node (lf 52236935) (lf 12526289710096) (lf 16242520913976) (lf 52236935)) (node (lf 14645746219) (lf 20417895448) (lf 14645746219) (lf 14645746219)) (node (lf 104011) (lf 12806267106358) (lf 104011) (lf 104011)) (node (lf 29676081) (lf 6696319497816076) (lf 29676081) (lf 29676081))) (node (node (lf 14175577117830) (lf 26221245486) (lf 14175577117830) (lf 14175577117830)) (node (lf 15450532403) (lf 17475986545694) (lf 15450532403) (lf 15450532403)) (node (lf 32939281045) (lf 16520352668736) (lf 32939281045) (lf 32939281045)) (node (lf 17144231342264) (lf 6697144399978510) (lf 17144231342264) (lf 17144231342264))) (node (node (lf 5047131659050690568) (lf 27691645006) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 16255315481) (lf 23117981740) (lf 16255315481) (lf 16255315481)) (node (lf 54887) (lf 14522662278152) (lf 54887) (lf 54887)) (node (lf 215313) (lf 16240118650918) (lf 215313) (lf 215313))) (node (node (lf 10280715586651140) (lf 19359885328) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 34275686071) (lf 17066889341998) (lf 34275686071) (lf 34275686071)) (node (lf 65393381) (lf 10188751906824) (lf 65393381) (lf 65393381)) (node (lf 212301) (lf 12666679619622) (lf 212301) (lf 212301))))) (node (node (node (node (lf 9739) (lf 210267) (lf 13491852310570) (lf 9739)) (node (lf 46485129) (lf 8739487532224528) (lf 46485129) (lf 46485129)) (node (lf 38467) (lf 17482429013038) (lf 38467) (lf 38467)) (node (lf 16805844557) (lf 8174887233413128) (lf 16805844557) (lf 16805844557))) (node (node (lf 3938827) (lf 17474107508240) (lf 16799258171452) (lf 3938827)) (node (lf 31856089741) (lf 8949632767390744) (lf 31856089741) (lf 31856089741)) (node (lf 62233285) (lf 8742241411588150) (lf 62233285) (lf 62233285)) (node (lf 8813030826419378) (lf 6908250365648908) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 23798817423) (lf 16517144830006) (lf 23798817423) (lf 23798817423)) (node (lf 7126927893) (lf 14039999610910) (lf 7126927893) (lf 7126927893)) (node (lf 126663) (lf 14183088299080) (lf 126663) (lf 126663)) (node (lf 32815677) (lf 8316587600804878) (lf 32815677) (lf 32815677))) (node (node (lf 95899) (lf 10464704606224) (lf 95899) (lf 95899)) (node (lf 25684694683) (lf 14179318136876) (lf 25684694683) (lf 25684694683)) (node (lf 30724709) (lf 28358768660) (lf 30724709) (lf 30724709)) (node (lf 207141) (lf 31717382204) (lf 207141) (lf 207141)))) (node (node (node (lf 6836920372497540) (lf 203117) (lf 16241447172144) (lf 6836920372497540)) (node (lf 15967660887204) (lf 16512034332688) (lf 15967660887204) (lf 15967660887204)) (node (lf 7473132551373956) (lf 17067426214964) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 16524543891628) (lf 8386955540200456) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 9434636550935556) (lf 17476664491032) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 8468059687) (lf 8950869717981208) (lf 8468059687) (lf 8468059687)) (node (lf 32132404879) (lf 8950599403475002) (lf 32132404879) (lf 32132404879)) (node (lf 31780407) (lf 8316587332369420) (lf 31780407) (lf 31780407))) (node (node (lf 11422413333) (lf 26862454336) (lf 11422413333) (lf 11422413333)) (node (lf 8470687283) (lf 8951007962242078) (lf 8470687283) (lf 8470687283)) (node (lf 111257) (lf 8740320219015244) (lf 111257) (lf 111257)) (node (lf 33356409) (lf 6485214337452052) (lf 33356409) (lf 33356409))) (node (node (lf 10069198377858070) (lf 8947707548285968) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 16794286645) (lf 8458428628376620) (lf 16794286645) (lf 16794286645)) (node (lf 64342693) (lf 16246161070122) (lf 64342693) (lf 64342693)) (node (lf 202035) (lf 12254094320676) (lf 202035) (lf 202035)))) (node (node (node (lf 43326085) (lf 217471) (lf 13080607619122) (lf 43326085)) (node (lf 16103487915146) (lf 6415395885439000) (lf 16103487915146) (lf 16103487915146)) (node (lf 11547632701049864) (lf 27412961332) (lf 11547632701049864) (lf 11547632701049864)) (node (lf 17487022118094) (lf 11428944694284) (lf 17487022118094) (lf 17487022118094))) (node (node (lf 73231) (lf 17480961031198) (lf 73231) (lf 73231)) (node (lf 15179471377) (lf 7470927861274654) (lf 15179471377) (lf 15179471377)) (node (lf 16520376848528) (lf 14595394670656) (lf 16520376848528) (lf 16520376848528)) (node (lf 31779385) (lf 6907426000357390) (lf 31779385) (lf 31779385))) (node (node (lf 48049811) (lf 14045667956808) (lf 48049811) (lf 48049811)) (node (lf 33201942183) (lf 14591636560940) (lf 33201942183) (lf 33201942183)) (node (lf 128667) (lf 17482429036622) (lf 128667) (lf 128667)) (node (lf 220075) (lf 13076581087252) (lf 220075) (lf 220075))) (node (node (lf 18979) (lf 14587878464528) (lf 18979) (lf 18979)) (node (lf 17062723103) (lf 16803886) (lf 17062723103) (lf 17062723103)) (node (lf 16270021193) (lf 16799283079276) (lf 16270021193) (lf 16270021193)) (node (lf 219457) (lf 8175853064191012) (lf 219457) (lf 219457)))) (node (node (node (lf 43855495) (lf 21915271184) (lf 8316593237949496) (lf 43855495)) (node (lf 14642600485) (lf 20433624088) (lf 14642600485) (lf 14642600485)) (node (lf 53843595) (lf 8949636793922614) (lf 53843595) (lf 53843595)) (node (lf 32409244337) (lf 5992769489751052) (lf 32409244337) (lf 32409244337))) (node (node (lf 74257) (lf 51181614) (lf 74257) (lf 74257)) (node (lf 5516420955310679586) (lf 14177439082526) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 16796195850388) (lf 16521157978176) (lf 16796195850388) (lf 16796195850388)) (node (lf 128635) (lf 8597100506931214) (lf 128635) (lf 128635))) (node (node (lf 24870465173) (lf 16521179750484) (lf 24870465173) (lf 24870465173)) (node (lf 16257413657) (lf 7190141956287532) (lf 16257413657) (lf 16257413657)) (node (lf 120549) (lf 14518905216012) (lf 120549) (lf 120549)) (node (lf 211225) (lf 13491876431914) (lf 211225) (lf 211225))) (node (node (lf 15691169481860) (lf 8456775602826256) (lf 15691169481860) (lf 15691169481860)) (node (lf 34141467830) (lf 17067426214958) (lf 34141467830) (lf 34141467830)) (node (lf 8742248285587656) (lf 16239307053064) (lf 8742248285587656) (lf 8742248285587656)) (node (lf 210255) (lf 15965226039334) (lf 210255) (lf 210255))))) (node (node (node (node (lf 75397) (lf 220075) (lf 16790399776810) (lf 75397)) (node (lf 61165193) (lf 8739762410133520) (lf 61165193) (lf 61165193)) (node (lf 100933) (lf 17486992433198) (lf 100933) (lf 100933)) (node (lf 16805829165) (lf 6697281033626632) (lf 16805829165) (lf 16805829165))) (node (node (lf 40704651) (lf 21917362200) (lf 8601373194116200) (lf 40704651)) (node (lf 8315629705185420) (lf 14588952215576) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 16245364197516) (lf 17479207811126) (lf 16245364197516) (lf 16245364197516)) (node (lf 16271059509) (lf 8597100238495756) (lf 16271059509) (lf 16271059509))) (node (node (lf 42279565) (lf 25007259706) (lf 42279565) (lf 42279565)) (node (lf 8202250773) (lf 17063668121630) (lf 8202250773) (lf 8202250773)) (node (lf 23374409) (lf 8951425916250184) (lf 23374409) (lf 23374409)) (node (lf 33353327) (lf 8319473818849294) (lf 33353327) (lf 33353327))) (node (node (lf 49100427) (lf 8454714018508816) (lf 49100427) (lf 49100427)) (node (lf 13081846043802) (lf 23117987884) (lf 13081846043802) (lf 13081846043802)) (node (lf 28625445) (lf 14523474927652) (lf 28625445) (lf 28625445)) (node (lf 202023) (lf 16244145182788) (lf 202023) (lf 202023)))) (node (node (node (lf 9703941) (lf 209263) (lf 8386960908909616) (lf 9703941)) (node (lf 15967660886152) (lf 17474107537424) (lf 15967660886152) (lf 15967660886152)) (node (lf 101959) (lf 27669332020) (lf 101959) (lf 101959)) (node (lf 15195741743) (lf 8600947992350728) (lf 15195741743) (lf 15195741743))) (node (node (lf 9434640309819908) (lf 21918941214) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 14910510607) (lf 8740313239693336) (lf 14910510607) (lf 14910510607)) (node (lf 63282893) (lf 8739905486232634) (lf 63282893) (lf 63282893)) (node (lf 66974455) (lf 8600948529221644) (lf 66974455) (lf 66974455))) (node (node (lf 55913107) (lf 27691621440) (lf 55913107) (lf 55913107)) (node (lf 5588619561984091158) (lf 8742238190362654) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 47691) (lf 16520087396428) (lf 47691) (lf 47691)) (node (lf 33354305) (lf 11427313110036) (lf 33354305) (lf 33354305))) (node (node (lf 21650814607) (lf 6556132301101072) (lf 21650814607) (lf 21650814607)) (node (lf 5696917197384345644) (lf 8458840945240108) (lf 5696917197384345644) (lf 5696917197384345644)) (node (lf 29151847) (lf 14526162438192) (lf 29151847) (lf 29151847)) (node (lf 210231) (lf 8597240898675748) (lf 210231) (lf 210231)))) (node (node (node (lf 51726981) (lf 10877022256144) (lf 6909217538604082) (lf 51726981)) (node (lf 6588487205) (lf 7189452077160472) (lf 6588487205) (lf 6588487205)) (node (lf 52792969) (lf 17482429013044) (lf 52792969) (lf 52792969)) (node (lf 15195757161) (lf 21511567372) (lf 15195757161) (lf 15195757161))) (node (node (lf 10611335695) (lf 13424770706476) (lf 10611335695) (lf 10611335695)) (node (lf 10703752285149200) (lf 8948671500015646) (lf 10703752285149200) (lf 10703752285149200)) (node (lf 124627) (lf 17481623703616) (lf 124627) (lf 124627)) (node (lf 33485089513) (lf 11426507803662) (lf 33485089513) (lf 33485089513))) (node (node (lf 6414433838244998) (lf 26894727240) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8668024526163094) (lf 17477865593900) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 32815693) (lf 17070916956244) (lf 32815693) (lf 32815693)) (node (lf 206089) (lf 16787446986772) (lf 206089) (lf 206089))) (node (node (lf 84643) (lf 17474107497488) (lf 84643) (lf 84643)) (node (lf 8471207455) (lf 28476205102) (lf 8471207455) (lf 8471207455)) (node (lf 12674635349150792) (lf 9638996088840) (lf 12674635349150792) (lf 12674635349150792)) (node (lf 202053) (lf 8389845516341284) (lf 202053) (lf 202053)))) (node (node (node (lf 9802355207) (lf 14175560042000) (lf 8601229312710712) (lf 9802355207)) (node (lf 8199096845) (lf 17062862809112) (lf 8199096845) (lf 8199096845)) (node (lf 8247326714725514) (lf 14592978747446) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 63298225) (lf 6274519346467852) (lf 63298225) (lf 63298225))) (node (node (lf 6581131785) (lf 25007256628) (lf 6581131785) (lf 6581131785)) (node (lf 12806297306258) (lf 17475986548766) (lf 12806297306258) (lf 12806297306258)) (node (lf 42567) (lf 17074673999936) (lf 42567) (lf 42567)) (node (lf 66975475) (lf 8386131711779854) (lf 66975475) (lf 66975475))) (node (node (lf 24872563337) (lf 32263436400) (lf 24872563337) (lf 24872563337)) (node (lf 65368759) (lf 12530062748716) (lf 65368759) (lf 65368759)) (node (lf 120551) (lf 14523737072652) (lf 120551) (lf 120551)) (node (lf 218393) (lf 23664293936) (lf 218393) (lf 218393))) (node (node (lf 10351220965000198) (lf 7471888054907920) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 8740698681) (lf 27669332014) (lf 8740698681) (lf 8740698681)) (node (lf 29152811) (lf 6274106492733448) (lf 29152811) (lf 29152811)) (node (lf 218447) (lf 6274935689863210) (lf 218447) (lf 218447))))) (node (node (node (node (lf 75399) (lf 209251) (lf 8601227433662506) (lf 75399)) (node (lf 48581257) (lf 8739899849088016) (lf 48581257) (lf 48581257)) (node (lf 13578312261) (lf 24444431412) (lf 13578312261) (lf 13578312261)) (node (lf 31871310509) (lf 12662653087752) (lf 31871310509) (lf 31871310509))) (node (node (lf 44899979) (lf 26212335640) (lf 44899979) (lf 44899979)) (node (lf 6589011495) (lf 17475181248536) (lf 6589011495) (lf 6589011495)) (node (lf 11759152057324558) (lf 14593515618362) (lf 11759152057324558) (lf 11759152057324558)) (node (lf 33484557013) (lf 8316175015505932) (lf 33484557013) (lf 33484557013))) (node (node (lf 13380115) (lf 16518895689786) (lf 13380115) (lf 13380115)) (node (lf 15718443541) (lf 13765134290974) (lf 15718443541) (lf 15718443541)) (node (lf 23368217) (lf 17069306343496) (lf 23368217) (lf 23368217)) (node (lf 34291445439) (lf 8601361114520590) (lf 34291445439) (lf 34291445439))) (node (node (lf 42281613) (lf 10877016751120) (lf 42281613) (lf 42281613)) (node (lf 17205014647962) (lf 8458016311513132) (lf 17205014647962) (lf 17205014647962)) (node (lf 62247653) (lf 28363487270) (lf 62247653) (lf 62247653)) (node (lf 199979) (lf 6204153822991396) (lf 199979) (lf 199979)))) (node (node (node (lf 9710085) (lf 213369) (lf 8389847126954032) (lf 9710085)) (node (lf 5372023466279846922) (lf 10878095211544) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 60661447) (lf 32538676) (lf 60661447) (lf 60661447)) (node (lf 34288819947) (lf 6202226456402956) (lf 34288819947) (lf 34288819947))) (node (node (lf 53811851) (lf 14590448019486) (lf 53811851) (lf 53811851)) (node (lf 5444222897855681550) (lf 8953343619162136) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 105161) (lf 8742241948459066) (lf 105161) (lf 105161)) (node (lf 64874167) (lf 6695220254615566) (lf 64874167) (lf 64874167))) (node (node (lf 14588969297028) (lf 32255041600) (lf 14588969297028) (lf 14588969297028)) (node (lf 33200369331) (lf 8953894180286494) (lf 33200369331) (lf 33200369331)) (node (lf 38427) (lf 17482160601164) (lf 38427) (lf 38427)) (node (lf 32825921) (lf 12114507882516) (lf 32825921) (lf 32825921))) (node (node (lf 13078217176214) (lf 8456088408053776) (lf 13078217176214) (lf 13078217176214)) (node (lf 8740697647) (lf 8742240069410860) (lf 8740697647) (lf 8740697647)) (node (lf 64869095) (lf 25523158076) (lf 64869095) (lf 64869095)) (node (lf 205113) (lf 8386546981433380) (lf 205113) (lf 205113)))) (node (node (node (lf 10231303) (lf 26210229264) (lf 8390122273298482) (lf 10231303)) (node (lf 8199099941) (lf 11840183621656) (lf 8199099941) (lf 8199099941)) (node (lf 31325522569) (lf 17486992433204) (lf 31325522569) (lf 31325522569)) (node (lf 29679153) (lf 5992632050796556) (lf 29679153) (lf 29679153))) (node (node (lf 27824823947) (lf 16518892019756) (lf 27824823947) (lf 27824823947)) (node (lf 32258742416) (lf 21223201822) (lf 32258742416) (lf 32258742416)) (node (lf 6128983214411523140) (lf 17069842143296) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 33484550841) (lf 11701385712654) (lf 33484550841) (lf 33484550841))) (node (node (lf 7656974857) (lf 17069861826636) (lf 7656974857) (lf 7656974857)) (node (lf 7664855577) (lf 13766999697452) (lf 7664855577) (lf 7664855577)) (node (lf 111265) (lf 8953905186140272) (lf 111265) (lf 111265)) (node (lf 206093) (lf 16239850215460) (lf 206093) (lf 206093))) (node (node (lf 84517) (lf 14038120556560) (lf 84517) (lf 84517)) (node (lf 17062194735) (lf 34124359726) (lf 17062194735) (lf 17062194735)) (node (lf 65393383) (lf 9776435043336) (lf 65393383) (lf 65393383)) (node (lf 213321) (lf 6274522836128806) (lf 213321) (lf 213321)))) (node (node (node (lf 9293624183622660) (lf 16518884679696) (lf 16793084132412) (lf 9293624183622660)) (node (lf 23801976485) (lf 8456776676568088) (lf 23801976485) (lf 23801976485)) (node (lf 11687544079550476) (lf 17479207780406) (lf 11687544079550476) (lf 11687544079550476)) (node (lf 31255155) (lf 6907838048785420) (lf 31255155) (lf 31255155))) (node (node (lf 18698144586760) (lf 32255041588) (lf 18698144586760) (lf 18698144586760)) (node (lf 8527424342803602) (lf 12528183700510) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 6165082517612825622) (lf 17488066179136) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 65918651) (lf 13075775780878) (lf 65918651) (lf 65918651))) (node (node (lf 7612490269928584) (lf 17488084270200) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 95803) (lf 7190416834196524) (lf 95803) (lf 95803)) (node (lf 124651) (lf 14521858541582) (lf 124651) (lf 124651)) (node (lf 215327) (lf 16241729263666) (lf 215327) (lf 215327))) (node (node (lf 60640903) (lf 14038120562704) (lf 60640903) (lf 60640903)) (node (lf 17071673) (lf 32538670) (lf 17071673) (lf 17071673)) (node (lf 62248619) (lf 8596275067897864) (lf 62248619) (lf 62248619)) (node (lf 214357) (lf 8174891796815914) (lf 214357) (lf 214357)))))) (node (node (node (node (node (lf 5637) (lf 214359) (lf 12667216490538) (lf 5637)) (node (lf 43862665) (lf 19359891472) (lf 43862665) (lf 43862665)) (node (lf 17068593) (lf 17069842143278) (lf 17068593) (lf 17068593)) (node (lf 61707947) (lf 6274931126460424) (lf 61707947) (lf 61707947))) (node (node (lf 52769417) (lf 19359893008) (lf 16386402865212) (lf 52769417)) (node (lf 31855040141) (lf 8457051554477080) (lf 31855040141) (lf 31855040141)) (node (lf 62233291) (lf 8458292531599414) (lf 62233291) (lf 62233291)) (node (lf 65924851) (lf 6274931663331340) (lf 65924851) (lf 65924851))) (node (node (lf 38084237) (lf 13425310200886) (lf 38084237) (lf 38084237)) (node (lf 8201201189) (lf 12803061609502) (lf 8201201189) (lf 8201201189)) (node (lf 108231) (lf 8950876160432200) (lf 108231) (lf 108231)) (node (lf 32827965) (lf 16786641680398) (lf 32827965) (lf 32827965))) (node (node (lf 81563) (lf 10464701460496) (lf 81563) (lf 81563)) (node (lf 5660817894048293914) (lf 8949635451745324) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 8530729332999330) (lf 16246153730062) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 199973) (lf 16792290388024) (lf 199973) (lf 199973)))) (node (node (node (lf 99979) (lf 209257) (lf 13080339183664) (lf 99979)) (node (lf 61170313) (lf 14587888969744) (lf 61170313) (lf 61170313)) (node (lf 28641168005) (lf 24981304372) (lf 28641168005) (lf 28641168005)) (node (lf 8460567284127916) (lf 16373517940744) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 72205) (lf 17068642594840) (lf 72205) (lf 72205)) (node (lf 14911036967) (lf 7473126079240216) (lf 14911036967) (lf 14911036967)) (node (lf 62758599) (lf 8458018190561338) (lf 62758599) (lf 62758599)) (node (lf 32946899156) (lf 16236615333900) (lf 32946899156) (lf 32946899156))) (node (node (lf 7400970914441363) (lf 17480968371258) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 5552520258781471764) (lf 8950870523287582) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 56994457) (lf 14183625169996) (lf 56994457) (lf 56994457)) (node (lf 34291178686) (lf 16239310198804) (lf 34291178686) (lf 34291178686))) (node (node (lf 42018956) (lf 7469963909544976) (lf 42018956) (lf 42018956)) (node (lf 16793237045) (lf 8739766168229932) (lf 16793237045) (lf 16793237045)) (node (lf 62245573) (lf 14525355555882) (lf 62245573) (lf 62245573)) (node (lf 201009) (lf 8315628480913444) (lf 201009) (lf 201009)))) (node (node (node (lf 43324037) (lf 215421) (lf 8316180115779634) (lf 43324037)) (node (lf 31586604683) (lf 8947708622027800) (lf 31586604683) (lf 31586604683)) (node (lf 14112033289) (lf 17481623703604) (lf 14112033289) (lf 14112033289)) (node (lf 8953355324476622) (lf 5991532539160588) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 53811845) (lf 21918971934) (lf 53811845) (lf 53811845)) (node (lf 15179472401) (lf 11840970053662) (lf 15179472401) (lf 15179472401)) (node (lf 123593) (lf 17479744682042) (lf 123593) (lf 123593)) (node (lf 127609) (lf 5992632319232014) (lf 127609) (lf 127609))) (node (node (lf 40185479) (lf 51181632) (lf 40185479) (lf 40185479)) (node (lf 25683650199) (lf 13766999694380) (lf 25683650199) (lf 25683650199)) (node (lf 108187) (lf 16520355831886) (lf 108187) (lf 108187)) (node (lf 206083) (lf 8597238751192084) (lf 206083) (lf 206083))) (node (node (lf 42283665) (lf 12526286298128) (lf 42283665) (lf 42283665)) (node (lf 17062723127) (lf 17477865633836) (lf 17062723127) (lf 17062723127)) (node (lf 62770855) (lf 16246167885892) (lf 62770855) (lf 62770855)) (node (lf 211265) (lf 16239836559396) (lf 211265) (lf 211265)))) (node (node (node (lf 39657095) (lf 13424763366416) (lf 16379960391736) (lf 39657095)) (node (lf 14641550861) (lf 14176633773080) (lf 14641550861) (lf 14641550861)) (node (lf 20748875) (lf 8457055581008950) (lf 20748875) (lf 20748875)) (node (lf 63299309) (lf 8174063136557068) (lf 63299309) (lf 63299309))) (node (node (lf 14177456430730) (lf 42762286) (lf 14177456430730) (lf 14177456430730)) (node (lf 7933290003) (lf 12528165349406) (lf 7933290003) (lf 7933290003)) (node (lf 16796599297220) (lf 17070110579776) (lf 16796599297220) (lf 16796599297220)) (node (lf 8777846451450040) (lf 6908250634084366) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 9857679021583368) (lf 27700033614) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 8739121689) (lf 17477865596972) (lf 8739121689) (lf 8739121689)) (node (lf 58983) (lf 14523467587592) (lf 58983) (lf 58983)) (node (lf 216337) (lf 12117486886954) (lf 216337) (lf 216337))) (node (node (lf 5263726381305709572) (lf 17474107500560) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 34275686047) (lf 24460160046) (lf 34275686047) (lf 34275686047)) (node (lf 61197001) (lf 11703821554696) (lf 61197001) (lf 61197001)) (node (lf 215373) (lf 8316178505166886) (lf 215373) (lf 215373))))) (node (node (node (node (lf 4650039322884967428) (lf 212315) (lf 15965762910250) (lf 4650039322884967428)) (node (lf 61170343) (lf 13763255242768) (lf 61170343) (lf 61170343)) (node (lf 101059) (lf 16521157978158) (lf 101059) (lf 101059)) (node (lf 16806894157) (lf 8315624722817032) (lf 16806894157) (lf 16806894157))) (node (node (lf 11278859) (lf 11222520970264) (lf 8600956045414468) (lf 11278859)) (node (lf 31855037069) (lf 13764315349016) (lf 31855037069) (lf 31855037069)) (node (lf 53840525) (lf 16517134606390) (lf 53840525) (lf 53840525)) (node (lf 125557) (lf 8174887770284044) (lf 125557) (lf 125557))) (node (node (lf 46473871) (lf 16518894641206) (lf 46473871) (lf 46473871)) (node (lf 15717393957) (lf 14177439088670) (lf 15717393957) (lf 15717393957)) (node (lf 126615) (lf 8951013599386696) (lf 126615) (lf 126615)) (node (lf 16807942717) (lf 8386956345506830) (lf 16807942717) (lf 16807942717))) (node (node (lf 41760403) (lf 7047339124469776) (lf 41760403) (lf 41760403)) (node (lf 33738815147) (lf 14591636570156) (lf 33738815147) (lf 33738815147)) (node (lf 27576901) (lf 16246155302932) (lf 27576901) (lf 27576901)) (node (lf 208165) (lf 32791128124) (lf 208165) (lf 208165)))) (node (node (node (lf 68101) (lf 209261) (lf 16378886649904) (lf 68101)) (node (lf 15966584522888) (lf 8953342545420304) (lf 15966584522888) (lf 15966584522888)) (node (lf 8036082504795268) (lf 24997033012) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 122479) (lf 8316999112361992) (lf 122479) (lf 122479))) (node (node (lf 4830535838627795972) (lf 17480959458328) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 6319525391) (lf 8739900922829848) (lf 6319525391) (lf 6319525391)) (node (lf 16383071587470) (lf 8739768047278138) (lf 16383071587470) (lf 16383071587470)) (node (lf 33353271) (lf 8386956077071372) (lf 33353271) (lf 33353271))) (node (node (lf 9714463336047620) (lf 26894700608) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 7664854567) (lf 8740314044999710) (lf 7664854567) (lf 7664854567)) (node (lf 65385161) (lf 14595942033484) (lf 65385161) (lf 65385161)) (node (lf 33356401) (lf 11289874155540) (lf 33356401) (lf 33356401))) (node (node (lf 10069198377858062) (lf 11839089432592) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 16794286637) (lf 8739903607184428) (lf 16794286637) (lf 16794286637)) (node (lf 60132005) (lf 16383600024618) (lf 60132005) (lf 60132005)) (node (lf 211253) (lf 6697284791723044) (lf 211253) (lf 211253)))) (node (node (node (lf 51714693) (lf 21915272720) (lf 16241715607602) (lf 51714693)) (node (lf 8245948021818506) (lf 6556133374842904) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 11547632701048840) (lf 16520352668724) (lf 11547632701048840) (lf 11547632701048840)) (node (lf 17487022116046) (lf 11703822603276) (lf 17487022116046) (lf 17487022116046))) (node (node (lf 10607664651) (lf 23128205356) (lf 10607664651) (lf 10607664651)) (node (lf 15183667729) (lf 8456090287101982) (lf 15183667729) (lf 15183667729)) (node (lf 43603) (lf 16519547359296) (lf 43603) (lf 43603)) (node (lf 16271069753) (lf 8174063404992526) (lf 16271069753) (lf 16271069753))) (node (node (lf 41758343) (lf 16519569137736) (lf 41758343) (lf 41758343)) (node (lf 6697699689188502) (lf 16515789249580) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 33609585818) (lf 8742245438120020) (lf 33609585818) (lf 33609585818)) (node (lf 222127) (lf 13488899520532) (lf 222127) (lf 222127))) (node (node (lf 20003) (lf 16512031153168) (lf 20003) (lf 20003)) (node (lf 8471211567) (lf 26862446638) (lf 8471211567) (lf 8471211567)) (node (lf 12674635349150820) (lf 11013942417416) (lf 12674635349150820) (lf 12674635349150820)) (node (lf 222127) (lf 8316590553594916) (lf 222127) (lf 222127)))) (node (node (node (lf 6977933276680327) (lf 19344949264) (lf 8598068216757304) (lf 6977933276680327)) (node (lf 8200149517) (lf 12527360043032) (lf 8200149517) (lf 8200149517)) (node (lf 61710027) (lf 13768341880886) (lf 61710027) (lf 61710027)) (node (lf 63299249) (lf 6203875723856908) (lf 63299249) (lf 63299249))) (node (node (lf 2285640201) (lf 34134096942) (lf 2285640201) (lf 2285640201)) (node (lf 5516420680164066322) (lf 16513910204446) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 45651) (lf 17070915889216) (lf 45651) (lf 45651)) (node (lf 33356411) (lf 12251141530638) (lf 33356411) (lf 33356411))) (node (node (lf 21649238665) (lf 28505339988) (lf 21649238665) (lf 21649238665)) (node (lf 10981929802819608) (lf 7260510700989484) (lf 10981929802819608) (lf 10981929802819608)) (node (lf 124645) (lf 14521858017292) (lf 124645) (lf 124645)) (node (lf 213273) (lf 15965777612842) (lf 213273) (lf 213273))) (node (node (lf 85543) (lf 12526304652304) (lf 85543) (lf 85543)) (node (lf 17480431529118) (lf 24997033006) (lf 17480431529118) (lf 17480431529118)) (node (lf 120427) (lf 16789062871048) (lf 120427) (lf 120427)) (node (lf 213327) (lf 16240104994854) (lf 213327) (lf 213327))))) (node (node (node (node (lf 83589) (lf 197987) (lf 8175853869497386) (lf 83589)) (node (lf 48587429) (lf 14038133151760) (lf 48587429) (lf 48587429)) (node (lf 11428729413) (lf 33318563886) (lf 11428729413) (lf 11428729413)) (node (lf 6561611630829422636) (lf 8175024672367624) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 44898955) (lf 13424765463576) (lf 8601373730987116) (lf 44898955)) (node (lf 16241464267916) (lf 16513104904216) (lf 16241464267916) (lf 16241464267916)) (node (lf 106063) (lf 13768878751802) (lf 106063) (lf 106063)) (node (lf 16807930421) (lf 12250873095180) (lf 16807930421) (lf 16807930421))) (node (node (lf 46473869) (lf 26221248570) (lf 46473869) (lf 46473869)) (node (lf 15719494197) (lf 21238939678) (lf 15719494197) (lf 15719494197)) (node (lf 31765077) (lf 8742243827507272) (lf 31765077) (lf 31765077)) (node (lf 33349183) (lf 8389842563551246) (lf 33349183) (lf 33349183))) (node (node (lf 42284693) (lf 8736188997316624) (lf 42284693) (lf 42284693)) (node (lf 17205419664554) (lf 17477865603116) (lf 17205419664554) (lf 17205419664554)) (node (lf 30722629) (lf 28362962980) (lf 30722629) (lf 30722629)) (node (lf 207143) (lf 16248977021032) (lf 207143) (lf 207143)))) (node (node (node (lf 18092549) (lf 218023) (lf 8598067143015472) (lf 18092549)) (node (lf 87595) (lf 6062590089247768) (lf 87595) (lf 87595)) (node (lf 20746823) (lf 28476211252) (lf 20746823) (lf 20746823)) (node (lf 17074789935) (lf 8390116636153864) (lf 17074789935) (lf 17074789935))) (node (node (lf 38083211) (lf 26213908510) (lf 38083211) (lf 38083211)) (node (lf 8468057615) (lf 14588962711576) (lf 8468057615) (lf 8468057615)) (node (lf 106185) (lf 14181209250874) (lf 106185) (lf 106185)) (node (lf 65400551) (lf 8601223407130636) (lf 65400551) (lf 65400551))) (node (node (lf 40184453) (lf 27700010048) (lf 40184453) (lf 40184453)) (node (lf 5588619561984085014) (lf 16513913380894) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 47643) (lf 8953350598484044) (lf 47643) (lf 47643)) (node (lf 33350209) (lf 6204151675507732) (lf 33350209) (lf 33350209))) (node (node (lf 21650812559) (lf 11839094151184) (lf 21650812559) (lf 21650812559)) (node (lf 11126791401138220) (lf 8740315924047916) (lf 11126791401138220) (lf 11126791401138220)) (node (lf 27577895) (lf 15971284734000) (lf 27577895) (lf 27577895)) (node (lf 213303) (lf 12666411184164) (lf 213303) (lf 213303)))) (node (node (node (lf 69127) (lf 11841665259536) (lf 8175854943239218) (lf 69127)) (node (lf 8200149547) (lf 7259820821862424) (lf 8200149547) (lf 8200149547)) (node (lf 56988357) (lf 28486707252) (lf 56988357) (lf 56988357)) (node (lf 29679213) (lf 13490529011724) (lf 29679213) (lf 29679213))) (node (node (lf 10615529999) (lf 12804950881324) (lf 10615529999) (lf 10615529999)) (node (lf 10703754299202576) (lf 21220056094) (lf 10703754299202576) (lf 10703754299202576)) (node (lf 108179) (lf 14183613110336) (lf 108179) (lf 108179)) (node (lf 33485089465) (lf 6696457205206030) (lf 33485089465) (lf 33485089465))) (node (node (lf 78361) (lf 14595952257100) (lf 78361) (lf 78361)) (node (lf 8668436978551958) (lf 12530044397612) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 48719) (lf 8953901428043860) (lf 48719) (lf 48719)) (node (lf 208137) (lf 11704364717092) (lf 208137) (lf 208137))) (node (node (lf 85667) (lf 12526286301200) (lf 85667) (lf 85667)) (node (lf 17062196783) (lf 32241641518) (lf 17062196783) (lf 17062196783)) (node (lf 12674635349149768) (lf 6694669693491208) (lf 12674635349149768) (lf 12674635349149768)) (node (lf 206149) (lf 8600951750447140) (lf 206149) (lf 206149)))) (node (node (node (lf 3359904261) (lf 14590444349456) (lf 13494536666172) (lf 3359904261)) (node (lf 14645746213) (lf 20433627160) (lf 14645746213) (lf 14645746213)) (node (lf 105037) (lf 16517131436086) (lf 105037) (lf 105037)) (node (lf 63296177) (lf 6485625580573708) (lf 63296177) (lf 63296177))) (node (node (lf 9573450028423176) (lf 42762292) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 16655125669538) (lf 6556821374921758) (lf 16655125669538) (lf 16655125669538)) (node (lf 42519) (lf 32244817984) (lf 42519) (lf 42519)) (node (lf 66975467) (lf 12663458394126) (lf 66975467) (lf 66975467))) (node (node (lf 29167530633) (lf 17487010528368) (lf 29167530633) (lf 29167530633)) (node (lf 33468804761) (lf 8949360573836332) (lf 33468804761) (lf 33468804761)) (node (lf 124647) (lf 28356671500) (lf 124647) (lf 124647)) (node (lf 220441) (lf 13492681738288) (lf 220441) (lf 220441))) (node (node (lf 10351222038742022) (lf 12801182561296) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 8740698673) (lf 28476211246) (lf 8740698673) (lf 8740698673)) (node (lf 62773995) (lf 11288263542792) (lf 62773995) (lf 62773995)) (node (lf 221519) (lf 12117460672554) (lf 221519) (lf 221519))))) (node (node (node (node (lf 83591) (lf 199017) (lf 12255704933424) (lf 83591)) (node (lf 61174437) (lf 14175572106256) (lf 61174437) (lf 61174437)) (node (lf 5840188786643076100) (lf 16517131430964) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 32408717997) (lf 13074970474504) (lf 32408717997) (lf 32408717997))) (node (node (lf 53288587) (lf 13770107686936) (lf 53288587) (lf 53288587)) (node (lf 6589011471) (lf 7472851201331224) (lf 6589011471) (lf 6589011471)) (node (lf 11759152057322510) (lf 16517668307002) (lf 11759152057322510) (lf 11759152057322510)) (node (lf 17075377129684) (lf 8597649994313740) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 39660179) (lf 17068651507770) (lf 39660179) (lf 39660179)) (node (lf 8201194005) (lf 8950595645378590) (lf 8201194005) (lf 8201194005)) (node (lf 31765017) (lf 8953899817431112) (lf 31765017) (lf 31765017)) (node (lf 34291441343) (lf 11291507836948) (lf 34291441343) (lf 34291441343))) (node (node (lf 21515282572) (lf 10877018323984) (lf 21515282572) (lf 21515282572)) (node (lf 8740173365) (lf 8739491290320940) (lf 8740173365) (lf 8740173365)) (node (lf 64344805) (lf 14523476500522) (lf 64344805) (lf 64344805)) (node (lf 203051) (lf 11704338502692) (lf 203051) (lf 203051)))) (node (node (node (lf 18098693) (lf 215971) (lf 8390122004863024) (lf 18098693)) (node (lf 5372024290913567754) (lf 7258858749180952) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 54365831) (lf 34124365876) (lf 54365831) (lf 54365831)) (node (lf 34288819943) (lf 9776971914252) (lf 34288819943) (lf 34288819943))) (node (node (lf 38083205) (lf 16514593382430) (lf 38083205) (lf 38083205)) (node (lf 90673) (lf 17062863892504) (lf 90673) (lf 90673)) (node (lf 63281865) (lf 16517671477306) (lf 63281865) (lf 63281865)) (node (lf 66973415) (lf 12253578945550) (lf 66973415) (lf 66973415))) (node (node (lf 77335) (lf 32263430208) (lf 77335) (lf 77335)) (node (lf 25684176551) (lf 17475986585630) (lf 25684176551) (lf 25684176551)) (node (lf 63003) (lf 8740320487450702) (lf 63003) (lf 63003)) (node (lf 31777345) (lf 8315626333429780) (lf 31777345) (lf 31777345))) (node (node (lf 13078217176206) (lf 8737563386861584) (lf 13078217176206) (lf 13078217176206)) (node (lf 8740697631) (lf 16515792429100) (lf 8740697631) (lf 8740697631)) (node (lf 61198023) (lf 28371355708) (lf 61198023) (lf 61198023)) (node (lf 212283) (lf 8597653215539236) (lf 212283) (lf 212283)))) (node (node (node (lf 37556871) (lf 21915265040) (lf 13081412925496) (lf 37556871)) (node (lf 6051088909) (lf 8948670694709272) (lf 6051088909) (lf 6051088909)) (node (lf 61190857) (lf 33318563892) (lf 61190857) (lf 61190857)) (node (lf 29678185) (lf 6203738284902412) (lf 29678185) (lf 29678185))) (node (node (lf 27824823943) (lf 23128242220) (lf 27824823943) (lf 27824823943)) (node (lf 91699) (lf 13765120646174) (lf 91699) (lf 91699)) (node (lf 6128138514200037396) (lf 27412961344) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 33481405113) (lf 6696732083115022) (lf 33481405113) (lf 33481405113))) (node (node (lf 9855475836790792) (lf 27431598156) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 16255315509) (lf 14041878652972) (lf 16255315509) (lf 16255315509)) (node (lf 110752) (lf 17486992439408) (lf 110752) (lf 110752)) (node (lf 206095) (lf 16789606033444) (lf 206095) (lf 206095))) (node (node (lf 10277415978025988) (lf 14175560034320) (lf 10277415978025988) (lf 10277415978025988)) (node (lf 17062194719) (lf 12806265531438) (lf 17062194719) (lf 17062194719)) (node (lf 61198025) (lf 6694807132445704) (lf 61198025) (lf 61198025)) (node (lf 214345) (lf 11704606938150) (lf 214345) (lf 214345)))) (node (node (node (lf 9293625257364484) (lf 17061789058576) (lf 15969252575292) (lf 9293625257364484)) (node (lf 23801976461) (lf 8738251655375896) (lf 23801976461) (lf 23801976461)) (node (lf 11688643591178252) (lf 8458017653690422) (lf 11688643591178252) (lf 11688643591178252)) (node (lf 30729779) (lf 8174475453420556) (lf 30729779) (lf 30729779))) (node (node (lf 18698144585736) (lf 32263430196) (lf 18698144585736) (lf 18698144585736)) (node (lf 8202250803) (lf 8949358694788126) (lf 8202250803) (lf 8202250803)) (node (lf 111315) (lf 34124396608) (lf 111315) (lf 111315)) (node (lf 17488499299514) (lf 13488094214158) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 7612490269927560) (lf 34134097020) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 8471737907) (lf 7471891813004332) (lf 8471737907) (lf 8471737907)) (node (lf 120515) (lf 14522663851022) (lf 120515) (lf 120515)) (node (lf 217375) (lf 24738035768) (lf 217375) (lf 217375))) (node (node (lf 31052353159) (lf 14175560040464) (lf 31052353159) (lf 31052353159)) (node (lf 17071665) (lf 34124365870) (lf 17071665) (lf 17071665)) (node (lf 65920747) (lf 11425702497288) (lf 65920747) (lf 65920747)) (node (lf 217429) (lf 8315629286219818) (lf 217429) (lf 217429)))))) (node (node (node (node (node (lf 5639) (lf 217431) (lf 8316179042037802) (lf 5639)) (node (lf 61165221) (lf 17474107506704) (lf 61165221) (lf 61165221)) (node (lf 11263474171670576) (lf 17070110579758) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 8812479994762410) (lf 12112897269768) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 7047339141565572) (lf 26210269200) (lf 16798721298492) (lf 7047339141565572)) (node (lf 23801973389) (lf 8738526533284888) (lf 23801973389) (lf 23801973389)) (node (lf 53843597) (lf 14043233425462) (lf 53843597) (lf 53843597)) (node (lf 64874163) (lf 12113434140684) (lf 64874163) (lf 64874163))) (node (node (lf 21647138441) (lf 13770115551286) (lf 21647138441) (lf 21647138441)) (node (lf 8201201173) (lf 8949633572697118) (lf 8201201173) (lf 8201201173)) (node (lf 126675) (lf 8458432386473032) (lf 126675) (lf 126675)) (node (lf 32823901) (lf 6909212706765838) (lf 32823901) (lf 32823901))) (node (node (lf 79507) (lf 6414020422152208) (lf 79507) (lf 79507)) (node (lf 25684698795) (lf 13766999703596) (lf 25684698795) (lf 25684698795)) (node (lf 117349) (lf 16383592684558) (lf 117349) (lf 117349)) (node (lf 202021) (lf 26348652604) (lf 202021) (lf 202021)))) (node (node (node (lf 83603) (lf 199021) (lf 13492657616944) (lf 83603)) (node (lf 61174409) (lf 8951418400057360) (lf 61174409) (lf 61174409)) (node (lf 30791801541) (lf 14181197182004) (lf 30791801541) (lf 30791801541)) (node (lf 16524545464492) (lf 16785836374024) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 10346570253) (lf 21917399064) (lf 10346570253) (lf 10346570253)) (node (lf 14914708015) (lf 8739763483875352) (lf 14914708015) (lf 14914708015)) (node (lf 54365839) (lf 8739493169369146) (lf 54365839) (lf 54365839)) (node (lf 33350338772) (lf 16374054811660) (lf 33350338772) (lf 33350338772))) (node (node (lf 76309) (lf 26862452771) (lf 76309) (lf 76309)) (node (lf 5552520258781464596) (lf 8739901728136222) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 111305) (lf 8951014136257612) (lf 111305) (lf 111305)) (node (lf 34290130110) (lf 16789066016788) (lf 34290130110) (lf 34290130110))) (node (node (lf 81439) (lf 8736601314180112) (lf 81439) (lf 81439)) (node (lf 16793237037) (lf 14041891248172) (lf 16793237037) (lf 16793237037)) (node (lf 62245541) (lf 14526160865322) (lf 62245541) (lf 62245541)) (node (lf 203057) (lf 8597103459721252) (lf 203057) (lf 203057)))) (node (node (node (lf 51712645) (lf 219517) (lf 8386548860481586) (lf 51712645)) (node (lf 12804953031818) (lf 11840163174424) (lf 12804953031818) (lf 12804953031818)) (node (lf 11547632701049924) (lf 16520084232244) (lf 11547632701049924) (lf 11547632701049924)) (node (lf 17487022118118) (lf 6202638773266444) (lf 17487022118118) (lf 17487022118118))) (node (node (lf 53828237) (lf 26213939230) (lf 53828237) (lf 53828237)) (node (lf 8737020433) (lf 6415396690745374) (lf 8737020433) (lf 8737020433)) (node (lf 103057) (lf 14045636759616) (lf 103057) (lf 103057)) (node (lf 31780457) (lf 11289068849166) (lf 31780457) (lf 31780457))) (node (node (lf 48050839) (lf 34134096960) (lf 48050839) (lf 48050839)) (node (lf 33201942195) (lf 14041878649900) (lf 33201942195) (lf 33201942195)) (node (lf 128715) (lf 8953350866919502) (lf 128715) (lf 128715)) (node (lf 208131) (lf 12664263700500) (lf 208131) (lf 208131))) (node (node (lf 82585) (lf 12801165253648) (lf 82585) (lf 82585)) (node (lf 8740691487) (lf 24441808942) (lf 8740691487) (lf 8740691487)) (node (lf 8671741968485542) (lf 16386429344872) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 213313) (lf 16377276037156) (lf 213313) (lf 213313)))) (node (node (node (lf 43851399) (lf 12801167619088) (lf 16792278825016) (lf 43851399)) (node (lf 8200149541) (lf 16513104895000) (lf 8200149541) (lf 8200149541)) (node (lf 54368971) (lf 8738530559816758) (lf 54368971) (lf 54368971)) (node (lf 32409246385) (lf 8314800625960972) (lf 32409246385) (lf 32409246385))) (node (node (lf 14177456430726) (lf 51150894) (lf 14177456430726) (lf 14177456430726)) (node (lf 15450533427) (lf 12803044304926) (lf 15450533427) (lf 15450533427)) (node (lf 14872050501780) (lf 27681397824) (lf 14872050501780) (lf 14872050501780)) (node (lf 17144228196536) (lf 8174888038719502) (lf 17144228196536) (lf 17144228196536))) (node (node (lf 9857679021582344) (lf 17482438736974) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 16257413685) (lf 12530047020076) (lf 16257413685) (lf 16257413685)) (node (lf 6381115388755739682) (lf 14523736024072) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 220433) (lf 12667242704938) (lf 220433) (lf 220433))) (node (node (lf 45435525) (lf 12526288923664) (lf 45435525) (lf 45435525)) (node (lf 34275683999) (lf 24981304366) (lf 34275683999) (lf 34275683999)) (node (lf 65397481) (lf 21510518792) (lf 65397481) (lf 65397481)) (node (lf 216397) (lf 13078997006374) (lf 216397) (lf 216397))))) (node (node (node (node (lf 69253) (lf 221531) (lf 16240641865770) (lf 69253)) (node (lf 48582281) (lf 8950593766330384) (lf 48582281) (lf 48582281)) (node (lf 102083) (lf 17074673999918) (lf 102083) (lf 102083)) (node (lf 16806894125) (lf 8385993467518984) (lf 16806894125) (lf 16806894125))) (node (node (lf 11279883) (lf 13421544225816) (lf 8390129521055848) (lf 11279883)) (node (lf 12117892221068) (lf 14039194304536) (lf 12117892221068) (lf 12117892221068)) (node (lf 62233229) (lf 8953347645694006) (lf 62233229) (lf 62233229)) (node (lf 16808995413) (lf 8315625259687948) (lf 16808995413) (lf 16808995413))) (node (node (lf 21647137417) (lf 17479217511478) (lf 21647137417) (lf 21647137417)) (node (lf 15717393941) (lf 14589757521950) (lf 15717393941) (lf 15717393941)) (node (lf 16934037458070) (lf 8740319682144328) (lf 16934037458070) (lf 16934037458070)) (node (lf 6849877879488034876) (lf 8316999917668366) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 49102491) (lf 7188076613873680) (lf 49102491) (lf 49102491)) (node (lf 25145726619) (lf 16515789258796) (lf 25145726619) (lf 25145726619)) (node (lf 27576869) (lf 28364587050) (lf 27576869) (lf 27576869)) (node (lf 197927) (lf 16380778830910) (lf 197927) (lf 197927)))) (node (node (node (lf 3412485) (lf 197999) (lf 16791205083184) (lf 3412485)) (node (lf 15967658264712) (lf 17061790150672) (lf 15967658264712) (lf 15967658264712)) (node (lf 8036632260609156) (lf 26862452788) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 17075330639) (lf 8319473013542920) (lf 17075330639) (lf 17075330639))) (node (node (lf 9434640309819914) (lf 21918935070) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 14910510631) (lf 14176645848088) (lf 14910510631) (lf 14910510631)) (node (lf 54368969) (lf 14043770296378) (lf 54368969) (lf 54368969)) (node (lf 31247927) (lf 8319473550413836) (lf 31247927) (lf 31247927))) (node (node (lf 9716666117399556) (lf 27423184960) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 8470687271) (lf 14589768017950) (lf 8470687271) (lf 8470687271)) (node (lf 56988313) (lf 8951426453121100) (lf 56988313) (lf 56988313)) (node (lf 33356353) (lf 6696320571557908) (lf 33356353) (lf 33356353))) (node (node (lf 10069198377856014) (lf 11839091005456) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 16793233965) (lf 14179330202668) (lf 16793233965) (lf 16793233965)) (node (lf 8601235784829092) (lf 16795916888106) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 212277) (lf 8315765919867940) (lf 212277) (lf 212277)))) (node (node (node (lf 43330181) (lf 10464705392656) (lf 16379155085362) (lf 43330181)) (node (lf 16105366963338) (lf 11840167893016) (lf 16105366963338) (lf 16105366963338)) (node (lf 52793029) (lf 17070110579764) (lf 52793029) (lf 52793029)) (node (lf 17486886587598) (lf 12116139466764) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 10607664647) (lf 26217572396) (lf 10607664647) (lf 10607664647)) (node (lf 10700453750265872) (lf 8737565265909790) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 109267) (lf 17069305270336) (lf 109267) (lf 109267)) (node (lf 31773241) (lf 8314800894396430) (lf 31773241) (lf 31773241))) (node (node (lf 48053911) (lf 17069324955720) (lf 48053911) (lf 48053911)) (node (lf 8668436978558118) (lf 17065547160620) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 24422989) (lf 16521161138260) (lf 24422989) (lf 24422989)) (node (lf 198921) (lf 16237689075732) (lf 198921) (lf 198921))) (node (node (lf 22051) (lf 17061789064208) (lf 22051) (lf 22051)) (node (lf 8471211551) (lf 27400366126) (lf 8471211551) (lf 8471211551)) (node (lf 12674084653025352) (lf 5990982246471688) (lf 12674084653025352) (lf 12674084653025352)) (node (lf 198981) (lf 8598065532402724) (lf 198981) (lf 198981)))) (node (node (node (lf 70153) (lf 26210238480) (lf 8319479455993912) (lf 70153)) (node (lf 14645748269) (lf 20417898520) (lf 14645748269) (lf 14645748269)) (node (lf 54367883) (lf 14043220836406) (lf 54367883) (lf 54367883)) (node (lf 63298281) (lf 11426239368204) (lf 63298281) (lf 63298281))) (node (node (lf 6581132813) (lf 34142485550) (lf 6581132813) (lf 6581132813)) (node (lf 25146779283) (lf 17063668115486) (lf 25146779283) (lf 25146779283)) (node (lf 45639) (lf 28486707264) (lf 45639) (lf 45639)) (node (lf 32831035) (lf 6697281838933006) (lf 32831035) (lf 32831035))) (node (node (lf 24872563349) (lf 17074693664880) (lf 24872563349) (lf 24872563349)) (node (lf 10985779033827352) (lf 7471616935095340) (lf 10985779033827352) (lf 10985779033827352)) (node (lf 117443) (lf 14522663326732) (lf 117443) (lf 117443)) (node (lf 214297) (lf 16240655521834) (lf 214297) (lf 214297))) (node (node (lf 10347922430116870) (lf 8949356815739920) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 34141467806) (lf 17479744648238) (lf 34141467806) (lf 34141467806)) (node (lf 29153899) (lf 5992631513925640) (lf 29153899) (lf 29153899)) (node (lf 215375) (lf 16377544472614) (lf 215375) (lf 215375))))) (node (node (node (node (lf 99973) (lf 200035) (lf 8316591358901290) (lf 99973)) (node (lf 46484105) (lf 8950868644239376) (lf 46484105) (lf 46484105)) (node (lf 13576213061) (lf 34124396590) (lf 13576213061) (lf 13576213061)) (node (lf 6561189211801688108) (lf 8315762161771528) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 53287563) (lf 13425302336536) (lf 53287563) (lf 53287563)) (node (lf 16241060825228) (lf 17062862815256) (lf 16241060825228) (lf 16241060825228)) (node (lf 11759152057324614) (lf 14043757707322) (lf 11759152057324614) (lf 11759152057324614)) (node (lf 6705727369736931380) (lf 12663189958668) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 42279561) (lf 13770116599866) (lf 42279561) (lf 42279561)) (node (lf 7664323093) (lf 17475986554910) (lf 7664323093) (lf 7664323093)) (node (lf 23374361) (lf 16519550525512) (lf 23374361) (lf 23374361)) (node (lf 6885977045520137278) (lf 8600948797657102) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 42284685) (lf 10464720334864) (lf 42284685) (lf 42284685)) (node (lf 17205419664538) (lf 7191378906877996) (lf 17205419664538) (lf 17205419664538)) (node (lf 30722597) (lf 16246159497252) (lf 30722597) (lf 30722597)) (node (lf 208167) (lf 16798732839016) (lf 208167) (lf 208167)))) (node (node (node (lf 9705989) (lf 205173) (lf 8317004481071152) (lf 9705989)) (node (lf 5370334616419582986) (lf 10878090492952) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 60658375) (lf 32241647668) (lf 60658375) (lf 60658375)) (node (lf 6597710796861000750) (lf 5780013988191244) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 23257750155) (lf 13765814292510) (lf 23257750155) (lf 23257750155)) (node (lf 14914706983) (lf 8742237385056280) (lf 14914706983) (lf 14914706983)) (node (lf 123599) (lf 8951011720338490) (lf 123599) (lf 123599)) (node (lf 65400503) (lf 6202639041701902) (lf 65400503) (lf 65400503))) (node (node (lf 55915157) (lf 28476212800) (lf 55915157) (lf 55915157)) (node (lf 25684176563) (lf 8953344424468510) (lf 25684176563) (lf 25684176563)) (node (lf 42571) (lf 17069843214412) (lf 42571) (lf 42571)) (node (lf 32830065) (lf 11702191019028) (lf 32830065) (lf 32830065))) (node (node (lf 25677872783) (lf 7259819748120592) (lf 25677872783) (lf 25677872783)) (node (lf 97855) (lf 14591647066156) (lf 97855) (lf 97855)) (node (lf 29150759) (lf 16246162642992) (lf 29150759) (lf 29150759)) (node (lf 214327) (lf 8175440747327524) (lf 214327) (lf 214327)))) (node (node (node (lf 3936775) (lf 13423421184016) (lf 8316592432643122) (lf 3936775)) (node (lf 6588487181) (lf 8456089481795608) (lf 6588487181) (lf 6588487181)) (node (lf 61182661) (lf 17074673999924) (lf 61182661) (lf 61182661)) (node (lf 29679209) (lf 15964430192652) (lf 29679209) (lf 29679209))) (node (node (lf 10615537167) (lf 13425307579436) (lf 10615537167) (lf 10615537167)) (node (lf 46488209) (lf 12528165346334) (lf 46488209) (lf 46488209)) (node (lf 109141) (lf 14595931543616) (lf 109141) (lf 109141)) (node (lf 33484559065) (lf 8314938333350926) (lf 33484559065) (lf 33484559065))) (node (node (lf 3361483273) (lf 14595960645708) (lf 3361483273) (lf 3361483273)) (node (lf 94777) (lf 12804923353132) (lf 94777) (lf 94777)) (node (lf 65119) (lf 17483234342996) (lf 65119) (lf 65119)) (node (lf 199949) (lf 12116681580580) (lf 199949) (lf 199949))) (node (node (lf 87715) (lf 19344156688) (lf 87715) (lf 87715)) (node (lf 17062196767) (lf 33317480494) (lf 17062196767) (lf 17062196767)) (node (lf 33483510503) (lf 5780013451320328) (lf 33483510503) (lf 33483510503)) (node (lf 209221) (lf 8390120394250276) (lf 209221) (lf 209221)))) (node (node (node (lf 9804456457) (lf 14594739316752) (lf 15968447265852) (lf 9804456457)) (node (lf 14641547789) (lf 17475181242392) (lf 14641547789) (lf 14641547789)) (node (lf 14649952781) (lf 17066889347126) (lf 14649952781) (lf 14649952781)) (node (lf 16593399697584) (lf 11701117277196) (lf 16593399697584) (lf 16593399697584))) (node (node (lf 18693983049736) (lf 27423184948) (lf 18693983049736) (lf 18693983049736)) (node (lf 16654588003474) (lf 12528167971870) (lf 16654588003474) (lf 16654588003474)) (node (lf 36375) (lf 17486992433216) (lf 36375) (lf 36375)) (node (lf 66975419) (lf 6697694155796494) (lf 66975419) (lf 66975419))) (node (node (lf 6484940155332744) (lf 33337178232) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 65368729) (lf 12804924929068) (lf 65368729) (lf 65368729)) (node (lf 118467) (lf 16246153205772) (lf 118467) (lf 118467)) (node (lf 210207) (lf 16241460828208) (lf 210207) (lf 210207))) (node (node (lf 48057991) (lf 8949631693648912) (lf 48057991) (lf 48057991)) (node (lf 17071677) (lf 32241647662) (lf 17071677) (lf 17071677)) (node (lf 65919723) (lf 8174062599686152) (lf 65919723) (lf 65919723)) (node (lf 211285) (lf 6697148158074922) (lf 211285) (lf 211285))))) (node (node (node (node (lf 99975) (lf 201065) (lf 8597242509288496) (lf 99975)) (node (lf 61164169) (lf 8951006083193872) (lf 61164169) (lf 61164169)) (node (lf 5840189336398889988) (lf 17066889342004) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 31869737645) (lf 13487288907784) (lf 31869737645) (lf 31869737645))) (node (node (lf 44906123) (lf 14044985595928) (lf 44906123) (lf 44906123)) (node (lf 14911036971) (lf 8739488605966360) (lf 14911036971) (lf 14911036971)) (node (lf 6020685853350202382) (lf 17067426218042) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 33350345956) (lf 13075507345420) (lf 33350345956) (lf 33350345956))) (node (node (lf 47000211) (lf 25007290426) (lf 47000211) (lf 47000211)) (node (lf 15719492133) (lf 7473126884546590) (lf 15719492133) (lf 15719492133)) (node (lf 111317) (lf 17481623730248) (lf 111317) (lf 111317)) (node (lf 34290392767) (lf 11703824700436) (lf 34290392767) (lf 34290392767))) (node (node (lf 42022036) (lf 6414432739015696) (lf 42022036) (lf 42022036)) (node (lf 8740173357) (lf 13767013339180) (lf 8740173357) (lf 8740173357)) (node (lf 61196997) (lf 14523744937002) (lf 61196997) (lf 61196997)) (node (lf 208171) (lf 6696735035905060) (lf 208171) (lf 208171)))) (node (node (node (lf 18106885) (lf 199555) (lf 8601228238968880) (lf 18106885)) (node (lf 5372024291182003210) (lf 8455127409114136) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 60657287) (lf 16519547359284) (lf 60657287) (lf 60657287)) (node (lf 34288819919) (lf 6694807669316620) (lf 34288819919) (lf 34288819919))) (node (node (lf 45425293) (lf 16518888349726) (lf 45425293) (lf 45425293)) (node (lf 6589012497) (lf 8953893374980120) (lf 6589012497) (lf 6589012497)) (node (lf 53842577) (lf 8953348182564922) (lf 53842577) (lf 53842577)) (node (lf 66973367) (lf 12665895809038) (lf 66973367) (lf 66973367))) (node (node (lf 8139287) (lf 33328787520) (lf 8139287) (lf 8139287)) (node (lf 25684176535) (lf 23099104300) (lf 25684176535) (lf 25684176535)) (node (lf 6237280849675981850) (lf 14596210468942) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 197891) (lf 6486176410133524) (lf 197891) (lf 197891))) (node (node (lf 13078081645710) (lf 11839109879824) (lf 13078081645710) (lf 13078081645710)) (node (lf 17062723131) (lf 8953346303516716) (lf 17062723131) (lf 17062723131)) (node (lf 61197991) (lf 31730751548) (lf 61197991) (lf 61197991)) (node (lf 203069) (lf 13078728570916) (lf 203069) (lf 203069)))) (node (node (node (lf 39654023) (lf 19344943120) (lf 13493731358776) (lf 39654023)) (node (lf 14641550885) (lf 20414749720) (lf 14641550885) (lf 14641550885)) (node (lf 61182601) (lf 17488066179124) (lf 61182601) (lf 61182601)) (node (lf 15195230769) (lf 6485213263710220) (lf 15195230769) (lf 15195230769))) (node (node (lf 10877042234502) (lf 26217609260) (lf 10877042234502) (lf 10877042234502)) (node (lf 7933291059) (lf 17063668112414) (lf 7933291059) (lf 7933291059)) (node (lf 6128983214411523092) (lf 17482160576576) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 17144231350488) (lf 8315213211259918) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 9857674860046344) (lf 16520374444110) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8739122713) (lf 14179318130732) (lf 8739122713) (lf 8739122713)) (node (lf 52837) (lf 17488066181240) (lf 52837) (lf 52837)) (node (lf 211217) (lf 11704633152550) (lf 211217) (lf 211217))) (node (node (lf 10280715588487714) (lf 16512031156240) (lf 10280715588487714) (lf 10280715588487714)) (node (lf 17062190623) (lf 24444431406) (lf 17062190623) (lf 17062190623)) (node (lf 33483510501) (lf 8313288260590600) (lf 33483510501) (lf 33483510501)) (node (lf 216393) (lf 12116923801638) (lf 216393) (lf 216393)))) (node (node (node (lf 40178311) (lf 17061789074960) (lf 16244131530812) (lf 40178311)) (node (lf 31856089771) (lf 12527378394136) (lf 31856089771) (lf 31856089771)) (node (lf 11688645605233676) (lf 8739492632498230) (lf 11688645605233676) (lf 11688645605233676)) (node (lf 64875251) (lf 8315212942824460) (lf 64875251) (lf 64875251))) (node (node (lf 19499129481) (lf 33328787508) (lf 19499129481) (lf 19499129481)) (node (lf 7664330277) (lf 12803045880862) (lf 7664330277) (lf 7664330277)) (node (lf 111303) (lf 7473132521691208) (lf 111303) (lf 111303)) (node (lf 32831085) (lf 15962004813838) (lf 32831085) (lf 32831085))) (node (node (lf 79387) (lf 34142485628) (lf 79387) (lf 79387)) (node (lf 8471737899) (lf 8457054238831660) (lf 8471737899) (lf 8471737899)) (node (lf 120483) (lf 14523469160462) (lf 120483) (lf 120483)) (node (lf 218399) (lf 13493755480120) (lf 218399) (lf 218399))) (node (node (lf 15829951136902) (lf 14587878473744) (lf 15829951136902) (lf 15829951136902)) (node (lf 8740172337) (lf 17069305270318) (lf 8740172337) (lf 8740172337)) (node (lf 62772939) (lf 6204150064894984) (lf 62772939) (lf 62772939)) (node (lf 218453) (lf 8385998030921770) (lf 218453) (lf 218453)))))) (node (node (node (node (node (lf 9735) (lf 221527) (lf 13079533877290) (lf 9735)) (node (lf 48587431) (lf 7261743893483536) (lf 48587431) (lf 48587431)) (node (lf 35395) (lf 27681397806) (lf 35395) (lf 35395)) (node (lf 121453) (lf 6697143594672136) (lf 121453) (lf 121453))) (node (node (lf 71179) (lf 17476662393872) (lf 16386939738172) (lf 71179)) (node (lf 31856089765) (lf 12802256303128) (lf 31856089765) (lf 31856089765)) (node (lf 31863445133) (lf 8458429970553910) (lf 31863445133) (lf 31863445133)) (node (lf 65922739) (lf 6697144131543052) (lf 65922739) (lf 65922739))) (node (node (lf 23794622089) (lf 14044993460278) (lf 23794622089) (lf 23794622089)) (node (lf 15719492147) (lf 13765120655390) (lf 15719492147) (lf 15719492147)) (node (lf 108183) (lf 8739907365280840) (lf 108183) (lf 108183)) (node (lf 32823869) (lf 8175850111400974) (lf 32823869) (lf 32823869))) (node (node (lf 79499) (lf 6554757911556112) (lf 79499) (lf 79499)) (node (lf 33738815155) (lf 14041878659116) (lf 33738815155) (lf 33738815155)) (node (lf 28627557) (lf 14522665423892) (lf 28627557) (lf 28627557)) (node (lf 204069) (lf 31180509244) (lf 204069) (lf 204069)))) (node (node (node (lf 99987) (lf 200045) (lf 15966568216624) (lf 99987)) (node (lf 12668049639560) (lf 8742236311314448) (lf 12668049639560) (lf 12668049639560)) (node (lf 8036632798268098) (lf 16517668303924) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 16317982808236) (lf 8316586795498504) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 9432437527680004) (lf 26212366360) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 14911036943) (lf 14039206893592) (lf 14911036943) (lf 14911036943)) (node (lf 62758543) (lf 13768892387386) (lf 62758543) (lf 62758543)) (node (lf 126583) (lf 16786373244940) (lf 126583) (lf 126583))) (node (node (lf 7120103955) (lf 26886312000) (lf 7120103955) (lf 7120103955)) (node (lf 93751) (lf 14177451154462) (lf 93751) (lf 93751)) (node (lf 127705) (lf 8458845240207436) (lf 127705) (lf 127705)) (node (lf 17557085609150) (lf 6274108103346196) (lf 17557085609150) (lf 17557085609150))) (node (node (lf 10069194215795726) (lf 10877037198352) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8740170285) (lf 8950872402335788) (lf 8740170285) (lf 8740170285)) (node (lf 64342725) (lf 15971283161130) (lf 64342725) (lf 64342725)) (node (lf 197939) (lf 6486178557617188) (lf 197939) (lf 197939)))) (node (node (node (lf 39131781) (lf 211867) (lf 8597655094587442) (lf 39131781)) (node (lf 16105367230114) (lf 11840164747288) (lf 16105367230114) (lf 16105367230114)) (node (lf 11546531175368712) (lf 17069842143284) (lf 11546531175368712) (lf 11546531175368712)) (node (lf 16524813913294) (lf 10189288777740) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 7189451020506244) (lf 17476666063902) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 15183667757) (lf 11840973199390) (lf 15183667757) (lf 15183667757)) (node (lf 123537) (lf 14183076237376) (lf 123537) (lf 123537)) (node (lf 31779433) (lf 6696319766251534) (lf 31779433) (lf 31779433))) (node (node (lf 41758355) (lf 34142485568) (lf 41758355) (lf 41758355)) (node (lf 25683644055) (lf 14179318127660) (lf 25683644055) (lf 25683644055)) (node (lf 104091) (lf 17070111649870) (lf 104091) (lf 104091)) (node (lf 209815) (lf 8597651068055572) (lf 209815) (lf 209815))) (node (node (lf 82577) (lf 19344153616) (lf 82577) (lf 82577)) (node (lf 17062723119) (lf 24979728430) (lf 17062723119) (lf 17062723119)) (node (lf 119401) (lf 16386966215788) (lf 119401) (lf 119401)) (node (lf 215361) (lf 16789594470436) (lf 215361) (lf 215361)))) (node (node (node (lf 52240007) (lf 13425300239376) (lf 8175855748545592) (lf 52240007)) (node (lf 6588484109) (lf 17062862806040) (lf 6588484109) (lf 6588484109)) (node (lf 61709003) (lf 12806282834998) (lf 61709003) (lf 61709003)) (node (lf 63299305) (lf 8596275604768780) (lf 63299305) (lf 63299305))) (node (node (lf 14177456166022) (lf 32263430190) (lf 14177456166022) (lf 14177456166022)) (node (lf 5514450355327091730) (lf 21223204894) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 16796599297172) (lf 17482429013056) (lf 16796599297172) (lf 16796599297172)) (node (lf 17143959761080) (lf 8315625528123406) (lf 17143959761080) (lf 17143959761080))) (node (node (lf 21649239701) (lf 17482447125582) (lf 21649239701) (lf 21649239701)) (node (lf 16255314457) (lf 7049404466883628) (lf 16255314457) (lf 16255314457)) (node (lf 118501) (lf 28355622920) (lf 118501) (lf 118501)) (node (lf 205077) (lf 22858987562) (lf 205077) (lf 205077))) (node (node (lf 60119717) (lf 7471613176998928) (lf 60119717) (lf 60119717)) (node (lf 25684438174) (lf 16517668303918) (lf 25684438174) (lf 25684438174)) (node (lf 65393353) (lf 13490527963144) (lf 65393353) (lf 65393353)) (node (lf 221517) (lf 13491315439654) (lf 221517) (lf 221517))))) (node (node (node (node (lf 71301) (lf 207763) (lf 16378081343530) (lf 71301)) (node (lf 61174439) (lf 7473125005498384) (lf 61174439) (lf 61174439)) (node (lf 104131) (lf 32244817966) (lf 104131) (lf 104131)) (node (lf 15195216429) (lf 12250336224264) (lf 15195216429) (lf 15195216429))) (node (node (lf 37558923) (lf 26212326424) (lf 8601235755161704) (lf 37558923)) (node (lf 16241464267940) (lf 14176633782296) (lf 16241464267940) (lf 16241464267940)) (node (lf 31863442061) (lf 17066890424374) (lf 31863442061) (lf 31863442061)) (node (lf 16808995381) (lf 8385994004389900) (lf 16808995381) (lf 16808995381))) (node (node (lf 38083209) (lf 17480967322678) (lf 38083209) (lf 38083209)) (node (lf 8202250789) (lf 16513910210590) (lf 8202250789) (lf 8202250789)) (node (lf 111193) (lf 14595405162568) (lf 111193) (lf 111193)) (node (lf 130687) (lf 8387368662370318) (lf 130687) (lf 130687))) (node (node (lf 49100435) (lf 7258445358575632) (lf 49100435) (lf 49100435)) (node (lf 33737762475) (lf 17065547169836) (lf 33737762475) (lf 33737762475)) (node (lf 28625477) (lf 14522669618212) (lf 28625477) (lf 28625477)) (node (lf 200999) (lf 15969267273796) (lf 200999) (lf 200999)))) (node (node (node (lf 5509637) (lf 205711) (lf 8316592164207664) (lf 5509637)) (node (lf 15967660887176) (lf 8953892301238288) (lf 15967660887176) (lf 15967660887176)) (node (lf 8036632797480068) (lf 27400372276) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 17075330607) (lf 8389841758244872) (lf 17075330607) (lf 17075330607))) (node (node (lf 9434640309031940) (lf 13425303909406) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 8468059663) (lf 8951007156935704) (lf 8468059663) (lf 8468059663)) (node (lf 106189) (lf 8458430507424826) (lf 106189) (lf 106189)) (node (lf 65400563) (lf 8389842295115788) (lf 65400563) (lf 65400563))) (node (node (lf 40184467) (lf 27431573568) (lf 40184467) (lf 40184467)) (node (lf 8470160935) (lf 8951420279105566) (lf 8470160935) (lf 8470160935)) (node (lf 65385113) (lf 8742244364378188) (lf 65385113) (lf 65385113)) (node (lf 33354353) (lf 8596276678510612) (lf 33354353) (lf 33354353))) (node (node (lf 5155429569463331854) (lf 6415394811697168) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 11122667829094444) (lf 8951009841290284) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 118375) (lf 28366108720) (lf 118375) (lf 118375)) (node (lf 219445) (lf 8386134664569892) (lf 219445) (lf 219445)))) (node (node (node (lf 51718789) (lf 11222518873104) (lf 16791473518642) (lf 51718789)) (node (lf 88621) (lf 7048714587756568) (lf 88621) (lf 88621)) (node (lf 61182663) (lf 27681397812) (lf 61182663) (lf 61182663)) (node (lf 123505) (lf 12665895284748) (lf 123505) (lf 123505))) (node (node (lf 6316368399) (lf 12530072972332) (lf 6316368399) (lf 6316368399)) (node (lf 10703754299202604) (lf 11840988928030) (lf 10703754299202604) (lf 10703754299202604)) (node (lf 108227) (lf 26876088384) (lf 108227) (lf 108227)) (node (lf 6777679273082794040) (lf 8385169639098382) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 48049799) (lf 26886338632) (lf 48049799) (lf 48049799)) (node (lf 8668436978558102) (lf 23117978668) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 32815701) (lf 8953351672225876) (lf 32815701) (lf 32815701)) (node (lf 200969) (lf 16375128553492) (lf 200969) (lf 200969))) (node (node (lf 26147) (lf 19359882256) (lf 26147) (lf 26147)) (node (lf 17062196791) (lf 27669325870) (lf 17062196791) (lf 17062196791)) (node (lf 12674634408839240) (lf 6202088480577544) (lf 12674634408839240) (lf 12674634408839240)) (node (lf 200005) (lf 8319476771639332) (lf 200005) (lf 200005)))) (node (node (node (lf 3359904263) (lf 14044983498768) (lf 8390123078604856) (lf 3359904263)) (node (lf 14642600461) (lf 16513104898072) (lf 14642600461) (lf 14642600461)) (node (lf 61707915) (lf 14180660314166) (lf 61707915) (lf 61707915)) (node (lf 32408720049) (lf 6204150601765900) (lf 32408720049) (lf 32408720049))) (node (node (lf 6581132809) (lf 24470383668) (lf 6581132809) (lf 6581132809)) (node (lf 32664022707) (lf 21238933534) (lf 32664022707) (lf 32664022707)) (node (lf 45591) (lf 17483234322496) (lf 45591) (lf 45591)) (node (lf 33355323) (lf 6908388073038862) (lf 33355323) (lf 33355323))) (node (node (lf 24870464137) (lf 32255047792) (lf 24870464137) (lf 24870464137)) (node (lf 48590489) (lf 8738254339730476) (lf 48590489) (lf 48590489)) (node (lf 117411) (lf 14523468636172) (lf 117411) (lf 117411)) (node (lf 217369) (lf 16790411339818) (lf 217369) (lf 217369))) (node (node (lf 10351222040579618) (lf 12801166832656) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 34141465758) (lf 26862452782) (lf 34141465758) (lf 34141465758)) (node (lf 28628523) (lf 6203737748031496) (lf 28628523) (lf 28628523)) (node (lf 216399) (lf 8175853332626470) (lf 216399) (lf 216399))))) (node (node (node (node (lf 71303) (lf 207203) (lf 8319477576945706) (lf 71303)) (node (lf 61170341) (lf 7473262444452880) (lf 61170341) (lf 61170341)) (node (lf 10353936901) (lf 12806265531444) (lf 10353936901) (lf 10353936901)) (node (lf 32408721069) (lf 8597237140579336) (lf 32408721069) (lf 32408721069))) (node (node (lf 40705675) (lf 21917368344) (lf 40705675) (lf 40705675)) (node (lf 16241464264844) (lf 20433633304) (lf 16241464264844) (lf 16241464264844)) (node (lf 11758050531118094) (lf 14181197185082) (lf 11758050531118094) (lf 11758050531118094)) (node (lf 33484564181) (lf 8175437526102028) (lf 33484564181) (lf 33484564181))) (node (node (lf 46482065) (lf 16517681700922) (lf 46482065) (lf 46482065)) (node (lf 15718443557) (lf 8739489411272734) (lf 15718443557) (lf 15718443557)) (node (lf 31765065) (lf 8953350061613128) (lf 31765065) (lf 31765065)) (node (lf 34291445487) (lf 8390117441460238) (lf 34291445487) (lf 34291445487))) (node (node (lf 40708749) (lf 8947295231422480) (lf 40708749) (lf 40708749)) (node (lf 17205419660442) (lf 7261747651579948) (lf 17205419660442) (lf 17205419660442)) (node (lf 26511909) (lf 14522670142502) (lf 26511909) (lf 26511909)) (node (lf 197931) (lf 11429460593700) (lf 197931) (lf 197931)))) (node (node (node (lf 18094597) (lf 203659) (lf 8319478382252080) (lf 18094597)) (node (lf 5372024291182269986) (lf 10878092065816) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 52792967) (lf 33317486644) (lf 52792967) (lf 52792967)) (node (lf 6597218146260130862) (lf 5991120222297100) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 45423243) (lf 14040692201502) (lf 45423243) (lf 45423243)) (node (lf 14910508559) (lf 16513108074520) (lf 14910508559) (lf 14910508559)) (node (lf 106129) (lf 8458842824288314) (lf 106129) (lf 106129)) (node (lf 66973427) (lf 10189557213198) (lf 66973427) (lf 66973427))) (node (node (lf 55913093) (lf 28505319488) (lf 55913093) (lf 55913093)) (node (lf 24878343831) (lf 17063669198878) (lf 24878343831) (lf 24878343831)) (node (lf 42523) (lf 8953900354302028) (lf 42523) (lf 42523)) (node (lf 32830017) (lf 8315214016566292) (lf 32830017) (lf 32830017))) (node (node (lf 11016497343630) (lf 7470925982226448) (lf 11016497343630) (lf 11016497343630)) (node (lf 8740697655) (lf 8951422158153772) (lf 8740697655) (lf 8740697655)) (node (lf 62771943) (lf 28366633010) (lf 62771943) (lf 62771943)) (node (lf 219447) (lf 8316178236731428) (lf 219447) (lf 219447)))) (node (node (node (lf 10228231) (lf 19344940048) (lf 8598067411450930) (lf 10228231)) (node (lf 14642600491) (lf 8737564460603416) (lf 14642600491) (lf 14642600491)) (node (lf 52791945) (lf 32244817972) (lf 52791945) (lf 52791945)) (node (lf 15195755057) (lf 16239308101644) (lf 15195755057) (lf 15195755057))) (node (node (lf 4866635141830415366) (lf 16515802652716) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 63267501) (lf 12803044301854) (lf 63267501) (lf 63267501)) (node (lf 15725791765) (lf 16520084232256) (lf 15725791765) (lf 15725791765)) (node (lf 33484559033) (lf 6204150870201358) (lf 33484559033) (lf 33484559033))) (node (node (lf 7656975881) (lf 16520106008652) (lf 7656975881) (lf 7656975881)) (node (lf 8739122741) (lf 23102253100) (lf 8739122741) (lf 8739122741)) (node (lf 48671) (lf 17074675052656) (lf 48671) (lf 48671)) (node (lf 203021) (lf 22053681188) (lf 203021) (lf 203021))) (node (node (lf 91811) (lf 13763241601040) (lf 91811) (lf 91811)) (node (lf 8470158879) (lf 32532526) (lf 8470158879) (lf 8470158879)) (node (lf 33481412297) (lf 6202225919532040) (lf 33481412297) (lf 33481412297)) (node (lf 211273) (lf 8601226628356132) (lf 211273) (lf 211273)))) (node (node (node (lf 9290325648739332) (lf 16512031163920) (lf 16243326221372) (lf 9290325648739332)) (node (lf 14645746189) (lf 12527362665496) (lf 14645746189) (lf 14645746189)) (node (lf 11688645605233732) (lf 24460165174) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 124531) (lf 6696731814679564) (lf 124531) (lf 124531))) (node (node (lf 18698144586764) (lf 27691621428) (lf 18698144586764) (lf 18698144586764)) (node (lf 16655124874386) (lf 8456777481874462) (lf 16655124874386) (lf 16655124874386)) (node (lf 60951) (lf 33318563904) (lf 60951) (lf 60951)) (node (lf 65922747) (lf 8386544028643342) (lf 65922747) (lf 65922747))) (node (node (lf 7612489329617032) (lf 17488075881592) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 33334586520) (lf 7049679344792620) (lf 33334586520) (lf 33334586520)) (node (lf 118435) (lf 14519711049742) (lf 118435) (lf 118435)) (node (lf 213279) (lf 16791216646192) (lf 213279) (lf 213279))) (node (node (lf 60649127) (lf 13763241607184) (lf 60649127) (lf 60649127)) (node (lf 8740696625) (lf 33317486638) (lf 8740696625) (lf 8740696625)) (node (lf 62248651) (lf 8314800089090056) (lf 62248651) (lf 62248651)) (node (lf 212309) (lf 6908254392180778) (lf 212309) (lf 212309))))) (node (node (node (node (lf 75403) (lf 202089) (lf 12668021796912) (lf 75403)) (node (lf 48587401) (lf 8458837187143696) (lf 48587401) (lf 48587401)) (node (lf 5840189336935760900) (lf 24460160052) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 16524545476812) (lf 15961199507464) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 53302923) (lf 16514591809560) (lf 53302923) (lf 53302923)) (node (lf 8468586023) (lf 13764328984600) (lf 8468586023) (lf 8468586023)) (node (lf 62758603) (lf 24997036090) (lf 62758603) (lf 62758603)) (node (lf 33350345940) (lf 13487825778700) (lf 33350345940) (lf 33350345940))) (node (node (lf 47001235) (lf 26221279290) (lf 47001235) (lf 47001235)) (node (lf 15719492117) (lf 8739764289181726) (lf 15719492117) (lf 15719492117)) (node (lf 56994505) (lf 7473270497516620) (lf 56994505) (lf 56994505)) (node (lf 34291182830) (lf 12665897381908) (lf 34291182830) (lf 34291182830))) (node (node (lf 42022028) (lf 6555170228419600) (lf 42022028) (lf 42022028)) (node (lf 16794286651) (lf 8950597524426796) (lf 16794286651) (lf 16794286651)) (node (lf 61196965) (lf 14524550246442) (lf 61196965) (lf 61196965)) (node (lf 219439) (lf 8315216164049956) (lf 219439) (lf 219439)))) (node (node (node (lf 37032581) (lf 201607) (lf 12668290232370) (lf 37032581)) (node (lf 25144153739) (lf 8736602387921944) (lf 25144153739) (lf 25144153739)) (node (lf 8106588688450694) (lf 17069305270324) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 34288293583) (lf 8313288797461516) (lf 34288293583) (lf 34288293583))) (node (node (lf 53813901) (lf 17064349200414) (lf 53813901) (lf 53813901)) (node (lf 8737021457) (lf 17475181279256) (lf 8737021457) (lf 8737021457)) (node (lf 123597) (lf 17067427295290) (lf 123597) (lf 123597)) (node (lf 64868023) (lf 21512091662) (lf 64868023) (lf 64868023))) (node (node (lf 14430743) (lf 33337176128) (lf 14430743) (lf 14430743)) (node (lf 33201943223) (lf 12530044394540) (lf 33201943223) (lf 33201943223)) (node (lf 108235) (lf 8951426721556558) (lf 108235) (lf 108235)) (node (lf 199939) (lf 12251946837012) (lf 199939) (lf 199939))) (node (node (lf 42286745) (lf 8948669620967440) (lf 42286745) (lf 42286745)) (node (lf 8740695599) (lf 17065548247084) (lf 8740695599) (lf 8740695599)) (node (lf 64872167) (lf 31999188028) (lf 64872167) (lf 64872167)) (node (lf 205117) (lf 13491047004196) (lf 205117) (lf 205117)))) (node (node (node (lf 43848327) (lf 26210232336) (lf 15967641958456) (lf 43848327)) (node (lf 8199099917) (lf 12802238995480) (lf 8199099917) (lf 8199099917)) (node (lf 8177644761352328) (lf 34124396596) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 29678129) (lf 11288800413708) (lf 29678129) (lf 29678129))) (node (node (lf 7258857692533894) (lf 25007256622) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 7932765715) (lf 21238930462) (lf 7932765715) (lf 7932765715)) (node (lf 29181184661) (lf 14596199980096) (lf 29181184661) (lf 29181184661)) (node (lf 17144231350456) (lf 12113702576142) (lf 17144231350456) (lf 17144231350456))) (node (node (lf 9857679021583380) (lf 17070130262094) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 16257413687) (lf 16515789252652) (lf 16257413687) (lf 16257413687)) (node (lf 54885) (lf 14521856968712) (lf 54885) (lf 54885)) (node (lf 213265) (lf 22322116646) (lf 213265) (lf 213265))) (node (node (lf 10280714512909316) (lf 17061789067280) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 25684700831) (lf 16517131430958) (lf 25684700831) (lf 25684700831)) (node (lf 33481411273) (lf 8383657005292552) (lf 33481411273) (lf 33481411273)) (node (lf 211277) (lf 6697147621204006) (lf 211277) (lf 211277)))) (node (node (node (lf 52761223) (lf 17068640497680) (lf 16381571008572) (lf 52761223)) (node (lf 23264578189) (lf 8949357889481752) (lf 23264578189) (lf 23264578189)) (node (lf 11688645605230604) (lf 13768355516470) (lf 11688645605230604) (lf 11688645605230604)) (node (lf 65923827) (lf 8385581687526412) (lf 65923827) (lf 65923827))) (node (node (lf 21647138445) (lf 42793012) (lf 21647138445) (lf 21647138445)) (node (lf 7664330261) (lf 8457052359783454) (lf 7664330261) (lf 7664330261)) (node (lf 126681) (lf 8739769926326344) (lf 126681) (lf 126681)) (node (lf 32831037) (lf 16236883769358) (lf 32831037) (lf 32831037))) (node (node (lf 15482395) (lf 5569595485728784) (lf 15482395) (lf 15482395)) (node (lf 8202774059) (lf 8738529217639468) (lf 8202774059) (lf 8202774059)) (node (lf 124611) (lf 14523737596942) (lf 124611) (lf 124611)) (node (lf 220447) (lf 15967656661048) (lf 220447) (lf 220447))) (node (node (lf 46485157) (lf 16512031162384) (lf 46485157) (lf 46485157)) (node (lf 17070649) (lf 26876088366) (lf 17070649) (lf 17070649)) (node (lf 62772907) (lf 11700580406280) (lf 62772907) (lf 62772907)) (node (lf 221525) (lf 8597104265027626) (lf 221525) (lf 221525)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5c7971a39a97218e7cdba34586aa8b882525ab639b0d38a7224b639700c82718e4c27e19962db35da2d98ddc2528dd416705980518e3c6321909f658e2c27e8b8508b3588e565c94f973e590898e1c8663f8888e3eccfb23f063838b988898dfcaae09e83513fbceda0b14fb741d8fb53becefa3fb880941bcf862024f5341b8f518decfd23eb49b726589b58ddcd228b8637321988918dbcfd23ae636b3588dc13a1c0164078e85408c27a0af4ffb3ee8edd3e5d0223fe4ecb3e58ec98d9c2b6887ceda3b04fd34238fd10b2c3aa88742b70b289de0ad63633b68f8d2eacd662ea8db98d7cd62390469b2308a951a5c69628586998d6c99634689b98d5c94e07161d3266a1d13d9c6621c18f663ddd0823dd6353265882626c634f01f818d3d8d08e3d8634b2948ab58d1c866400d08e40089f18d0cd6e35d8b05424d0923f7d0663f7633f03a82c5850cd521ada141851c7c6851633b05181ed8cdc9a22a5633303a82b93bfcf963bf632f3bc86623dad0763da4edb41d8ed98cacd663578b058c9cde63788b058c8c9a23788d118c7cdea1f18e4d273c99a27349c726689c58c6c38e2ad631785382bd8c4c27a8bb62d721b8a192eecbba8b5630f2e3a30b1aa8dc98c1c0ea223630316ea09131dcc7231d8b058bfc38a85f4eeb1b18ee98b8ca2a265a2e13fbd0223e44eeb2658a2a09e82520af8ed23b5908e4208eea3fb835229989b98bec2c618882b98bdc7be0a6a1458acc7c28ac62f30bf8dda2ab828216e879a1c18f764208eee0d4425f099825e01462ef2ab87760bf83518bac8968b9cfee3ecd0823ec4ff341d8ff18b8c9ba0afa2df3fb90823b562db2db8e3d8b5cd622ea8b063798c7238f62d306881f18b3c99a34ca1622c162cb4088ef98b1ceea4238f858b0ca4237043bf01e83bd8afca3e27262bb1b48a360b14c530498c513c6c0f23c6907a3a662b72ff8c898accdea8abcd7a39062ab2c48d8e2e542432bc8afa09085ed3b8d0223b862a71278c418a8ce2632a8c698a7cbf20498506125626f1968b6a89b62332dea2318a6cd9a2e56297366a29332a8b958a3c13a2a5628b2db8459877cb862ffa1de0fe62872fc848d415c3ae41562832f885620468471178c3ae178627f24981c13ccccb66794f0b02c85560e48f0a0f88aba2b083ba899a2753c2c3923c68f1e41e907e3c08f320ee8abe89d47671d98f0989ec0c62864f7f4178f7d89dc11a15584711d8ce0e1d8627335a8a562f38dc589bc39215a83dd89ac13212462673cb8f01898c3ae34085e9897c3ae34385e93e9d01e3e9625b2cc8c3d895e2163c062532b58af2313490f2438a95893cb3634e624b2dc8b0588fcca288f50273289025891c116057624320389ae20e623f2f68c2588ecc9e30f61672c8a1290edc3920ed503f2c6a129373c09e8594dbf36f89fe3734f4b3d2906e40f62372f98c410c7c3220c7805188cc0ca0fe4eab41f8ea988bcf363c8a1c139ece7a005622b152859d889c39619585d139fce7e00562232d28c41887cbf2124621b2d8a13332b8b95412cc022a545a788185a5217c816247885d3d3c3a284c4ee741e8f4d3a5ce963b950272f68b623098aca412907a409506b205885d3a0d05e41a47673a08f7a1d9505708ea1cd3a3ce8e415621741e8f193c8ce823c850332b28e8e40c621330fa20f2fa8bee2a5620b167a2073c6907a3d062032078a950fdcb0601483f62c1805235f829e1a943d30e88b5234083d200885e987fcd0234e61fb3c7a1f741f8f3187cc3121ca61ef0e883d187ac21206e61e720580a22d58855878c8160288b562164f2f41e8f2d877c02e12461db28086a5875e15e0d04eb34078eb1874ca3e2734fa33ab906e3e861cf34085ed414d052872d06e3c261c7301813e1254c532ff8491312cc4a2b48c51870c39a02c85560f861bf2b88c3d86eceba86dd08e3ba61b339a8e5e39d99f586bcb3a2f441cb678a12667941c7071802e07261ab39b9451869d66251381a26a061a36658e6a667612339b9a29847e11e848612739a8e5239b99e9847e126329a11d848e126848619f4ef94e203a987d866c0ae2d983e1849ccb632aa125865c30e864c13e2a5618f3408b3634d618b27d8a953eed0663ee6187165857e53261832668a3a286617f2938ab585ec3060db61772ff8c8d6d8db622866173300849185bc73285acdf237b8b05859c8162708b4e21754770679475858cbfa2fd8a9551dd46a0699475857c30a0c38051296ca5a0bc4ba74208fed2e8cba62ae8ba13f8c8c623c4e332868e322a54e933a48fe1856cdea34385ed325cbfe1264c933258ae232461572ab8a3609e86d20d6a1530b1a14f3ba908e3b4472735e87d90bdc48a12483123008c062a542eb0bd8a020ba47231c98a921c8614b2cd8bd1851c31a0dc614316e866184fc3060dc583b84f983a63a86b261b613f54a94f61ab94e160ec6c61ae983984ec12204a8a9584dcafa2b4a13302683d184bc23a17a612b0e483bd) (ReplayFast.packedGroup 6 0xd664ab8c98e3d929c2fe928c7a20d5649f024a1ed926cbb62f18b05925cb42924cbe62c1648f007817287563a3068a3a224c648b2f38dc9921c1a207a6483068834d5c6c2fe5c6647f3ea8f1521dc8762948ab60e28875320cc8231f8b0591ecb46215646738f8e42315876a919893591dc1a28f8647326ca3ca23f646f2a68fe28f289b191acdda40364673f98efe0d56403900834d918e1b60d5645f2cda14a916cae634e64572d3884d914c8d2248644f33f8d39912c8c6403644735789d1910c096214643f2d3885989dc86689d643b3588a5e2f286ea37264378578339418c86641864333588dc990bcd6238f642b2f08b05909cb5641a640327a892d8efc79a0bfa3ad8e8ca720d362eb2f98c458a8cbca36f57232098a9a8ba89b55c6c7aa8df571702588554d9cd0e84b487721d93662878ab54d9d3665c588765c2ca3a2ad56af09e81a20ae958f3b6a3f5526c11e06353675c888768e893665268a9e5c6970a5ab8252349970e8a88ff609ea3be3b1958e06481ea0c181460cf570b8e8936652680ea26197095c6d7225c6a42690063fb21981a28fea3f58a8e2a226e642721da17d8fecfb6224639f094a2a25c357132928ab55c3ca9e0948d2626e48775c8949a8e7970a28ca3a24d980ea21d970e5c58ab225a83825c4958e21981a209ea3f63ed8eda22382ba5c9c82209288e15c7c9ea0b1570f2a797265c78d1a526a39e5c28a3221da3a24d9897e25a83825c39712563882621981a209e89b23fca3f55c9ca9e21d8bca265949a8e7970a28ca3a24d98ab225a83825c997125638d4e2a98866068827a8fe64232a289218fcc3ee35f8b898e7c98621d5c5735a8dc95c9d49a8e78dca09fa3f121dd71a5c8887690056eb02d8109418c1a241848770e088755b2c7c6422cdea3904877526a3a24d996ca5c280ea5c88ab25c6958e09e908a5c4895e5c38c4a3058aa239597263589c565c5899a5aba3c65ba87467109082042887602e8a198f1c31237aa3c5715d70e526970a28ca3a24d980ea2ac89aa209a39e2e38bc28ff884e3459c561128dc1422d49a09e96ca5c28a328e8936603a97222ac971a21981a28fd908a3ed8eda224a30e0b156cb5c8971a90083822f389665c489725c388c65c88aa25c68c163128ab28e89366526958e09e81a24228dca36ea39e1b8971634b96ca395972637aa41d5b2d6ae5b297225ba85e616e8746825641f3908e3e1da8c560d68932906cfde3bd62d7031a2d58e7d49a8e78dc9905c2528b864138b782b5903e13a06349f327c8fba224501f4079039902c71e2a564070208109900ce6a5c763ff225a2e626c63fb3a2a3f73bc8fda41863f31b896c98fbc9ea22363eb01f818e00b8109254e162254881d8f9c27e1b082c58f8c86624b63df40490398f6c08a21463d72d08c4141ec29e41e63d342489298f3c82626d88ee8f2cfca3fd63c738f893e2a563832a688268e089b58e8e3c2263a3a13ecc88a3ec88ed8f0ca4e8c6428f0a3805188fca562f3a23e22f63bf09d827a85e958d8eecb4e2154d4b318893534fcd4a2b58d3d8edc8c624b639b29c892d8e3c28e0914e878588c8d2b2ce862b262cf2ce88558a8e2de0ae62870288b5687b6277231892988fca1237161df8b789b5423c9062a55083020808a238507f0308a1941ec292014507723b892a3f48fbd419cd2e8b350632a9a3990bdc3aa0bd4eeb2ab8ee9417cb628a8505b18fa38d0efcb2e0ef504f2c3a23d411c3aa8a1502f0e5a27540ac3aa87743572ab83550f6c3960f645d70e785d5174c39e17445cf0e785cd0f8c3960f843df0e583dd11cc39a11c446b0e6846911dc39a11d446f0e6846d11ec39a11e4837203883520ec80e20e483f203883d0eec3920ee43c70e483c524bcaa624b49bb26589b926cc99626c435f2ab835d0d3caae0d3435b2ab835938acaaa38a493b2a9893924dcaa624d492b2a9892924ccaa624c43c30e483c1404d07e4044e7f41f8e7d3e7d07e3e74f0741f8f05407d07e4134fcb4198fc93b1d0663b14e8b41d8e89402d0824024fc34208fc13d6d0823d6500f423900d3e0cf82418501b3e090453eacf823ea4eb74078eb53a8d01e3a84f734178f713b3d05e3b34e7b41e8e79405d07a4164acb40b8ac9404d02a2b24a7b4068a79403d01229e500b4058a7927cd00a27c500740389f13a2d00627c40173a280158eccb660f9c3960f963af0a083532ab83518eac03e17b63a7340823e19b85e98afc99a8af62330e9a2318a0c39a8a0626b0eaa26989cc6e289c4c530ea8c51873c3ae87361732e1a175856c3aa85c4d130eba159325c3aa325484f205884d216c81621649d32688d11091c9a609143fb0e983f9122c3aa12249cb26689d1238c99a272481f20788e1214c8162144857205885521fc81a21f449b0ea8499123c3aa12344970ea8495124c3aa12445ef0eb85ed17cc3ae17c45eb0eb85e9179c3ae179612f0eba12d8c8cd6e8c8629f0eaa29d871c3aa87163a3)) (q (ReplayFast.packedGroup 6 0x206c81a2678a19291c03e269a55109ae5c2291a3ba09a66e374889ae72248db0c388da05066df0eb83a61a866db28289a217b86a19b5e04a81689ae79c55f71dd95f59b4c9962a690095c8cb925c8646b0bfa4699b3d186462805109ac26a27362f32b4a2f19b2cd7a35b85e9940ca9a94042970a5823601455f71db877a57d4c2b13a8c298b8cd268b866c704c84898e7ca2a8e7572328897218e0ca228e04d9f28d8d9d311cbf231165fb18ca5f9950c4a295064b30a0a4b194ae52a1e7ce1e1e763e728da3e59a2cb4e9a2636b293a3695c3ca2a5c343bf0e483bd9b0ca3a23866bf0e2a3490dfc3060df8339403cd7635ba32631d8e45254e1b62ab8dda8bb82fe279900d04dc13625450772319075367cd521b08d9d037c0ea03766ab2058afe2b6a6a99aee0c274a88ea82e66b79ada6ba189863a7db66bb830a11218b9f859ade0e27eb861e84466b30cba5a99abca3a27166ab34e89c59a9cc6231691d99a8c3b296a84e60d8669f1c48a959a6e5c614765c3291a5c1826ca422384a5f297899e2068d6a0a28a19311c4fa311608b0c48a957dcc2a22865f5f7d7a08a7dc8606831608b17e85f67e25f5f7d7a08a187a0999a5d25e209926d9a4c6d2963668f9768c3e2fa8e3d9a2c9c2216642b2eca42992dca4e358a4b59a1e6865a3819e4da668706a81a24d5668304ca4e199fc01a00b818d217c0962d1885d99ec1a65934507049850599dc3ae0ea8731274c9d22c166733028b05866c396866666f9598b9599ac126122666708481c5998c2fe8df4f7b3c48ea203b4f533a88f11174cf7a3d485d1997d61a209960d4fad3521dd93e998ce63258a665b1ea98c1995cc5a60366531ee9941993d7e2068938d992c1d6053664707580aa03b664332b859d98fe2569874d2b2ca8cf634a663b1e487861de95e598dc0ae98566331e6994198bc65a0f7662b02b83e5989e2560ee656b2c68cae2d8a56a0ee662332b8b622e6661f02c856e985661b2da83e5309cbda3298e0e30966172da83e1984cc322c1660f04781bd982c13232566072e6a6034068f2997fc06a0ed65fb188862a7e34fa301b88363e8815197dc06284a65f32fc84fa89a4c2b2c8a5e64148c2997bcb622c6a56a97965eb2f98b86331894e32365e701aa129978c8ae87965df2ae8ac230a5e7b9779e7a18d9f4d977c60a1819e51976cbe630f65d722c8b3a022885991cca2291c65d32cc8b4236e50272c39025973c18a0d065cb7429f4213aa051971c48e126812614b65c309a88e196fc8822f465bb0cc88e196bdf4a1389d2196ae5ae96a9cea12e9cbd96ac4c696a65af7519f8612da0190d8c36212f84e27cf436373e84b2732412f0d8812e06e519796b919596dcd9a74a65b396c87021bda01596ce0ea1bfa02596bd19e16e91a596ac4ea7cd65a72ff848d968dd4e3639d4106dce463928d768c941b306d81b2014659f02680a2238659b2b48c8d965c3120d04a6b3bd8fde3bc8aae29a659328d8b9203a82c63fe889529ac1a22198e8a29a892d963ca360af658b0c4833d961cb4234e65831798d0e3428e4195fcd3a2d388e195ec2460146577023809623863d33198866231a3d238a53671cb93661c865738d08e49942c092942656f04781c195acb9a959d01a3c5638f0c683758bccaf235041771d1a2f1059c176059614391f88350c5c3168e34f6f1e6828285082fe3dba2ca0d765630c18339957cb9a03ca55b3a89041955c8c624c63bf850a54e8ef62e3094a2e1571c27e09e95c50a3c2960a35e831819e818d1caa68d1488b3ed8d8e22249f32a9886627c61430a0a141936c25293665530c2881e2a5654f8b28f6d952c1aa937e4de0d764732a6882691c61431e6a1418b8ca9e8b85d830779d818c5c2828c5a3ad946c8669464eaf8728ead94fe53e953a54a7f984e2737654f12884ce1329ce9952c4b212d9d0994fe53e7d09cb612f9f3194fe53e72c84d67cd654712884d2132a019950c4b212ea05194fc4aa1299cbd94ec2360a865378169d2212f9ffd8e5c01a8e56533026a52f2d4a1ed94ae52a1ee87a6579652b56a87aa5ed479f94a879e1ed95ad94ac7ae1e587b25826527007803e09c652309ea3168df651f02790698f3ca9a231a38232da3cd946c0ea5ab49bb2a689b922dc8b62278a192dccb762dc8a19945cb5235065132a688fa8f289b91d9c7660ee650b2d2a509943ca9a8b8650b145a1ed941c27e0af650320989b593fcd0a84b64fb340a12d93dc72a8568721936ca9e93664f3209a46d141c5060b262bf0238271211c84609ba2bd93bc1aa90764db09f8d2693664eb0078109939ca228f3503304c8051037c58607c401740c80de00564e32ff8491888cbf288864df9068935936c6b28b864d72d38d418bec2ba8be82c617f8705934c2521ac82bd933c12612464cb1eea4ad931c866930c1a624d572f5cc8c7a5cb64bf161819e07c64bb2dba32592dce42392a36a3728de63788b6e2cd8b0592cc7ae92bc19e) (ReplayFast.packedGroup 6 0xa529d1a138a5c9a52c4e613a84d27426903a52a90272d84ee9726903136a901a52df4673284d67e154d75359839a51cc0212350933f4a1b69004e4f26689a23514e2b35e8e4d29de2b235e849a3008e3d27bc35a0d589ea27b8a7229d893a4248e2984fc38284f694337a8e3da4fc25220e693b0168b0e23aa937221883511ac11a11a5e8f1c28c957a2c5029cd5e537a29e8e18e9e51a4cce5a21d4c073018491a4bce6a5a54bbf0bf87760d546e70a28d6a1b946af1ab88091b9c6e69b74baf2ef8bae8c9692b1ea8776673654f3f4a1b695363a3068a1b63f4a39a1da8e4a315a3a198ec0c694e55f798e95f504dca8e04d6503288a5019decc069de63ff288a3fda49cdda38669233408d45a47c1a206798095f0c7821e297c10d3c1a20d38931a46cdea90b69170c4a5cda44c34224588e1a43cbca372690b2d48d45a41c6e237169031379cbda3fcd6637268fb08ea769a3dcb4235168f337b8df290aa16a3598dc50fdc5de0fd68ef26989a217a68eb1e287925ec68e73588bca36e68df06aa8dd8e6cfd286d81a20d6835627aa399a38c27a0d667fb15f93d11ade7fa53686b653b4d832df8d81a04c19ea04681f024a81da37c78a0d668db1e898c1a35c78a15f819e77068d330888f9a33c8d205057cf165857e5f36203267a201a32c58a07b68c78578a95a30cb8232368bf844a02212ba059a2ec74264f669309ea691a2dc1aa50d68b32a3832a24868af28480d5a2acf9e40e654f068a3a38e889ea24d63770bfa3758cdcb0685aa335928c6629538359900c1a29006377067a4a1176c6ce8dd42471768245a29c7b6948500f4038e4199dc31299d68a312e9ecd9a2c09e9a2689f0fa80d5348cd223ba685b1e0a859a26cf823ca68971559e0da24c2821e0835998ec79298e656b132a569a23c3ae0ea8721a22c86622368872d18b42271434f3f98efe0d364df21981aa93768831e897f5a1fc7ba5f7687b2b88c41937c7a2318a4dd352c866352615309ea1520d3627b033a279a1dc0b6014456309e828253e447b1588479a1cc0620f0686fa1b857e1609451a1bd39e165981da1ac916910686786e81f1a18d80e068939da17c57e07c685b1e297b5a15e13a207685303281b9a09c826a09a275a13e1864c085824c8635b2a7a359a12e39690168471b4a521a10c58215f93b9a0fc18a0cf57c71e287825f164639188f85a0ec27a8b868372518a199fbc8229fb683316593853e4ce923e454d71af86ca1b494d5a0bc8669bb665b1eda659a09e7c6a09682b209a8272898a9a26c6823a068a959bbc1a2231a6eda07c4fe9cc67df2d1884d531c19e06894c53f3c14a3f3a7dd9bbe6ee0d6681b37aa70a1cba817301881da04c57e07b680f8b18359279c1a22318aa22ab82fe1dd8dda0d5a7d63bb89e6402680b16194c191dc8c691d68072828e3d9bfc38e9bf680319b8a199ffca3a2734fcf07b8eca3f367fb1b386c260c67f73ae81ed9fcc8229b067ef092a6c19faca3a95da7899f9c16e41e67e33748e459f7c14a30788f99f5caae9f567db35e8e3d9f5c8c6068a6f20d389e24028eed864e1920bd67d32cc8bd13c6e19a02b8f198ebe41a955632f2a383418c5c27a8c5a3ae182a32d9f3cc969dea7cb0c38a959f1cfde3fd67c32a48341916cace91667bf83286367dd5e7b79e9f6681f86127a261bf2b3a1bd2b6cada2ba8bd19eee00209767b7006818d9ecc11e9ebc0b606e46971a9869635c85ed909c0a290967ab214a44202783459e9cbf212667a33318e3d9e7e21e07c679b2d08c459e5c09a9cd679304781b99e3c23a17b678b28ea787273a3ba9b0678322b9082215432f0cb8a959dfcc1e164814a746677b04f8499298cbf212548ff0e883aa14643f70eb85da0fd48f723d8a6223f62cf22aa2cd9ddcb563d3635b289a3599dcc31237a872d9dbcbf230f676b02682719d9ccfe37d676321b80fe22f675f2b48af234e675b068892d9d5e73e9615f037c09e460ac9bd19d4c4f69cc674f2d3809641a672b9cfa7299d2c27a92046871a28686286674735e8e499d0c512312673f2b58af230f673b231a41d91acaae91a67372d2a1ed9ccc126063672f11f872d874ceda0b043ef0fb845d272e1d2272672b2d08d3595fe57e2736727346a471079cec60796723068a41d9c7cb5692766631e8a6619c6c25234889b930bcc2e2c161db27fa1d99c5cc2205288f992bc27a92b42970c1a13e0dd811e0a567134849216014670f2d48d399c2cdea864872d272e1e6272670706783559c0c6c21b398359bfc31205e833d98ec7821dd98d157de63a57d96099becc6295566f7006801e06e66f323181a20d3a6ef906892d8ddca9a8dd66eb098826e01466e71cd873e1ce96c18aec77609ea662853a2b9970d5a25d781a24df62bf0cea2be0cf65537d1a5427fd4d1f9548d1e3469865954d87234899d982addfe76684b276e60030c3816e0cf46fb1bea02a82a86fe83b46fb1bea01a1bda0011bec7021bea095))) (q (q (ReplayFast.packedGroup 6 0x1319ecd7bfdefe7c18d9a7ca5eff3648d8e7bf4ba3a2a8ba1922c882042647f34385ed902e40a13784c67b1640b7b684aa7ba5c9b7269cae12b9c958d8ce6e69c591b03aa85d645e36220252131dd82fe484426b09a8851644ca5635a86e292240e791f83bd005c0e60054337901810a01f8335631d8c6940590f03a81e9277e4be0678eba3b0a1b63ed89de0d65907219893563dc8c69c558e7231a7c5631cfea3f4a27560dc76a5efcd6242257b71c6a40957bca2e346a4f153cd4f286ea81153cc78a9c153d3202a2c68c4521703aa33e20181f1484c6c6094a5212fed9166398bfa39b99112fed8e62fe98361d486ea53c86aa643a8c64f499066318e5a646838237a8d6257b8e425ed97be09e876a067a80e2024bfb643a8c64f498e648492162fe94f23968e6e64699120e08d6292d8a4e57b876a5ef8dca09e819e2f3835a63d8ef603a8ec6a174bfb0e2990d207cbfa20759076419835a31c38e643d8e639ba17e64459076398e6e644a6be29394f2439a31a1b195ee4f482fe1dd827a8df8ef23b6a33e63d89722599906279990da30cb3a36e687b2b38b6e3518db9a1cca02439685b2538c919fecb16a4d67bf0c68dea1f1872d002cb6a2f8855a002502f8858f2e8708ac240b672f8059fd21559df9980c3e29808b95787c79209ea6ed6efde2678788866ef4a5b0418a599a1c51a21d66671da908a579654b1cf87565bf65431cf873662d63ff8ff95de1cf95c98ffc7361d496052f7cbde88b415f3ab815d8bbc9a217b610b16197f181fc312a0f5f4f606857e51357b79fea8c55a8d2e239b92d95a6c3120ce56932a8a715579d6925a695e61dc95a95a6c76e1df95ad3e8c8863e856970c19166458a15d5a4c776a16568fa158a955a2c4c67cc56872b3a879347cd1e67b99d6349986d5a0cb2aa1c479b5f295b21e697b9522c702154865e5ed544b286a162a3053574d5944a522567f31ea42d512c38a512567b25a85b1560c3121c5a1914d5d44a5a2969a21d838e0e0958209e935659f969e59e8e5a93681765a896925a08d6237a899a0c48a968f188c25a3a68690753575a7887659e86c65128382560827a0e39356a4c96a28ac96828bb8e723bc96963b689868cf96857d0c24a794ca32941568b21d8e6e5a7544b794897e512970a5a4968a79489865a1969e346a82a3fd8fba5c296925a29e522619686209a34a5228a2a25a898e5a3935603aa889794d69e85fa92e5a6544b85f9699511e2b2a51a5a638f5443510a5469509fe5510df427e184ae7cd543f05c833d4fecd9a4fe505b794905a9ef542f18e9f4d507c60e8234603507860218b9f51507df66185a07d4fecd9284253e3014831e9cb53cf209a3fd2eeccce2ee53930daa6654d1c05e2c4888626b883aa2a8b9d401c06298aa25684a49f32198a3627c90063668e968cf42970238295278c866952493b24e93f9254ca4ea43493ba6f93462ab93ce0bf94463768e5a39b8e72512944250f895225f8c5631e941e4e4942e2a881aa2318bbe3bb8ef64028fde27889394f3d446a6e93e2511a9c237a9446a6f9346358a9428ac93924f3828239c943e25f8c7a507942e06aa739a6fd0eaa6f9441a70ce6e51069bf39b9445a6ece5a51269b71f2a9ad43aca4e439c3822ad495335890ea439a9422eea99251193e21da873ea6d8a4e85f896a25fa43250b941e1aa88c62a8880a3e189520e09345a6dd0e643a8bba15d8cea358a42e3788a4e36ea5d23514bbb2ee8de290b69b32b98d45a6bc29a84f69ab09f86c20af42cf0b3823609c69a72198a3209e8aae3b48e9686d8fd28dfa27629b8e2240169a32938d6236e699f420a789a66c2521aca411a65cb3236f622f88b902da64cd62392667326789a229f8a8299c5e3f78f9e427c586327bd5e3fa649e3e1899e49a64c62218f9f05a63c8aa2134c2701c8636309663f0048255309cb2230950532f78475309c4e630990520f1609f98f83c17d8c9562645e877d8a09e96a863a1819e857d8e98e7d89f8e1869f517d8c60a18f9f61a63de4e795860e79765ab8279e7e1859ea1827c64218d8612827436396a836213b84c272c5e97a63807201e9e95a63de5601d9f7d3d4c0663d480f1a62cb1a0f04f3b3ca8f3a002c3e20028471941c6ba941698706aa9830a083598cfca328cf67c7940a7c624b697f02da56da5ec8e626a88269ea9bcd9fdc1a2953a7f5904e4129406977094a4125c3697321a88bda5bcb4e5c54da32cd8da234e696b00c803e0704f533d483bda59c13212669632448525a57cd02179695b0e397090a5c3320a5695702a805a07580f1a4fcb1686688363e78f1da40cb2e3c18f9ea4f83c1a31e8325ef65cb972a901a08cdeaa0849df27789ea22442af28c89ea0ab8891823e8c67d8a09e187a08da31e8c67e385fa83268c717d86067dd42eb0ba82f20998a0e0a1a8c5a54c6c68b8694f351a09a34e41570448155a52c0b215083e10ddc3060dd65cba52a5ca13284ce75165cb) (ReplayFast.packedGroup 6 0x37e1ba03754673158c7a5d6a4c65a7488b2228fd94f3c0669fe537f00e804e0a888194dbc0ea21981a607ca36e24d536b3588a562eb8dc94d8cd462908bb2372535f1b1a9754d6c7aea615213358a99292e8e4146adfba76f85567f951a7209a385468c2fe948519f0208271466c09e2144f67094a411377c7b6355827e37785ba3d951972a693cd3e4e4622024d238b782c11b7d75a39b97551a6c69a34886e221d8f8e1b7a9ae42946df34888761b886de278d1963968e625df46df1a68d221b786e221da7468ac8c5631e93561e2898627894ae5df973609ea54a28c9b723e449e31e28e6e52c97025d6973a09e82fe27847cb52d827a21d973e0d2897e8c6896a4df90aa97087f61f24d239af8d21465d78239b9785429d59a39b959d3e3cf8e5dd8e765df4f8f39b8e725dc476f1dba301348c6ee293869a1aa90e6429919e34895865199592936959d348c6aa1a686ee21d8a4e439a31a429919e1e082824669196469a9929608c563488e7246a8f8e05d91a13e3c87639c86aa52396be4d6898625f896a4d58f8e5ae51ab1d4a6e65aa51a752d96c65db970628a9211465ca4e8c690e65ef91965e1519b29390e64678e5a39994b25dd919a25a9759468d6f64d896fa525898625f96ee5bc80eaa66519f5a994925b6958a09ea2e25b850a7293a31a21d90e642991965b88a4e439a31a465919e5dd8e665e1519f29390e625a94b25e1959e5d6919b1e19ca542ad0aa4df519739c8e5a5de96e652d95a24df898625f896a09f878242ad73e5d3a82e5d750a721da992358908a390a5823788d2239c90aa468919e4298bf942ac87642aa6e61dba09246585ba46690a65af50ab46a91a65be90a7a398d3231d4d235b8959e5b097021e08d213e4d77e396978239c97721a686aa263898625a93765cd97568cf8aa62198ed24008fd23538e4a315a4c24d54f670bf8f65348e6e68c049f32a980ea27c47cb03aa79e8cf469b1a687ca9af86ed1f2c8761a686de3e48e6e39d8e6252c876a3488a3a5dd87ca09e90a5348d76a21d96c21da8d221f2d7861f2959d3e4c8765df8e7239697725e0896a263897e1f087ca5d593765d196fe27995991a6d3561aa86e21ba8a4e1a690e61f7469b29394a221d876a1a696c25a98e725af897e5ad827e439898e25a8986561935a5aea82e5ac469b29394a21da8f925b8827e85f869a429c97e5d290e6263896a261959e4de975aa0b97391a6c8765b8827e3588a4e5dd8582429975a439838e1f3959e07185b237a831206aa41e6be8699429ca4e09f896625b973a4dea33e3b4a1b692c9cad3e4cd6229394a221d876a39c87523e48bfa09f90a65d4896625b97326459371429cbfa09f8876429897226097324dc80ea8cf857e069a79d429cbfa09f974223190e61f3959637aa4ed3e4c87639c8a4e528a8e64da897e21d87521da8986263972e3158f9209f8f8e4db90aa4298d3234b8c753e3c57e069880a3e18f8e3f48eda955a33e5ca4f934d796d25b3857e89d8f92202572f3588a4e5cb536b29388761d48d621da936a5cbe9425b5d0e61f3536b31e96d609f8986263972e4da99178cf857e64554a321d94b239c8e5a52a94b6528896a52954a3293897e5288d6252488c643987ce5198dea06a82829074f678c58f6572bd0e65675ca7399977625f974a09f8e665dd898e261937a5cea9a68cf536f4d7936e9369359015cc0ea288056a4d5c97245a2cd080cb6602c8556980405708080561308c0e1279c969c79f09727c2b201780f5726c8528eea7fd724c2266f4c49e16c4fab1279c913e6cd8634f4b1f19385e9080cb1e01584ae130a8a2303849ea4d9c967b88092109842a10b83fe7bd9bca7c39ebe019888602b8b666e5855675f811e080818e239a7fa3e68fa63eaa2164108ea698a8b9e1b080f56e5cb6622180662c7a93e8668c1e9814057a289ea60159eca7b384da1099ec5015e8a27a98c0e015a8a27a99ece1369ec610b9ed66f4842a6e586aa7b7a23e1898e1636598b501dc0768905bd3a289ea66f1c49e8a15b97a289ea61279b968a19ed16e5cc0ea289ea66e59bd2109842e7b59ece6f188867b280567b786263658dbe61f5c932cfa49d6e5db966f4dec61369ecd6e5e8a210a9ea509ac8ae09a8109015c49e94c8b5294ba49e01580a20219b969029bd210b83fe1099c927b69e467c8a7067c99f027b0839a045880e2d980ae03d8e9a8858e7a98a823219383d27bc5c931319e3a7b49ed67b29eba221a93a0ac80ae720cfaa3a980f56e5dc827269cae7299b9610b83fe1098b1e72a9c9272788862d980ae0ac80f63a78ea63e7901a20d8c1e2e65c977c19ca272584c272b69377a99eb21309eada28c4e6a28690340e9042a408ea203d692f2d9a6016f4dbd21319bc5284ca1236e68c736e8d6a35785e9a03e80e7a984e27b3680f12f84b67ab67c72bc8d45956cb9e95680f59c5c42636f67077c988867c85f2b7b584be7c35f077c19eda12f9f117c1c4ee)) (q (ReplayFast.packedGroup 6 0x20992b543fc8664ac90fe4479181451d14639b914d4bece6239b92f94a6c35e4a68ada39b92a1455ca4a43951374a38e524a14adb44d90da2b6898e49d4adb44d90da0d7881632791562628ada495838ea5689829a59f1d50be6c294ca6ad4b3c2fe937515744d90da0d7927e2e4898a49551370d7913649d915649f526728ea6a9455ce6a4a1513b9af913144dd13625f925d44dc81a2619256219a6be44c928637681d200a804600e8aa244d911e45990e60e08a02070836d447c2fe44751370be89365a5511f09ea6f1446d14e03a92a1275c2fe9d243631a6a6a20d8492f823892e50b860124be08e18986010d7e6be0d7892e43a916524bc35e206892e4a182fe44c8dda2a889368f090d924dc27a9f5492f0bf835e2068936068925e25f913249d827a9208ef63f78ec625c892d24dd25e26090d924bd25621980ea24d8cb207c435f275835e9af914d0d7ca4e43a911a275881a9af835e4df8d6239691550d7c2fe1dd926609d8e72450897e261913a44d911e231886606a892e906835d4b1caa22658826288a46a4afcfbe3fa88ee38089b14a4ce7245352173998e724be511b275a6be44649d743a89d5437c1c285e50bf3eea889275c81a4af92c639c89d6464917a35882a629393724df49d74b1881a8c48ef63b18ef23b68eee0bf8dda39c8aa6293a31a42f88c69b489d542fd0be48590de4ab89864a450df25f89724a550bf437897e43c49d78c48eee0bf87763768aa620588c62a889e6402893a275a6c242f824a1b1a5214b1d18a8c48ef63b18ef23b6881a4af82a6293a31a4be910a35892164df99124a852bf396918a8c48ef23bd8eda3b18e5a3998a4e8c692e239689864a8910a485c27a06892154aec312880526735a9599206d26620692ce39692c5206d26620692be39b92c5206e6be499804e00e8a4e358881a43982a24b18e724dc92b9566ca4e20655972a08a19564cbf289a558f0689811562ccaa7885587515966a0689a8952dd9ce31897f552cc77665e50ab09e90a952bdd363669d6130bcc3630b54ab18b9681529cb52a4854a30daa7ad527df2a72a4d232888d229405497047a7b695b548f2198826231a88a8de892d519e4f61248af217a4f6703a8f654deca96242a40d4dccd6a1b8895146ecd6a2f286e237251b7209a30546bca422734aab03a8a2e09ea3fa36691b11b7cd8e91b469b1a690ea1b747cb35587b28f4469b1b7869a1f2a932567469b1f291b61a6897e21d8e5a5d2469b1f291b646ba6be1f28aaa293869a52a974209e897225797325d4898228c88664dc80ea068a3fa8fd8b8e3728d4e3a2ca6a3a28a6e92051b746e91b61f28876396898e4de537729b8e8946ec7ca21d8e5a399977546dd1b61f288763968e6646e975a25a97753d9c6c63d951bb1f288763998e5a3e391b94d5c6c6094902146ed776261973946dc7ca46d898621d8e669af94a946dd1b69af949d46dd1b61f2a6be529887625a8e6652a51b791d8fe63bf887606887ca1e489ee319935546bce6621d519728ca331429ca3294649e33f8a39a3ef46df1b789e221d4f8f2199e1d1b7ce1e1f288763e386de26391b51b7c6de38787ca21d8f8e26191ba429a6be0e0937625f91ad1b7ce1e1f288763e38986465935625a86de0698c565cd886624d8fe63b2a6be646937546ec87638787ca3e3898621d8e1e1f28f8e465935625a86de0698c5646e8e6e5ce94663f98efea24a3765b8a2b25c051bb069973621989363f98efea24a3765b7a2b25bf519738787ca21d8f8e261896a1b7898e25f91b646e948e2ac919639b973a9af93761b491b272b519738787ca4658e1e1f288763e3896a1b789865cd886628c80ea52588222099766238824a5ab90e6429549703a8a3238787ca21d8f8e25a86de219888e3eb8fd291d8382429548f38787ca21d8f8e25a86de25f91ba231898e46d89865c2a34a2ad89fe2808a1ea50937646b977e5d997365bf882621980ea279888e4298fae85e8fd2064892d46bd70a46e88761a68e6e1b491ad4ddc87638787ca52b8e6e52c51af46b976a209973946ec87638787ca5d18e6e5d251b721d8e1e1f2937639b937946cc1a2219827a563a33d46bdefa915884e2ce9efd037c27a06780de0d751979af94ad42aca3203aa3f91f2c7ca21d8a4e43990aa465959e39c9595465c69a8da8a4e3588dca2cd8b8e21da6be8c690aa46b91b6259919639c91ba52c937a5ce921203a876a2779355465c876293895e523896646ba31a9af869a8da8d623728b362e38d1646c937252a973203a91965d88d2e320a42e379a42946dd0aa46ba6be293a31a358869a46d91b24dc94aa5d4827a068a3a23ae8ed2485973225c936a9ce974146de6be293a31a1a68d623728e7252c937a5d6827a068a3a23ae8ed24858bce5ce51af46d8e7246b50ab293869a358a90d1f2c876293a6be8c690e652d95a209e978639c977a25f898625a90aa1fc87c9524c36a071548f5d08e725d24ddf1ac8ddd) (ReplayFast.packedGroup 6 0x127841600480a66cc9b4211b9acd029c01231580a6043cc2a084842e16c852a2cc810e884895e4e4410f0da8a920c492d1029c0124b98c2a043821210b844211185b212784160da811e06e801a00d803a02980ce031832a2a59c960cc9e96057870e37a8dee37c87de90aa49a917864e1a8a5aa4ac83b62c28f023c3a2163cb8ece11da61a6fd447711d9fb62f892e111dcb6a401415f2af87d9004d2e6084836a05787da11d811e0ca81ba03380c60048abf2ac8e31004c21216c847614484466de80126b34477057836a1f3864e30a810e084844616c849e105a3568079c467f69d4a0458abe3c7a62a2ae8ac297da26611d415f111815e7118257084836a8d5415f4b98c2a043821210b844216c849e0da8062095852a0c48b328d5a01e6df9d4a0458a96883870e7d78c3e0ed88e6057425708485b20da8512004a35684340130cc810e018821216c849e8598f0e3b38f023cb836a30a84420958012414a35680742578d580628319e9e18a82b209552e725093914b8c0627ed9fc2798847618a82b298f52db1bc92d31f3a7da1f6446f2f8855a11ba1fa98d4abf3c1a1f697d8abe11d52b72f8846f156846d30ac36a084813206e80c603385b213d92b613e810e4e4a3562508c2a4b4892130ae2ce2ac92da6de9ae66dd9b7e23a8ca62f68c294b6d2ba28687271c987cd043c21210b84466f984167cb836a8d58ce67e285b212792da06e810e04c9f3611ccbe215684714b6d39225980c633984427d9836a8d59f8a4e4894a6c98ab22868b724b5a14a9f49f8e7e18d923808ca66ab52d735a8d621f7447398da1fa11c52d3257a2cd4aec7169a752b7007801a87a52b335ca2494abe6e274452a34a8a07232da0754a8cca632aa06d4a6e862067a8b549bc84e915a8c1472d1ca474c96a07351cf346a829472d1ce4748e7247250b342c9276472858643650b342c91ce15f90f142cc58216590b120ec88620e5267047820625380ca070501f2c38b62413901e2e6479b5798799491c066a4f51db21991d9431c07a431523f016a64548dca36a6a52332a898f548ac132528522728ea99d487cd7a5114d2b1858d29462c9a64625157011915520fcb2e20f520f140a2212c9c1fa9ec40772c98075368ccfa368413729f8135482c13ea054c0704f8c05481cbfe9f351f728da8453f3c5923f351db288a3cd470caa2a3451930c8a709462ca0e9b6515f2a6a4e5455c042923514f1e4a65920fc07a20f513b2b38ae6359936144dce5e39d987544ae5ca449c52e1a650df1fda229433c2b203d50c72cba1420ef4aeb7da8d8e7dd465f821865e83443732a58a0e0dc46972b4a7c50a6c29a1a54a7b167a2060f7481b220887d205d6265868d1a588435f8518a168c7435706a878a0d541cf0d781ce20592862ba92b9205c35e07392ba37a92f90d7ca7a2638a7a2618816073835e206a6be48a90ce2aa912929ec35e48c81ce39a923d205c1ce0d7881629e92252b6c3828bd4817205a8722b64af739a92752bacdea2ba4adb2058ada1f1a13d2b6c1ce2b691352bace524a34adb4be81cd29ece6e48f4a5f354827e4004817462916639b81cf437835e073915e45591924598e5a46241cf0738a5e20591564a348172b68a4e8c681ce205928620681ce43681a249b8a7a25f89864979256288948e03a9139205c1ce2b68a4e20688169b09286092a6be8c691324368a7a26190a64954a7b3959275297c1ce0d79225073cada0d7881a0738a7a2ba9246297937248c4a5f297912a2938af68c690cd2bdcd6a06885968e88eba07c80ea64492292baca7a2b681ce2bd8c9e2ba92152bde2b24dc92e529ecada073881a3998e5a4b88a5e293a31a261897e442914e4ad8f8e4a841cf0d7881a00a804e011803a073920629ea7122ba8e664874aeb2b68af62ba8aff3588c8ea504a7b29e91564874a7b25f920e261920a26390c62199e1e9af9125073c1ce29e91da39691d129ec35e45591c1073c03a2ba83fa01190de07387822b68a4e2068af62bf804e06a8a7a17c87ce1269dda7699db6195855a77a9e161ba8c9a358937d29ec81a06a878229e915737a92b929ec03a2ba83fa01190de073881a2bd8c9a1f78a7a7859da69a9854615692ba4b99dc276d85ae85650ff0159ee9437d0ea2b64a5729588bd2b6c35e48d92ba37a92f24ba8e5a49f4a7b31987b2785435f43f835e4378ada20691f649991560688bbe3bf8e620bf87762a988165c4838a39d92e64508d7a28d827aa11824a9b089724b492ae2658a9a2318a7a374a41d499d0fe0d790de4998ad947dd0fe0d78ada4558e762fea3be47d515743f90de4a6915645e529b2b68e760d7526739d898a43c50ff26190dd0d7c35e2b690de43f89864b651831aea33d437cada437835e451d6a243fce7239d92e9437cada0d7881a4a6898e437a6be4519266460897e43f51831b48e6e46050df011803a0e090e628090dd460c02a00ea6be042881644292d644691b2462838225f9bce)))) (q (q (q (ReplayFast.packedGroup 6 0x173815605980126c641670f08ee61959b3a268864e26985f26d086f23c38f7e16c41570559ada05983d60869b190f5c3c23b986566ce89a219389a617c9b421bc8f0e3df83d616cdb361fe84ca1d743d705983c21759b4a01e8ee61959b3a268864e26985f26d086f20559ada3c38f7e1d89051059c3c21759b4a01e9af68279b5602c8ee61959b3a268864e26985f26d086f20eb81566b68f0e3df83d62818a0e6b080d60598aba0779b3633585b21d8c49e14487626d44abb30a8ab9059c99e26981653b9db426c681566b683c23c38f723c0a2161ff86d60cc9b0e3de82b26b092e66bd80b28ec83da6d385421119b35055c1560518a8626689a60d0833e02082d609c4eb3020899e26689a647782725a982d603ea7b9113daf60da87cd055c3c21759b4a01e8f123a88eb217383d61aa9ac202b8cde03c9b1a6b08cde01e83b22669b42138844e08b801224e9af62098155175cf123a88eb217383b226685d66b6806a3b99b4213892ea6b080ae33780f2220885223981614bac99a22b8852244852a1a64cdf0758cdd3b9c5ce022809e6b09b0e02b82b230a923e337c1e26bd9b1a0049b35175cf1640685d52aecaba6c345d7025899a72589166d3a74e2148b666d688823658b9d0f0c3c22c28b2a3939b59173c3d61aa899a2828a0e1a985d61738f1e3c18ee62cb8b222c69b4a6d49b4e2179ada97f849e1339b3633789123124ee71738f1e3c18a0a1aa8a0e0f586a617583c30f0807201a9b0e6b68abb0cc9b19173ca0a1aa8a0e0f586a61759b46196899a1738ee63c092ea8ec83e66d38aba0f0807a0189b4a9759ac14bac99a00080ae0f0a98a6b08b2e6d3a5d66d24ac702c85660f645d717ea8ee6ce45cf1739b461968a0a1aa8a0e0f586a62b192ea6ce85d6889800e0f6877260c52eb28286aa28383d61a9a8ed173db461968a0a1aa8a0e0f586a626889a60f783e600385ce17a9b39173db461968a0a1aa8a0e0f586a62a085ce1e9877239098f14b9c07e26789a6047a8751d8c7fe1d8505316c84466d38b1a2d98c9ea628f16406a2993dec6aa2828a0e0eb83a69b79b3a6cb86564774eb713984b26d44c2b018862a0ac8f7a0f0494ba268c6d06be61e3c98eb606b46931299d451a3c68e1a49cde1309d091a4c4ee1319fe51a3dd1a7fd84be814425709584ce13784aa7cf42570959cca1289cf9095c4ae1349cb106ece3266e415f2d08e4d04bcace2b48c89043e1ba92f40130da82124e4a35625080121f787ce37aa942282810e04b8a95043c36a00487de084a3561f3a94228293920c4815d004c0120da821206e811e0109392250810e8d592d21a3828a9bda6be095a1d5004c10e4e489420da8012084a3564b4896a16c83122a58a0a283868e2ac80ca02da6be095834230a850a19a84591a3c99a82242e72668a95043c10e0e880120da82128d59392252a3f20a2868e1f682e68c9468f04383a2004836a084a3564e4894a8fc828a85a82e70f396790a2c03a01181b9043d39225280120438ab2414845a1a38692565410f0da82129bd939202d92e20b9836a08493929bd80b64b882d60a2843e04352e325981094acca228d451374169ab239c9ab9416ce5a3999aad414c67a19f9595095c36a08482569bd8271176d9921769859401e39e61d462f18b9a3538ce36269b410f9bd82ee043a7ad30ae9160c4a6f6965810e9d481ba1cc80ce5654ac37a180a52afcabe62e8e5a62d4abf3988e6e62f492f3969a55235ce6268848cb67599da39499dd18bce6e68e46275168e5a51740133398011180d05a189a5fa795862e7a8447711d8602823446f39b9959029c0a662a98b639c986d095c03200f81b9029c0a661c8e6a61a40a739d8e6e62b4013084842e16c93920da80120cc825602987ce1f688ca14a8b321f687ce0c9846e2a0a7d9232c13229d40a700483260848442105836a4e480a61f788ca04c87161c281ba03186a228289422a548cb0da8012084a6f64e483260cc838a23289a62668271232c42e16c852a2cc846f257a211029c2560048332084842e16c939211b852a02988ca235a259029cdea0c980a511bc36a084813206e93920048326095846e29f815d11dd41e24b415f03180ce2ac815d11bcdea029ca96282a941004c2120da84762a080121f380a61f640130da821211d8a0a00487de8d5a941004c4762a08a8608485b20d084f61cc836a9bd810e06e803627d84421118a0e0bb8512004842e4e4876a1f0846e2ec8bc28d5a67111bc99a2e3a18e189896611b44772ac8475189d05a97e861e1899e5d11dc36a084a6f604381ba03180ce00e80360e2842e16c8b8e4e4876a2868b724b587260c4a59613d815e1f7868685b8b362f19e8611bc46e5eaa19e4ef987e62a89de576446f849913662b415f2508e31043c02e0108046047a1d5029e3569f6401302980121bc92e608493920daa356252810e047832a06e80c605740a70da80121bc87ce1108416462401330a821211185b2) (ReplayFast.packedGroup 6 0x10184326cb9b3e19585f601d81466cd9b421358a863ac834102fc9a226985ee6ce9b420039b1e02f9b2e03b84020e143a72a183410e1c0766cd81e203681466d0800e6c78a866cf87fa0d0899a2698a0e27d809a09c82f20e193a903bc00e6c785f61009b3d02fc05a01d9b360789b4205189a226985ee6ce80be19580ee6cf420f09c86ea94540ef01d800e6c7899a08380ee909a9628a140ef6d38b6601d9b3602b9b4a22180f23a69b1a88580ed083c00e10d9b1d02fc00e6c7815e6d380be10d9b3d057c0ae0039b1e266a3b23c98ea203c8882221a1e26d240bf01d9b361fe85f660c40770039b1e26889a601d9ac202f850a6b69b420ff842616a9b2e6cf815e17b918a6ce86da17d865633793a5057c0766b0800e6c783fe6cb80ae10b9b4e02f850a6b6805a1439b522a18a82268899a269872e1cc8cde17a864e8ec8f1e3c98f9e3a8a93a03c9b4a220a1e102fc0766b0800e6c780be94c9b0e01783fe109842e6cb9b3e6d380ae2d9815e6d288864338e9a88583e619386560f49b39057c00e8a19b1d02fc0760039b1e28289f66d680be0ff842610b9b2e6cf9b4e3718b12365a7766d38b666b080ae28189f66d288be01988862e79036410a2163a883e603d86b261f40bf0039b1e02f84266cf40bf01d9ac26c3805e0039b1e26682b20ff842e6cb9b4e02b8b662c48d964d19b4a87888829564077003842a6c7400f26689a602f9b3e01d800e0b79b0d003c07602f9b3e10f80be6cf80760039af601c84626d39b361668f0288583c6055cb66a52400f0039b5a01c84626d3807605580be6cf83b20839b1a0b885226cd859a3c5901a057807e4b996ea0e988826cb8cc2096452302f9b3e10f80750f1c41a6cb420f08381fa057c15e148400f055849e01c84626d38b1a19083c601d80be6cf800e6d285b26cb843e1189b4e2d980760228f0288581560ec899a6cda94a6bd85ce22b8859173cade2d192e614845b301d80be1069b3d096cb1a2d98b99003c15612780721189b4e2c686420f18f0e3b38f02885807602f9b3e26889a626b841a6cb825a00382328ec8b1e6ce446301d80be1129b3d01ddac201883b216c9b361668f123c58ea240680766d38b1a11885ce6bd84561b592669889b551b5db36055849e0ec9ada148a5ea6d58cae97b446305583b20fe86d614840776cd80621668f0288580be6cf84621d880621668f123a885ce6bd8fa6055849e02f9b3e333894e1079b2e02b80f207481e26c69ada0cc9b0e01d899223989164319b4901dc0be6cf88aa6d280760869b59118c88211847631d89b55118db36018859a3c38e8202f9b3e2179b562db8cce21d84629f483ae3618dae6ce9b5a1858d2a4798e7247c487705583b2147485f018859a3c0a21602f9b3e1d8c5d61079b2d175c54698d45b36b080be6cf84421039b4e6cb80ae2d980621668f164068f123a88b1a16c81562a08a0a1758cb632a9b526d585126b686d6a5580f26bd8cde390a8591b5c99a22088866d289129f745d7268899a2e68b968aa88863619b5a9359b4916cc0621668f163a3901a3399b4e3389b522c88c9e055849e2668cd66d5904e2d88e022e58f9a6d6459b055849e02f9b3e84a8b2a2c69b5a0869b4d113cb6e11843fb26685d50b7c2de46741570559b410f5c88649141571a681563ad84e26b683bb338891a9d0421b268899a2cd8dae35041576cd9b42132869903be94a11340bf0ec80ee6cb83a60559b421d89b361fe84ca02f8b7a0868f0e3c18f723d183ba16683fa6bd854e6d583d6118c9a22678b3292443fb6d09b361fea23219384221b59ac20ac9b0e6c683329a143bb6c69b360fe9af60329b421fe83b90fec1de1089ac10eecb7a0fe84221939ac21b581e20ac85b26b6421b1d89b366d084ca05583b60ee821a2c89b5102fc7626cd9b4213283b202f83d7147869902fc0be6c6421b266807a01a9b4a2179ad902fc4626b087626cd81566d084ca6d38b1a0ee8f164068e8e02f88ae0f540bf1189ac21d89b366d084ca6d383b26d280be059c51a1a640bf03b9b2e02f87626cd81566d084ca2c683ba3c38f7201f821a0cc9b0e21d888204282a605948771d89b360559b421328b1a0ee8f123e980ee6cb83a6268899e95a80766d59b5a2e1a495118c7621aa83b203684611d8db421ff80ee6cb87626d584126b08b860e986aa268899e2818a0a27d88762f98b062cc8b422d19b4e6d68dc66d288be3658886666487703b9b2e6d08eb621d9b526d08e0e10585ae3cc9b4d1f8cbe6323476305580ee6cb84121059ac26d380622c68b62a628f16406a2951b6db461f886aa2828a0e6ce869e1bd865263045d72208886a1a9b49173c0aa07780f116cc3326c343d7022899a90fa3da2169b5a2398b463659b5232ea5de2e543c31488699059cd9a20186d903bc0ee055c61e6d040ef173899a0f08f123a881562cb8b222ca8b1a6d29b526d69b4e217a5d66b69ac201a80ae33780f203b88820aca68a6c34157)) (q (ReplayFast.packedGroup 6 0x5b8cfde5b4542f8a1942d56ee91e56e81a659256df5b4a36e64356db39695755b4c8c68f856cf55d86ba6474ccf333a4310fac29e0fa86a15b1ce5a59a56c339998bd3bee37e1b18ef95afca4236e56bb59a96b739696655acce5a58d56af1e099215aac59615f98155a9ce7255c56a32599a855a7c9666a256973969a995a2c99aa21a211197c65e7f156838838c41523ca22523567b57686c651f563b2a9a449579ccda3399129572cd6a2938dc156dc86663955a316b8699475d1d64728051567ce5a65e559b345a271551c8663f4a3b54e4d39265f54a339c944d517ce72516544730ea611507d41e7d35443219a381507c58216593994e9d5ba1dc96014e4ce7265c4ee72428a95147d3927bd43c31478ee5095c2560f053932019ee14d1cae64d1537f8c9a42d4d8c582a0c42af0ab91954d1caf232352fb23181aa91989ea90752f303a81f14bae36607a42f30a182f14b9cef63b181e94accaee2be8c8d4aacd62974a68d1caca8a2a387294a9cdbe3578d45224ca3203a81a242a8caa21999063f68fe63ed8eca2248cc207c500f2db8dc91d8c7624035247a51a42d352c1aa35251df245852d24bd9aa24b963a0e0a17e4b9492f4aa92a64919a4e4779a5229392ea24b9a5a358898e24e8bba8c292b14bad1de8bf9a514b9d1de69452b3551896a68f91b226199f9491ce7269551df39b9a55467d19e4779f8213b9cc5477c4e613a9d41467dd5a7e784e2840518b48292b9457d15e6a48c6260a515f317a655433dfaa843860682c40e7039883d416c5ea7a150530eb83a27a1504f413905213284ce753505396ba059413df8e7d284d67334f9b22180ae2d9a55d173cb1236385cd3dfc9fa27f8b893dee01e1539db13dcdff274584be8134f338129d1212f9fed3c6c4aa135a0153c3cf0e3c684b21329ec53c6deaa1299ea53c3deae7b384a27b84ee71a694423b98f0e12984da7cf4f0f7d184c27cc4ee7510a546139a5511a3c68e1a64a1327e8a11114ccea40a84513b3dd3a74384ca7304eb72a692b13accb2e827469394d869275384aa808469313584a6740468f1a38eb23ad84aa1a44eb73aca01a1359cf93acc4da13784ae73a45431509fb53a3c82623d4b7b0159ed9095c2562de8e8e13a96893a3dcb612e9cdd3a0cad22b5a3aa1254d432d4a49d34ac8c64574cdf22aa68932ecea248f4c775c2a6be09c4ac71c8a25e1cb446b154846a87e8ac530aca8a38d89552dec2567d19ff612d9d191e6ce6e59243231248c0612383222a54797579879a2de87961eb95f92dee8da57a4b33282a1628ca4b2328c8fb63b6971e22341c304c81c12c7cb1e1e3879256d4b1f600878a58d4abb253899129ec05a3c64a6b3938db9274c3aa7a389d121dca42286485f2178e7639a97f1217d7ee39c98251c0dc366ff870270747fb7c48e027c547e7180a78e11d47633788de631da5711b6ca6a92046d766c8e6a66b469f290869e34c8db91a7cb3a2cd89c51a0c6ce96346770759d3919ac78a1dc95c9194e8424e085965e945cf02c8b66150a60116ccd62293a36a16acb36372459b103a04514fca3a95f45231e28772581451b146850394f8699118c9a68bb43fb2cea98d0f9c8ae8f643d315385a10f1ce6241643876c59b9226b9b8502fc54602f42ef14086990b6c53e98b420f331a5d9057cb622c48d9684c40ef268899e92540bf1958b6a0f740772a0a805003db420039b1e2a18a82268899a2698a0e27d80be1cb873217a864e1a0866a6cb807603b815e02682720e282f1057ca8626689a602182720b5833d03bdb4226989a22a08a8602f873217a864e1cb866a1a09b2e0d0807701d9b366cf87fa0039b1e0e8a50a6d484da03b843a4b99b4e6bd8cba2d9854229e40ef0039b1e02480766cd9b3e1fe899a2699ac203b82726c382b218894d903bca0e27d82ee0cc82f102fdb4201d9b3626889a62828a0e17b9b3a02f9b461f986f605780ee0839b3e1a785f6194982d083dac20039b1e10d9b4e0f183fa649415f02f89a226985ee6d0800e6c78a8626683a602682720cf82da1b69b3d02fc9a226985ee02f864e08383866cf86766cb9ada01d9b360039b1e10d84326d39ac2078805a05743876b69b3a6d0800e6c78a0a28386aa17d86a20e184066b0420f6ce9b420039b1e2828a0e03b9ac20839b3e1a885f610283d1083c00e6c7a50a6d4864e01d9b3610d86766d39b2e32e8b0e0fe80ae2d9a6068ec40bf26889a617b9b3a6d0800e6c7899a02f9ada02483e617d860a1839b3e6c3820e6d643e726889a617b9b3a02f9ada03b800e6c79b420f99b3e10d83d10f9db4203b800e6c7a50a6d483d21029b2e1958e0e60f43d36b080766cd800e6c7a50a6d484da6d383fa0f196b20f38e4e6208e166d643c72668a0627d88be245a42503bc0766cd9b420039b1e9429b5213683a210e92e66d39af632e80ee6cf87fa1019b2e2d985421958a7903bc00e10c9b1d02fc9a226985ee6ce9b420039b1e02f9ac2) (ReplayFast.packedGroup 6 0x306a05d5bdc7925bd433702e80c2860401b0c1801a00e8335006c3060cd9da6006803602d9b0d7b3caa20bf89357b2d53261d86b263c583b0bf99251b3c6ce54954b79c095251adc6b660e46cf67886ce61a47ab1ea87a656c4c5b31694b57b1d34224e93124eaa83a501479f1e7a63263c514f45399f57b0d7565025ea758987b663b568326696815d5dea64d0514f5d596251e7d14e1e75ebb9a0a38d1e7c79e57a5a07354a3914cfc7924cf55f33969a051e1ce6e55a43771e1879257c437328da71904dc30637a87c60d7837204d8375469ca9a4695ea71ea93dd7a8caa224b5e9f1e2a155416c02202390597a5c16e857833295e5e632b39e617a2c3121cb5e7f270a7c1798cae23135e5f76c84b67625bc36f99bc21849c1d20ec06620e5e57737937d746c17e7465e472688de278e8e4107ec1faa5f5e3b38d9b1977acb4a30f423f08f85e1776ca4234b8db9775c01e7a25da700ba4e975bc9424825d4f049a34d74ddb266d784ce6b95c8f7239d3e26b9d4d746c17a3125d0332c9a210f1e3420f15cfb009804a09c49fb27e8b89737cb42a65425f05c825e90d41ff07f9cdd73accfa9c35cdf032836a9e45a4f0da9a4d5c0c68e5c04a17285a8ad732ddfe12b9db1169c54616985d5210c84286b5cc703a9bc967ed9fa7b84ba32218ba24f3595b656a60972fc552004a0ed2c3cb0e02c8d9a15ba92d46ae0ee0049f1141fc0ba41f453314c91a972dcd9a6dc5cb3389856a0565a5702b9a5572be1622df8e2e3215cab8408ca68415ca732a8cb68435c578268d45455c3424558a860bd41c303281c116bcb5602885ae87b455f1579c55159c50a350455f1579da21549db1157c5661579fb512edbe671084ba6ff45ff7259f5217f9e55725c5fa18a9e7d0b4c2360b48271715ddf27f285568035bcf8039f7a12ea0ed2e5cb662c68b96959a5e56e4ddfe71d84ea7625b8713a9d39491e91a4915b834a695bd6dfdd8a12e9db16dccb1a99b922921de2d695b452b266887501cc0722e6436314a83614decbfe2db8c8d062e17e024818a4de8e3692d843694ba9a16d6c32a85885416d5ce5a6984c6b31a8e56399952d6bddaf6189c62639b8e6251858bb04481d662e5b532d98b956d3e44e0b957035c09d0936acdaa2865b4b34ba2c15dad20a46297696d1e5263255b432b98b7ea1e5b3f5008e6a5015b3b05e86996cdc93e6c5448f127848d6ccd7ea39b981d6cbd40a39594056c7d156a4584996c6d2ba4815b170cc8e4ea538cfe3325b0f0a3a1790dec28e0de4543a158cc914dc1c65b2a60914cc53676c8532768453714d85416bdd40a5018e525005adb3418a196b0dd8a775861275b59fb67e9d7d6aed70a6acc3329fa537b024818a0ca937969bc6e27154c6b5498e5a55b46a341e86a1058c3064b4415b2da8c69001c15a0018161696d9d254999e69369869515d3fe5158e5a51445f308f85f1695c05a03c5a531b887cd0f1cb8a92a41cb07283c644d8e6e6ad5a4f04ca8511a3da4e6e881da6ec4527149868d693c1de0789c7568fc30a09c40c703181bd27ec9fa36e4f2f6e09b7626b9b11002cf2e0025a23175854688259fb0779bc93decf7a14e853678059ab2208991082c20a7c4597b151a61565bc3325c250c72d88b6a7f44f4b2d88d9a201a1323d2859d412c18a1a6504722190c50c6e6c689aa8520c69049215c882215494b2da894a98d4ccb0ca8a950c8cbe633284fa411832237a812e310595b33596ee5dfa85a2df96c9648cbfe6474eaf6488eae979592301aa245647c4f6933400340d903a8858f9e0f8800220d591ba2aa621645c8aa87958f7331a2e93cec5322d98b9a4068f390f4c1de0f458e740b8f020ef58bb2c388ea3e857172d1971560fc112992567b196a3b11b2c6ca59e582f4d095b2161961d605d60ea1f99a15e1c07e0d057832e98eb55dfc94e85d577b127818d5ddcc02a5957734c081aa4c7576f5dba64e06781aa4fd576f4d0961606995b15dae28e12657670908a955d8e2e265b533f1de933d5d7d61230596255d6c8c640254b35d7975a52c99e95d7d61e59a877a57f575b1e487aa64d57571ea879264f57539de90495d3cc0237d574b99796115cbc0ea28c8fb63b6972d402caae4028eee3f5a401015c0567c457477d984ea8305683a2196815d0df8617ea0955cfd73e3068c1e66d573f6798c2266b573b72f86167495737617882661657331549fe5563c19e5634c5b5cc8c5e31697e15ccd9c231997e95cbe3ee465572b06996d15c7cc1666c5713a3a95e21e395a55c1c3ce1a6570370281d676f56ff2f880ae2da855a31ac3e2a268c695beca9238f4cbb91e852d2f4ccba3c4488ba09888a89d48b722d8bd15bdc78e1de95ad5b8ce76514546f257979d0d5c35606a901f5b88ef5328cca24074a8f2a3946d20ecb1620e522b018903d082c20a48a515700b91555bcc09672556ef085a3555b9c882a5e407301ca90151bca7ea064a5f28d8a5d1b2c6ca1b4946d))) (q (q (ReplayFast.packedGroup 6 0x1de8a521c887a69af91151e9c7a639991751e9c7a6398917d1e9c98645a898e42783aa0e8897e85f916e3388f660d89ab245c472329486e61c887a6396a6be45247a71b18e5a2638986440929e25a91b24b047231c886e51e3c6c61cd93d11c8ce5a39992dd1b9c04a00986e6436921a4a292020eb872249087d61db47230ea804a0c487de2b146e74a292021c888fe15d804a009804200d877a46392f6475875239b92ee1b991521b1827a2028f8686da8dea3892ca067896e443477b012802643647230ea83ae1da87221de92024a292421db8776486a9ae463477b0ea83ae1da87221de92221e991c51dec3aa0eb876a1c8878e1de91bd403c33214048ff0ea83a20f0850223f833243c905240391e543ccb022be8adea53891e5c5898630f500f4148a5343c920123fcb022b78ab62948a3a2938d4673e905247991fe39b91f917fc3a20eb900e17f45030ea83a223f8501442cb022b78d4543cce5a47f50db148838231d50b3871a946819848940ce0021a6499f62b986a2678e5a62c4af706892e69d2499f029899e8f093b9267ca4e9af90e685f94de61a95d6267876a2bd987a28c80ea3fb819e5e94fef09ea8e28168ef22018fed2bdca4e43995d69af94de09e986a358896625c989662281a2231a41e37a984e27998ad267c38e0e294de62b899e2fe86ba2bd984e1cf86524f44af75ef80a5267d8ae00a91f239b98aa1b8a4b5148c382958428b2b3a599073c02a0ea9031013c02a0cf8346099a15d00ac02a01391d2451404f4a181ce25a802a2bd927d011c3060e0833d00ec76a8ab879500ac02a25b81cd00ac1ce25a802a9af91324a4914100ad17a85f8382073a6be358828a42c91ca267a3c6293895e43c92e225992aa00a90da49591664a1925e03a819e3059bb900ac02a013804600e910a39c911a148a6ce067a059442ce72442517b43c917a4a38e564a1517b48590f343c81ce259929603a927647290b285f838245e819e1e2a0594b8e6be073802a00e92e12decb7a01557db7fa9fbe1559dc15f2e08a56b97da1e497c9822e08a1e2a651822d60a1e395f981cc7761dc95c1819c2e69495eeb1bb845d7acc27e93441e70798edd0d7c3821f1835d5aad6aa24e57575d5981e31e9b815d5deb24d3966606997557acc19e4a68c7a5145eab32c8cbe8465d871309d8571fdc7e71a84ee7665c7f13984e271f5c871299c8626b9cf143fc4d612f9e6626b9fed2ded0fe1298b79793de4e13284e67ba5e4f7aa84da7ac583f12f9fe90fbcbb20fb500f79e983e18885f67934c37359900d1ecc7b230d452f967a57614b605ba19a8e15d4c1820cca7854e1c1829f9410f043a4b1465e14e46553335d484994a9cbb2a3f47b74a98dc90bcc0fa0bc47b31ed93321ec938530dd3da4d487ae4e847b71ed93850f3cad20f38c3580ec27a8e6a6ee3b489da0b146f7819a05a1bda0397aec86a21c8991477c9124774e8b0688e894e1d3861ee93394f8c04600b801e00f93e1725df7a184a0914f8e88e4f8575731e964d535c9fe35ba57d519cc62628533f5198ac532ee1e632e4c3730da6990d7c35e7aea7bd316d33e5d5426b3278c59022c08a09a4a6b2828a690f9e7820f946b753586b560fc61e725405b016983d776c29ea274d5f3579dd96d2cd5e6d257172479715274cbfe2744a6b27d8a69173ccc2173476f1cd876d437ccb2437513b44ea459808e53e298a5c9352c1aa3525ff7319936d7f6d74e2a5598339b99811eac77a1ea5fc779da06a26ba079491e5a649149f309f8d5227c5fc30bf80dd3f3c59205281a223181ee3f38eba29990917edc43e3725f8b39c91757e0cbcea685f7703a935d7c1df066675f6b067858677346af1aba4b14f4c7764f45f6703a95757c1d4067c1952d222c826288886622250772098a9a41d5a0706986c28f98ed23b78f623f48ec6681a55615181f17cada6a7ca99b57d4d4227d3ce6e5095f4b39b95497cace766985b2f39b9641551d5463ef570f16197e5400d872395986923bc8c621990023ef88ed469ca22469557f068a39a3ae957d5a9cfd29d6557f052a8c9515cc6a54c96a655f53575159f2a6cb4f9728c9355297caa62974e1b3868f965c3507721990754d5ca9a094882687793554b1c8c64b1572f5cb8ec27d1c0ea07d4ffb9aba7fe208824a3fea8897cfd9a2395999d1abe2c61ab4e8b2198a2e2ab82823548e8a8fd4a5f2198a5d7cdced24085f336208aaa6275f2f4ca8e724c85f2b5158e6639c94617c9ce7239d9459352cd4a906a4a57c8ce7255f5f1f54f8e6e54e56db51f8e6e520557b5b6957a39b957d5b6ce625b64e5f3278e5e8498e5667c4e5f39799f57c0d1b28c390a91e6c79a59355f70689f027c7479f57d879d7c7ceba4bc5f0767b99ca2aa96257c0e54e389a3997bfc586318936d3fecffa0ad5efb31a95317bdce6a64d5ef35499edf54a8e6a54b4e5f67b8e5e6795ea32a79ea17b6c9d686ea2d17b5c3360425ed31e1956d163c58e) (ReplayFast.packedGroup 6 0x4684790c7c31e1cc537f2fe86b20d2536ba42a09a9c3533f6b18a954c8db662a552f724f881d016ceaa01650638b48eba86d8fd241852ef57aa2b257e4a773258a754b9cd0e37d52e32f286ed4b2d7ce4e252c31de97c93e8cb163e852af0d2a80a4c4529f32da0a54a5ce722674d5b3568b66199529389d90763f58e025e0515b6f18921451c0620ed513f2d2a2a53e6cf9a44fa05e129a02944fc4da4564f9b83ba00e12ba0453e4cb4a4a4428f0a3836d1e1d11614a47078119d3a12aa00d1abcb163e645fb6728d2666f434b55b95260d2947a0e0a17e1e1434b549834a4c8838e85f9ed10d2c99e532819e549878a8618c6a55c81d255b834a44f875239b86ae55a8bfa3588a4e8ac95060bf8dda8dd94f23e48eee3bd81461aa8f763b185b24a98dca1c1a85e44885fa036a356762842e5c0449f1279145107c49e10748f712788f542cc49e42c5293127a2354a3c49e89446e712786e51a6c49e808402b00a869914bc52e1a6435f127835d0f3c3ce1a651df47786994a2d3e21a64cbb32e86994a1c49e79852831279499491c49e491527f127933d49ec49e5a152771279681450d1421a65263127a67d497c49e753515712791550c6c49e0c6525b12798f5495db1e1a65243127942d446d11a1a642cb12782c9114c49e1144e831278e8148ee83e1a64d431278d4148bc49e99a4a631278a6130bcc2e1a652231279495487c49e564521b1279581485c49e9275213127921d480e07e1a651ff127a94547ec49e9b14c071278c0547cc49e94b51ef127a3d547ae9161a651e79bf8699478c49e86451d7127a735474c49e9e551cb127a731471c49e96951bf973869946dc49e9a0518f127a531461c49e8fa4f4f1278f4d45fc49e89a4c531278c5145ec49e8715177127a15930ccc321a65173127a135145c5161a6450f14386990f2c3ca1a6516f127a1ed13fc4fe1a6450b1428699144c5121a64183060869913cc4f21a644fb13e869913dc4f61a644831208699121c4861a6416f05b8699122c49e1224c4b1278c49313c49e31344971278495124c49e1244c3b30e86990bdc49e0bd416b05a869911fc47e1a64fc74d5a3c2072417b2099f0a0ce833e092817a0898d2a1a684da7b942ab2098a9a26591a63f88fbe3f1a3463fc82aa9404aef8c68a022bb80450dcc3728b991b51dfd56e03a9a291abc77e1ab47431d0875a65d425f061825d371d11637144a3003916e12984a26c9516f6d784b26c8516b7598d8e75651674599d061299ce1459c4d612f9fe1458d16213584a66e651636e784be6fe4d978308d96840515b1309fe9454d15a454a06d456c4a6136a02d43fc69243fa6d672384aa79a89ae80450ff43f9c864ab51531309ff1002e216002514704982f540ade4e7c49eae1349ee1107d02a1078ce900ac02a4e141b300a81b1450c02a7a5513300a9e550f1c02a0f1425f00a825d062c02a06241b700a81b51a8c02a1a8512f00a9b0d0dec02a0de512300a937d446c02a511511700aa3292ccc02a2cc49d300a89d11d8c02a1d84c2f00a8c2d443c02a4da510b00a92110a3c02a0a34bbb00a8bb90bac02a0ba4baf00a8bad440c02aa3c50f300aa3350fdc02a0fd429700a8295436c02a9ba507b00a907942dc02a90a509f00aa4b50c7c02a0c7506700aa499320c02a320505300a9065403c02a8d04f8700aa325310c02a8754b1f00aa15d2c1c02a85a4b0300a8b05014c02a0144aef081a179254c4c27fb48ff13984ee72e48f793883611e9cbfa63b8c16636477b1eaa88258a446311897651c8cb1e60546e700a96863108afa2f9937d19ec13a0cf45ff2218a7916acaf2715a75d063ca9686282e62828e4e16a8d3d012c31265c404301082a29af818e012912247f877a45691e239b873e47e8d628f090b617f85764f48e721aa895226745ff47f8afa0ea83a22b783c2140891a47a8c3e279896a47b42a337aa675012c0429af818e0ea83a20eb87a628e90e60128a9237a85fe7a1a7c2a44a7ea43c89860f085760a845ff010804a37aa6be1e9970a28e90e606383aa0e88332403836215d8ce20a8c2a217f8e7248b878e44f45ff452878e48e42a37e29185012e6be1e98a3a439970a0ea83a201283260cc900e0b983622418ce25a2404b1e98b02012803614fa6c2358a35e90b86e686085fe19e82a117fc3a20eb85fd1b9caee00d8946226887d063c18e43480429af912e1b98722358a17e3e188fe1b9a6be47988f61e948ff293898625a88fd23dd2824968afa0ea83a22b7927230f8c160d881460cca7ea9b08966208926223da3a23ef4f87293897225788ff4939f0249847239af91e61e9970a49e91e62c083aa0e892821e9853e0cc900e39a836233892711b9c04a00990da458418f479804a009838ea56910a31d9051010c8fe1b987229af91e60ea83a200980424a087a63958a3aa56970a49c8ce225f89860d8975206345ff17f9e79294cce20d847a72c08ade3519cfa414472323f86e6)) (q (ReplayFast.packedGroup 6 0x688aaa5e3883260d97a9134c4d25e4404f0139792412804656981d225f86529af897252e979609e80ea418946d013d79201381469af94ba163897e261979a6ae979625a97a203a91a65e7458f26784d339c97ad128c4a294294c9013c4d25e4858a01195a6013979a05281d27429bd225a979e07181a271d44d35e487565eb404f134978e01381d225f83120d09bd247444d325f804e07497926f4873a011852614691d6021a6f65c0404f38c81d2013897e388899e164804e0c4897e5e49bd2134858e0e2833d163c04e0c484d20d0899e3a5921a0bd919294997ae5c48a3a49d858d3a5c99a6b79b5e94984ee0b29b69134c50604984920bd8ad213492166c84e33074979a38c899e1648c1e6f48e9614181266da82f53a5cc4a9df4e335e4804e38895a625a86de5e797b255fa2b21e09789013c48a0c3802e48b804201390b20d04e23074835e00697b22678e665e44d67010910112dc4b63ab49fb35989f9371c04237145ab2b485a90f3d5a20f34e1735894d5367c0924164d5b531977134ae5c60f046af01986ad013c38a0134d1b28a9eb133ccd0e50b4aef0e38aed304c67293f43af0eb8d022c0418b0e881892a9ca323fe48ef2a988ed297c9827ca431b04c8319289ccc23d249f3060914126ecd6e79145cb20985ca07881de5518fe123ecff642f8ff63f28fea3f488262a68fe207596d1235c1aa20cd01ea3846df20c86de1fe8e623968986263897e5169a3269a8f8e25a9a8d20cce5a26388324f087fa261898e20c8e5a5058a3225a943625f942629386de09e87921b18f9624e9aba23593e60c4834209290229488ed229b8fd28d18e2289d48d728c8dde46e93d520cc96a1fe86de396898625f88326809a4657d880646c483325a86de1fe879239688322358a3203a8fee067980d235c96a2619a1120cc6de1fe87920688f8ea388ef63f7a5563198e5a26197fd1fec6de1e48e5a261898e9af8e1e25f957a4ca954e54f896a293955a219a6ee46e85611b7ce5a263801a9af9482396898e006934e1b7857e56f46df396898e006896a59386de4d39ff656f46df3968986263801a58c45cb52381da46945c756e94324d281aa4e643039b0a7ea9e2a1e6972852d0aac7de4d9401b0058522011814609283825c28ab68d28a0285e819204d801a24e82aa0b08e6e55942c303a86d24ba42ab0e0970a006893a04d89868d2801654d8e6e0aa88d5006c136005898600682c239b94150b0ce6e39883828d2898654f898668e82ab0e08ab6280a17a0648a1e0118146148824a261a9b65ff98fe15fa50688781ed006c1360e08ab6280852285e8192261a34a006896a005824a0aa83029408fea3f496d239b82c255643032658e6e0e0a34a25aa17e25f8e6238ca9b65539a4627c99090aac13625f80167d381360e08ab6280a17a064852225a8016092a5023fa8fd25b48e6e50d413725f8522011808e0e08ab6280a17a4a08192261a34a0068a1e25a970a0058146092a17e04d85c61728302508932650c90f643e88260aa944234a98c691b8cf240943030c0954a03a9cc607a87fe8d945cb25f89860e0a17e005896a68c85c701181460e0970a8d28ab6280a17a06481360068a1e27f85220929ea217199fe5049a0e23185ca3af81ee15f97f9172cfc22e988fa26e8c0e3458e161fe45c7171942256d9431171c3025529cc61cf8e5a65596ca38c43039408fea3f496d255582c303a96e504dc93a5589a1a24b96de69d40170e0a17e00599ee04d970a67541370e0a17e25f801666c8aa2261999a1488046051824a94088263fd8fca3f8896a67140171b78e52148824a1b79506549a35a3fa8996261897e00599ba662896a9afa9b6669951a29798d9005c98601195061b795263468146005813691c8826261897e148804602395061b7952626a88520e0896a9af94f20068e0e70e413725a998d005c52209295268d68ba641c8ffe3a58fea3d88d1a2a78a26265804605189860e0897e57b88c691b99a2494924a493a51220c81369afa9b60a58c126499516635876a37686c209f8d521988d9e58e82c235685ca171830200555270e08e525c28522092898625f99de24b999225aa6bea6d8a2e66f97e654898e25ca80ea1b0827e8748fd91b7c6de0e0970a67646df261999e25a99ca0118522051824a25f99b628988261b79441541d406011838285f940226193ee05195065c28939541c97e4fc95ee25a93f553cd98e03a951d537d7de03a94c1532c00e53284a61309b69532db5e12b9b79079c0ea079a33d526d5be60397fe2aa94d151ec1d251e9b81525c7561d6986d474c526474a53d51ed29a99e546b51d94c651a54470358051180c6029b08d3d4efce6e4ef4cfb33e8d3950bc71e5d353e31349b226ca84da6c944d313484ca1399b69134db7a1349b5d4f4c4e6733512706083ca44953bb9019786042538b4ee93d24e29bdd4f4c4d21369be54eedc166fb84ca710538b1399c094e1c91a2449d1111ecbe2) (ReplayFast.packedGroup 4 0x573976e26198625368aae616827a2198a327c0a3f69bc8d4e4dd4c7b2af813661b896a6188c7a573a6be26194da2aa985931ec1362af81d20054abf26381364ea43cf627873e612413704d8abe263801a04d86de57893c68bf8a4e25a94ea628898662191b27c086ba35a984104dc1369af898e25a801a26183ce31e8e6e5384c7b04da6be263896a00689860f38c7a39b95d931ec1369af898e25a801a26183ce25f93be31e989a623987e27991b2614a2b21ad4c7b04d898e9af896a006898639b83cf53993c25779f3262d41370108d860f3a6be263896a04d898619a94e64f0989e57798821aa91b119acd622938bba37243cf4dc83cd166cd621d8a9922b4a5d22d48cd634a43cf90e898e3588d860f3930625f896a04da66626193b24ed93364eb883206a804d0f3c04e0068d6215f83cea50859a4b88d62a508c725ef8dea59f831225fa9a22918cc6335a2621cc976a6d78e0e6da459b2938ccd0f3c04219a87cea648c7a071909e01087620f392461d5859a157458f1d5873a615404f5e4804e4e0898e16344d3940a3ca3a3404f5e481d201395a600690e62678a4e39d97a9013d7929af94ba013979a134899e1b789865ec979625a97ae5e789e6))))) (ReplayFast.packedGroup 0 0x2afddd60b2413704d897e6178c7a2938abe074801a25aa2fe))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,3331478297622112132135),(1,18427031855117),(2,26746786174503),(3,55399466),(4,25682068111),(5,32388227136),(6,63258256),(10,12597447170604),(14,17557069839423),(16,163),(17,81548),(18,8742237787709498),(19,26670),(20,11152187264132),(21,16240655497261),(22,27012663876105),(28,271296174662303879422808582),(29,66968787),(34,14045251965574),(41,65134644),(47,10351840919839271),(49,7258858632322698),(55,1043558275920834343441),(57,5782654703653),(59,8636626986706594),(67,3979619933626888),(75,34154340069),(77,123444),(85,20217631886863),(86,2273762503969754630),(87,12674429056479793),(88,17211863168155),(89,12117487982636),(90,19498604076),(91,37033516),(93,8597867883039),(94,1810668651354108238409),(96,37030444),(98,2356453878150406152333),(99,17212805574810),(107,1025201040337946809350),(108,7294318956584580),(109,17555470253218),(110,17488086629452),(112,14179207291023),(113,27690344591),(114,34156437616),(115,11770663865476),(121,674316655577734061068),(126,27686410889),(127,13147876695693),(128,2165675699789909519),(130,4258130033566341180),(131,32140282060),(134,32944531129),(143,25012299415),(144,31590016667),(145,6592073953781907),(149,16241463478412),(150,12674084645129765),(151,7223950348458630),(154,17482425622080),(162,32275024590),(163,2923973005173920900),(165,13078485609101),(166,3429292678999260818),(168,66942627),(170,4582249228792312981),(171,3030313723869897435153),(173,19248976242696),(176,1117345356255481568268),(178,31854498861),(179,14590177782404),(180,14593399007876),(182,10351223251427879),(183,14593398482057),(185,33610372250),(186,2309741239201073017480),(187,31854512684),(188,14868145058439),(189,28230620205),(192,4259012537290416276),(197,23932512403),(198,3790142703635865133),(199,4510191359877516420),(200,16455819682475),(203,17208107936397),(205,33073468039),(210,32252157976),(211,1984368490846891025),(212,19662099985430),(213,1425851704158207514),(214,19662099983374),(215,34274623021),(216,31720032396),(220,572219535104566178886161),(221,6414430475682367),(222,3428446532183594116),(223,41759380),(225,4403831274281687125),(233,55388300),(235,16867739158707),(237,20073078082052),(238,62218893),(239,39209687077),(240,31721608356),(241,2356255545359865564322),(242,43321900),(243,7260772959025716),(244,5480325431006600713),(245,3699591022661129),(246,20210785996294),(247,20217230548007),(248,20217228447238),(249,15697085303433),(250,16929735402631),(251,8776807593369736),(253,1107140115143763243635844),(254,31328409797),(263,2227090580569687150125),(275,16455825729186),(276,1140271223999191499753517),(280,17211463398579),(282,1136951516447133199),(283,7190409989095994),(284,3908494740427785),(285,16792295131189),(286,20493317461519),(287,25143612972),(288,31590274604),(289,31586063916),(290,25009394733),(291,31455794733),(292,31451845677),(293,16105366950957),(294,31455794826),(295,28230621741),(296,14523476548141),(301,6882159512077),(302,4257390679756397064),(308,3805763695028236),(316,23801449004),(317,23801436716),(318,31856088620),(319,22994557484),(320,46220940),(321,62215821),(322,23799863852),(323,31856085548),(324,31856073260),(325,31852927532),(326,23666968716),(327,12668048015932),(328,81556),(329,31721608332),(330,17144223206550),(331,8318383854520876),(332,6204154116077615),(333,4602343427100450959),(335,33349544596),(336,4511847229231809165),(343,6696735325321263),(344,12527378382359),(345,32929827469),(355,12790562842669),(358,2356454091388425434274),(361,2021522502997254153),(362,32945047700),(363,32398205605),(364,34290911928),(369,8739901734449167),(370,1660320773692482065),(371,8054284504591),(372,11161287771318323),(373,20218437193225),(374,1958962014125211791894),(376,25012299410),(377,32529542323),(378,32528492178),(379,32529540754),(380,16655125669527),(382,7473258818994229),(383,1893942731504359945),(384,8739218034599989),(393,17488070869520),(395,8953899817406529),(404,16512018835505),(407,2180145022593368354871),(410,17556950053026),(413,3427665797559098889),(414,22993246347),(416,9859946361662484),(417,7614282086575795),(419,5005819832721937),(420,8597104271353901),(421,64345812),(422,6556409884906541),(423,33484819157),(424,2272270621386501330052),(427,3947874490261513),(429,33333784633),(434,8736602373517854),(435,8742237382934585),(437,8742244365670464),(438,1089945952003782355985),(439,63241793),(441,8989158306859053),(445,4402210522730100272),(446,8316592448919611),(448,3429010235613804040),(449,3428939867407022125),(456,17481632092223),(457,33201943710),(458,27296102066),(464,8457046172396077),(472,17555872906402),(473,2237308258632095781),(475,6697271503384117),(478,17475970301499),(479,4330502978726273545),(481,4493834068610860182),(483,2291045761039897),(485,25012288575),(486,8739901717119518),(487,17479759379519),(489,8458292530806838),(490,21239725627),(492,8949358699511312),(493,8776882227095736),(498,2292126543291641391),(504,16524814699726),(505,8601641915861045),(510,32379798040),(517,8740314044203038),(518,15833180736585),(519,16451657373322),(524,1425851703751356942),(525,11406618723912196),(526,22279225379337),(527,22276404709925),(528,4476031122216950469),(529,55939717),(531,15696548434117),(532,14595962014340),(533,15695472822345),(534,15696547383940),(535,65069614),(541,2272848034045689405069),(543,15833181032070),(546,4264879594445385),(548,3981272690733585),(557,2291836267465186321558),(562,17488088705088),(565,1425851703755554329),(566,14247785994379),(568,29046966420),(571,285817359147587424091408406),(573,8425304774218797),(574,3146758127747133114385),(575,3320429198139748397),(579,8812407777735821),(586,22967089927238),(587,28507678796),(588,22967089927182),(589,1126911498020117295633),(590,28491950096),(594,2021525393109437961),(596,1810957442204025774125),(615,62971956),(620,11970670340647492),(621,11969020535539732),(622,17556144231595),(625,32805857988),(626,16796194261652),(627,32805857940),(628,1182864974176614952556170),(629,10068167183053329),(631,1044117110335662203400),(632,849976078750793343500),(633,2254584679219609105),(635,5156593958729039374),(636,3212273886971628588),(638,8777708207197862),(644,33484296391),(645,16996028190855),(649,2003299473232780332),(657,17211330238611),(660,16585195079820),(661,8776878598490248),(662,13837352907414),(663,17074680559692),(664,16311525381165),(666,33481148627),(669,17548479125130),(670,1894048284620626441),(675,8986198528588987),(681,4403012946219774472),(682,4262747667444241),(686,8460700689178767),(687,31854512685),(688,8742524089354388),(689,6697905711297682),(690,276136600307031751799606276),(694,49114783),(698,4403688677065388068),(699,81553),(701,1424229987850131464),(703,4602449052709788859),(704,16661580728482),(705,17279518602914),(707,2021525602894630415),(711,21783972996),(712,14817646312698376),(713,21243959945),(716,8777914498761882),(732,16042699105430),(734,16241463476269),(741,2165675692272667149),(744,4229835344873993),(745,213845),(746,17143962128088),(747,8989296952709794),(750,17556950078114),(751,19662509981198),(756,20138031847945),(759,3842111861181967),(766,32260022326),(769,53302829),(772,33200367253),(777,7642507659797),(778,8989291306385038),(779,8531211309368364),(780,31871310380),(781,17143288410296),(782,31869737516),(784,11152456223876),(785,8460566472516267),(786,32274487341),(787,16317982808109),(788,32122935853),(790,6555170246524432),(794,32252165656),(797,21513970820),(800,8988677133934242),(804,34154340046),(805,32126883466),(808,4370504658227244),(814,3681987731748096044),(818,17208107942541),(823,32944523925),(828,34157192875),(830,33350871780),(836,34291410578),(838,19252876438041),(839,33341631040),(840,785376304128700459016),(842,16249252307108),(847,65137364),(848,32926669357),(850,3981272698084895),(854,7258445346254863),(855,33484034261),(857,4530391732740781752),(864,8953906156134070),(869,4259573483217147964),(871,8601641367702069),(872,64875241),(874,4494257451994549398),(879,33484296376),(881,4494186327206637752),(883,32936921749),(887,2290928897293041177),(901,34290379412),(902,591423155223674835986969),(906,17557083487415),(915,64342227),(919,34156372544),(926,7009925527627107332),(927,7081983121665035268),(928,15761771681325),(929,8460704181492890),(930,4262747673738769),(932,219983),(936,207625),(938,201485),(940,2002029534883618308),(941,23380213668425),(945,217873),(946,221969),(947,3428939455090153996),(950,215833),(952,219929),(953,17208108725389),(954,2092665373828857369),(958,600638189814056498201),(959,221983),(961,201509),(962,1832616787200527),(963,12117487992877),(966,8174470607165965),(968,203559),(971,8599512944781884),(972,3537026258465480749),(974,529884618552541965211175),(979,30644972077),(980,1299467442984063494),(982,213813),(985,1533938095216669201),(986,215863),(987,4261370867760654),(988,4185544604816269357),(989,213819),(990,8385581942858287),(991,16386434642598),(992,208751),(993,17557215627426),(996,16524814666285),(997,1533938095216672281),(998,8316592180460589),(999,201541),(1000,1894190599569150985),(1001,207685),(1002,31316056621),(1004,510976471267943546915908),(1005,215881),(1006,217929),(1008,213837),(1009,34154274832),(1011,3981273231277585),(1012,211791),(1015,217935),(1016,11687544348772364),(1019,812829858711069793288),(1020,215893),(1024,32245579828),(1025,2345010715469570911240),(1026,1126911603716445189137),(1027,17556679805090),(1028,7083676930625537058),(1029,199535),(1030,208745),(1032,9857679023157780),(1034,16241461903405),(1035,26737793322511),(1036,42014252),(1039,20080191621636),(1041,3699591022135817),(1042,53811756),(1043,8597103466047533),(1044,4494221854903714970),(1045,32932193941),(1047,12885122301066798),(1049,16661581501090),(1050,15696548432516),(1051,14500436403843120),(1053,3877714062514761),(1054,12597447169156),(1055,16934037426823),(1056,29046936197),(1058,34290105531),(1059,17211733940890),(1060,14536584451601425),(1063,17556936683682),(1065,2784586084132881),(1066,3664613341934097),(1069,17143691858594),(1073,15965227896380),(1075,4295742611177134133),(1078,14659030946950),(1079,20905635635756),(1081,110751),(1082,127647),(1084,4223477352000996506),(1087,2254039803252123413037),(1090,8989157364956322),(1091,8989296944312482),(1093,17144362944674),(1094,8530935485383724),(1095,1425851497190273553),(1096,8989158036588706),(1097,31721589292),(1098,31721605260),(1099,5710884772582532),(1100,4602448915673477282),(1101,17488096063553),(1102,64343736),(1103,16524545444397),(1105,20073078082057),(1107,8949633572175935),(1108,4259572940034570797),(1109,14110482831405),(1110,8317626461001773),(1111,17482428506735),(1112,3176525119920298504),(1113,3212767085292971053),(1114,4403832709867427852),(1115,30644963373),(1116,31584496173),(1117,33733547053),(1118,27295045165),(1119,31451848237),(1120,5046604515971968017),(1121,3681984635076940333),(1122,7402901781444267),(1123,32926673453),(1124,17551702193803),(1125,10102934672517137),(1126,14595962014357),(1127,8319476780027949),(1128,1587452561877381652),(1129,2996110820120584),(1130,8315694381825084),(1131,33484286612),(1132,2784589441151505),(1133,32122936877),(1134,33483501751),(1135,27555080236),(1136,11689811822270988),(1137,32126883373),(1138,7189382301026349),(1139,11971292707461705),(1140,12117484050477),(1142,3981685824983572),(1143,14113979844652),(1144,17208099812397),(1145,49095212),(1146,27563730988),(1147,16868546303021),(1148,32926664749),(1149,2182033468608229908),(1150,25009397293),(1151,33737496109),(1152,27563737132),(1153,17212002366635),(1154,27702433451),(1155,32274470565),(1156,34273580589),(1157,30644967981),(1159,31854501421),(1160,7262018788465197),(1161,14664681465993),(1162,20080191621641),(1163,25009396269),(1164,11689812091492881),(1165,19257708261908),(1166,27556656172),(1167,18145167022601),(1168,55921197),(1173,16107917092908),(1174,16455824414765),(1175,7189382301028909),(1176,14038137638445),(1177,32121888397),(1179,4494255456309579973),(1182,32274501165),(1183,3429327722034828333),(1184,7187526740936749),(1185,31870261293),(1186,17205419644460),(1187,32677140525),(1188,4405617082800713),(1189,32245056052),(1190,14175572082191),(1191,4186037732158766130),(1192,8390129538359856),(1193,33480880312),(1194,8989158306853068),(1195,8454714005938712),(1196,32275012771),(1197,10492578540574247),(1198,14458252261035),(1199,3802284322018827736132),(1200,17479753039935),(1201,2254795924505392671),(1202,4330009839828230702),(1203,2038411621419466262),(1204,17211863168158),(1205,33485061790),(1206,17211863153723),(1209,17488497177779),(1211,8982881165143070),(1212,9575172178977294),(1213,32131618442),(1214,2356472129820057943578),(1224,4511776306692149296),(1228,14456099517578),(1231,4510718985865551880),(1233,32677945038),(1237,34154291216),(1238,19664387989023),(1239,4403896404685320),(1240,6413466508487729),(1242,16868803955348),(1243,1984368424414622225),(1244,65397431),(1246,16524813638827),(1247,8456776676569653),(1249,8352807317954572),(1250,8315628488251912),(1252,8742241948435002),(1257,4474125997360578078),(1262,7047477656097414),(1267,22279223282185),(1268,2253462072146317826572),(1272,16246162671661),(1274,2346092744527199895056),(1278,16798722586681),(1287,8742236311290417),(1295,27556656267),(1297,936562566986574133268612),(1298,2273281400645126534294),(1301,34154295320),(1303,8735636018463248),(1305,4582913875908519983),(1306,7258858735018511),(1309,3716535675418321423),(1310,14177451123215),(1314,6556808622396967),(1315,2996110820121608),(1316,14181890072719),(1317,17059238935085),(1318,1903623088886805453841),(1319,8174478147244077),(1320,4476024992066208272),(1321,32939009701),(1322,20081805642249),(1323,4403688673844193292),(1324,8953348190953535),(1325,4329869659626045497),(1330,16246162674733),(1335,7047328380232201),(1374,17488072966680),(1375,1425851153999216145),(1377,2347067211861076795407),(1378,4259570595923810318),(1379,8951003642339855),(1381,17281662946454),(1382,33472999029),(1383,4584114269339025978),(1384,63267372),(1390,8739901728104975),(1393,12528164811287),(1394,33484271799),(1401,32407636108),(1404,4582848594007068737),(1422,7444245411029359130),(1438,10351429409852934),(1442,8460564864276634),(1443,4511847229231805581),(1444,11689811822270993),(1445,8458834905442369),(1446,49102996),(1447,8953350195830862),(1448,16519684743246),(1449,14536584461827601),(1450,8458837179793969),(1451,4582069452442730015),(1452,4582704970299638302),(1453,8455124053688862),(1454,8953344420774430),(1455,17144231350485),(1456,17471419744820),(1457,4584112345193677342),(1459,4473984848106652217),(1460,22962928652814),(1461,29041194166),(1462,8736602373504024),(1464,8454161580720656),(1466,7047339143139972),(1467,32124517519),(1468,61180557),(1469,12803062399551),(1470,34290130075),(1471,4440942374047241),(1472,6202226479495185),(1473,60115500),(1474,109216),(1475,7466863474795025),(1477,31862131341),(1478,19670831480345),(1479,4474757048328051264),(1480,2183723905202792456),(1481,29046901269),(1482,11757019470257681),(1483,1317446930389803532),(1484,3176519818316635687),(1485,7191367228096564),(1486,3212342808156334604),(1487,16520083439661),(1488,4257672150975017525),(1489,4257883250764044813),(1490,3826243861036171294),(1491,17488499274923),(1493,4602091561884377103),(1494,1126911603716847842321),(1495,7188484778655774),(1496,581287252912333680251515414),(1498,4511847229231824555),(1499,14177456390159),(1501,33737496207),(1502,7187526471714861),(1503,16524812834447),(1517,14458251208363),(1519,34290891963),(1520,8738247345995295),(1521,12523604835871),(1522,17479753039418),(1526,1755617213909839667247),(1547,8455126322799134),(1550,7049665920908827),(1551,1755617206752138779149),(1582,3842321367702025),(1593,2430751112710671),(1601,22967089926670),(1603,9575169089870860),(1604,65376951),(1605,31326309029),(1606,11442562909900849),(1607,31453435533),(1608,32124524173),(1622,32124524175),(1627,55913101),(1630,20218437193222),(1632,4584395744453362234),(1642,16520376819785),(1662,6203463698511889),(1665,572136380112040783782408),(1672,2021522502998576649),(1679,14589372738180),(1683,6731988556128399),(1684,17136834146974),(1685,9293627272469001),(1686,8458838260875319),(1691,33481142455),(1708,14664681472653),(1710,28641955981),(1712,3212343361267591694),(1718,8848005273324694),(1725,34156388368),(1733,8635866365903501),(1734,8812545215921835),(1739,7188485843747358),(1740,32244031534),(1741,4421952395627545229),(1742,38083116),(1743,17061787238416),(1744,17143288410324),(1745,8423658467700885),(1746,33484024504),(1747,8742591207412890),(1748,12674635349149735),(1749,8458285149624385),(1750,4512023151092253325),(1752,2272847611142675662896),(1756,2165675700058606089),(1759,3068227756445686286),(1761,3427669027654228517),(1764,4257178062232246798),(1765,1967268544432590345),(1775,2199348791139014054414),(1776,3212343360462285320),(1777,51726893),(1779,4258094783273662509),(1780,32258727981),(1823,4257178062232508942),(1824,11439871954783236),(1828,32258726445),(1829,3429009813364828693),(1830,14045668518020),(1831,9293629689696774),(1833,16386940523068),(1834,8390129521840188),(1835,4530321090593528986),(1836,3948291779481094),(1837,2021314009179900425),(1839,1116113932164714569946663),(1842,4257389157724477966),(1847,33482459832),(1850,33350871717),(1856,3909869936594441),(1862,32274457229),(1869,7436019187087405),(1883,27433719439),(1888,4401152509595623945),(1889,1570932611300325607438),(1897,13764334261897),(1910,13631055532167),(1914,16524545464485),(1927,1172794100178552107537),(1934,8988467076365995),(1935,16792290404405),(1940,9856649445257748),(1943,3068227749865069581),(1951,17281527941772),(1952,1755652461492973095444),(1953,16791486146613),(1954,33604335274),(1955,16449637537418),(1959,2182032437815811080),(1960,28507699805),(1961,6414430475681855),(1962,8390129521840177),(1966,16523732291216),(1968,4582212391638433296),(1969,3824622079504838672),(1970,8949357889486905),(1971,1155122046089725489681),(1973,4439050068921750148),(1974,1425216662904513032),(1975,17062860980248),(1978,4475746135286821000),(1980,17074682363928),(1981,8457047932960826),(1982,17486999224344),(1983,3981272694927889),(1984,2301058784473187627537),(1985,2291114278985471686720),(1991,8739488593379864),(1992,8947292812116504),(1993,17061787238928),(1995,8454714006188048),(1997,14502016138883604),(1999,17481620295744),(2000,9861873201868313),(2001,9575172178977292),(2002,4474758904415289880),(2004,8739762398593552),(2007,8386548874665013),(2008,2217903907210538852494),(2009,4472927392249422345),(2010,2179891338796041256465),(2012,1163698193148614210036870),(2013,2254795510572659217),(2016,34290919625),(2029,8777844836622985),(2032,1043558276747616858641),(2033,2254761083292252940848),(2038,4584186297704863386),(2062,730035684880284918280),(2070,1118583691111832584),(2076,8947705116393019),(2086,33476151444),(2087,2003120250418372100),(2090,4257390680574286350),(2114,8536398520849),(2119,8601373761398897),(2120,8458009466409025),(2123,32528492181),(2126,33609554571),(2127,49888918),(2131,147225),(2132,1587239527471389704),(2136,32139748506),(2140,16524806543015),(2141,16524812852395),(2143,127648),(2144,33073499286),(2149,33609569931),(2150,20217631100425),(2152,16519549718592),(2153,2291726979639946567695),(2154,8454161175708176),(2156,66646641),(2157,211743),(2159,32274501324),(2160,20217227660815),(2162,203557),(2163,32932193938),(2166,14937676148390),(2168,28506688165),(2169,27432946341),(2172,33604335282),(2173,201515),(2175,33350338739),(2179,31871313050),(2180,8460566474102938),(2181,199463),(2182,12674635214932017),(2187,3736558744915471),(2190,16317982808177),(2195,33350345961),(2197,151333),(2198,16524545479372),(2200,32931145362),(2203,10351841726713381),(2205,22967089928777),(2206,16934037429895),(2207,9914834029647),(2208,20493313791503),(2210,8424963868018824),(2211,17208107947659),(2212,12674635214933092),(2215,31858448013),(2216,33484300984),(2220,66942647),(2221,17487022116011),(2222,4261783715721736),(2223,14590044352658),(2224,17144231340728),(2226,219935),(2227,31326308996),(2229,8670227179314823),(2230,34291176167),(2232,4403895196725782),(2236,33350342356),(2238,389390747736080220227266423816),(2244,19662509981209),(2246,110737),(2248,34289608370),(2251,53291148),(2254,18710634963470),(2255,9856648229432337),(2257,7444104398663094806),(2261,32119529615),(2263,34291184318),(2266,34290919608),(2267,171793),(2268,11547632702624264),(2269,19661701529105),(2273,850138279326084241416),(2274,2092913038018228756),(2277,28494080647),(2278,28391763361297),(2279,4403894786731016),(2280,14548702177541649),(2281,32931931799),(2283,19737274522126),(2284,20217633197574),(2285,22962928651278),(2286,16863704746628),(2287,8322989976095),(2288,127633),(2289,17556539285179),(2295,6507216178322113570),(2297,19257708261896),(2303,12803046144542),(2308,1533938094001367048),(2309,2092913038017704470),(2310,171807),(2311,2356472129819651091470),(2312,17280317884556),(2313,28507736741),(2315,34291184366),(2320,14595962014349),(2321,17213353486002),(2323,33753787108),(2324,16245362595979),(2326,65137383),(2333,11757019470249489),(2334,16313948932740),(2335,33737500306),(2337,9575582212036616),(2338,5357938585176137),(2344,1089476767167578647566),(2347,10066997341336081),(2348,19661164658193),(2351,9577920825401864),(2354,10071464107322385),(2358,8601357543961),(2363,2356472129819655290390),(2364,2092772303622672908),(2366,32931145365),(2368,23376050819604),(2369,9857680237408788),(2370,62212749),(2371,2092666197649927188),(2375,15696548432533),(2376,1587452352362197524),(2377,28494080651),(2378,12806291783231),(2382,6414433838246534),(2384,17058553428539),(2387,28395928567313),(2389,22967089928718),(2395,14175577119366),(2397,29046938245),(2399,17074967653012),(2401,33350345965),(2402,49102988),(2404,1118066216630608997393),(2405,49096844),(2407,29046950533),(2408,8600948530509836),(2412,8175853869495859),(2413,6483561458989068),(2414,14872046813837),(2415,8742248285587529),(2420,17144229513944),(2422,16524814698700),(2424,27432143497),(2428,31856088719),(2431,20073078082061),(2434,32126883471),(2435,7258857692535430),(2439,39489129999),(2441,20285681063973),(2445,20218436406793),(2446,6414433838246543),(2448,5480289836332244012),(2456,19661701529113),(2466,32935873173),(2467,8988952148429004),(2468,9859947973849620),(2475,64072388),(2476,4257390682329872429),(2477,8601229325293621),(2478,4258306848361576504),(2479,153),(2480,55937172),(2482,34290362002),(2484,7516303142908367898),(2485,4402421487757457456),(2491,1425851497592925201),(2494,11759356201950734),(2499,33350345893),(2501,17143959741093),(2504,2356472129819651091473),(2505,2256064555840213516),(2506,8742592824322252),(2507,4185333223974271023),(2511,32677944012),(2517,17075376609996),(2518,11757019066809873),(2519,65137387),(2520,15971962423431),(2521,17488500085946),(2522,14590714915474),(2523,16524543891627),(2524,34275423914),(2526,53310635),(2532,10877042236038),(2534,8636695699350187),(2536,17557085610733),(2537,31858448010),(2538,14595962014368),(2543,34274628767),(2544,65874060),(2546,33609585803),(2548,8742248823246024),(2550,34291178679),(2552,34288008315),(2554,14664681465997),(2555,55872021),(2556,55912517),(2557,3875716219019788),(2559,64072340),(2560,4439156315417570995),(2563,11704364718605),(2564,9574622290518540),(2567,14041767813261),(2568,4601074521699088026),(2573,8671808534978198),(2574,4403895196728857),(2578,7472851218407561),(2579,8454714006200856),(2582,34154339983),(2583,9574622286846984),(2587,16512034308657),(2588,81559),(2593,31869743317),(2595,49903267),(2596,19662508932622),(2597,2143250051603105601063),(2601,1172955489857966715412),(2604,16245362606747),(2606,6552823029590573),(2607,4403828865601927213),(2609,8777707397670546),(2611,7224499296082059),(2613,3428937933191396881),(2615,10068167992557078),(2616,19662099984910),(2619,55405747),(2621,32946903764),(2622,14592597373077),(2625,8777846451450039),(2626,32946890917),(2628,14872049169556),(2630,34290916539),(2631,8739896604500495),(2633,6849877466093221947),(2634,8950997208299039),(2640,34290130107),(2642,20217229233679),(2644,4403896404685334),(2645,18151609473545),(2646,109201),(2647,32932195507),(2649,31455794831),(2650,27687461007),(2651,16863704746637),(2652,8178677567555720),(2653,4403895196725768),(2656,19662106279438),(2658,20080193718788),(2660,34290916542),(2664,34290919656),(2668,32944015572),(2669,66940575)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28147,get4 s28147 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28147 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x274a84e4d78651274c99a8f0859a0878a9e2a0a35e1da823e345982e4ab827a28aa9760b18ed23b5a1b62e9a8e226c976e2599735135cbfa4d897ba60b87a67da93c903bc59a293816603b891a4aa4167293859a25792a903be6be293859a08f80ee13589d205992aa24189722e28dae1b8a3c21668baea6497be85c8c9676984552ebca4e4ae96d52e2c4d6274816603b8a4e358a3c2010859a372909e2e289922419e3a2ec91312e2c0424278a4e3588dca25c8bae4829b1a90b49d32938d6201089d23728b8a3788de642d4b8b2748a4e3588dca166a42e8b687e1274c23e10c8dae13582ee03b8a4e8f08042166a17e2748d2e96792aa239911a24489061b8840282690ea0c98a962e28dea26790ca4f090d739c93a9432c7ce1e581c601385865f650c3573909a61650675398e725364b8b43aa17e8f0804235881c62e24c7331c90a2426a3fe41990bb1d19625428c44e0b7c7520b7509b09e9196a384c7331c999e1d1992531cc7521cd994d2e2c2620c98a960508dea014887a2e28e361e58c723e88dde14ca0e670d9fca0f5a0e93e8dbb671e9e0a76d9e0e0458fa131cd7023779bb671e81e277049d3293823e1358d62974804216692aaa3d8c322b98c8e44846e7296827a09f9339138dec657394da6169f02618444f54b947253b817654042df1cd950d03bc23e26689a2a428076293823e01080ee30d8b861138a8626689a611582de0d044d72938d62974859a1b944cb1329d3613584e26c8487f42b8d2908fe36aa6880421668d622939f8231c84362ec8bc21b8910a3e1912242b90b642889a28c885e208f803200f887e274895e42650af2ff8be60f050a3010a9a22ec8bc2448910a8da843631c859a29390b6323a322257870a426d2aa0f048030cca17d1a3c8021a34c738da8442a684bbb4128921184d96639c995d166e17e293a31a439897e25a8d6201081362eea9a21668dea5ef83128aca91a9e881c631c8cd6291a2621cc918a0ba912a0cc90963779b6e6c986126c450976c09afe1819af1419e3fe57e459b0108bbaa688a4e439859a46e87cd377d15a1d4976d356c01651842970a58045355d34e39b9349296ca5a0d5c3560068ddd0d5d3124bf9302377897e25a89864c6931e35693165b483563f982fe3bf930e4d68d55377df2e4c44d578ac930929bc97e0d24a5b005932d1acc0b60144017387935629686de261a6be00581361ac86de4fb931228c93424f78dde42546b31b7906626193ee9af931228c8a5a04d80164d0897e6ae83120d0824a3558a6e4dc93ca1aca8a5355d066261897e1b79aba0c48342092a6be4c480164d08a5a04d93ee25a93f635590974dc93c9355c27a28c8d561aca3467cd506724e86de501897e4fc896a26193f64fb9292319938d302caa24af4a5b3879af5204cbfe33a466b441866a43b8e72435466b29690fa43590961b7801a44490a219a91061b890ba20490c1296d0d639b9105204c28239b90fa9af909a9368e5a24e91122048176432481335888120c48dea0b9a42e42b893e93b90e1232c99a269a769128c99a23286de6aa8e6e6a9438b2a18a8264787310bacb52393421f24e96aa5c399d1081e86e501a10a6794107266810625ca42505ad8ee1b0952d041c16a2a183420e88a8229f899a2698a0627d809a09c810622f84360e282e9041c9a6266809a041827105aca0627d820605a842e10a88bd081c09226689a62818a0e27d82720cc8106296843622f416b94280920e88a8229f89a228189f608788be2cf9066102921613f8c0a128820605a9061128c4a2253852207144a305b9061087c97227d843a08784a20e88092269816e9d88051128e81e128527700392766b984a66b7527712f84aa6d7525310b8dc9132c4ca74d43970e5839a0e79fb13cccf3212a84d68045247491983d459d1667494f4b3d29cd1492cf321299cf138ece3a73f4f8f73d8f8e7504f4b73584a67364e3b74784a67524d8b1c1924674344cb6b784ca6b54aeb3d28d8a1388aea3648d9a7e94db711d8135360ce3a360466f7a1813508fcdb6286866e08f524713584a673b521b06181720144c7b31e902694a8ffa1ec51d77e59d52138a0ed456d47a4a6934d450e17685ca289440e0c21319d2943dc8864f3806672050bf3018abe45650b30cfa58a0c3848941cc09a0248345418ca0e28189a65114c7b31e9bcd409e0aa6df84e6409505b6f684c26fb5027761a0a93fade5e3fa4fb30978fb1407dfae75984e28444fff6de9aea1389b290a5c2961484ffb563965206995c13fadc6e71a84b271d4fb32c7833d3d8cc064ae8ead362cd8a7588d9274b4d8b36394ad23fc8fe3d848ef3ec8d8a23b4a5329485193f2cbf22d28c4d3e3c4a674548ff4678d9a23f9d321389f6d3d8d19e96d8d9a5d14f4b4fea0be363a0c93abcc0647fa28e1224e9749ea7d13a3c96a0714e3371f9b91388c19e06995d1333c03e0089779331d7328114c7b31e84c212c9f9531edf3a139a029) (ReplayFast.packedGroup 6 0x63a6be15d8d1636185360c886128d7876a15c976a09289c223986765db915a377880a3e28f5a19280e674fa0f67f38e722e5467719d870277d9d921819ddd1c0c0e6765892a6ea467778680e6766461337aa7c2325802e94e4537293859a010823e85f8d6203ba3c2135846630d869e2b88b821e1a3a61b88b862db818a43996ee063a6be0d892aa244890623989729b0824a0c982e637a8e361e58536184976e31c9df1184c79621c86121cd870219d9df1184c92218494be428855d184c876184492339c994d21ddf027bf95ad21ccbfa0d2876e57f995e7c0994514dcfa25db915a3778e728399c367f286ae83a446741487e285d832a0d8418f85f80ee08f80421668d62293818e1a78d2e1198b02448905231f87e285d832a1358361119c18e85f80ee35884661948872392a42e0048c29119ca4e4a98ae208f818e358869e2668a4e43980ee15da3c2010859a10386e21a38c565bb8b826f4804e1e1a3a611985728d797be9f087960519922144853615788763888e0e7844877166899e8f090d515cce361f383121cc91ea4624467358818e1a780422b8868e2e0878609d823e0138a4e43980ee5bb8c56166a3c29af86e210384d60628dae267899a85f857609283320c989c294ea97200b899221da35e0b9908e1da88c20d88466248857239c915915cc5723cfa2ca3a4835a24c95d1248c92253648770138dea38d90661e58c961578876248d3aa5db90c11a3c6e229390e635884e3392a9421f3418f08f869608f818e2b3a9b1063c59a267818e29390e69af80ee15da3c2358868e24889ba1aa90661388e7262798a661595de4f09f028e881a228a82fe6208eba3b481ee4088972051824a624a7c24be804d138ca4e61c98661389ec6573984661889962a7897237682fe5d6985d26eca4e43980421f3909d248c59a2bf468f06381e7010859a32386e216c9121063e17e29390e603b8d62257818e392a9420049a52081418f3588a4e257896649b816685f90e69af80ee15da3c208f80421668c7e5bb893e251804e26784d61a385b21aa86e2103818e37a8c2a56587961ba906609d8146648855e21d9ec6573985a06781e521de3fe39c98826159fc24f046eb0d89b469f0418f358818e8d7468f6c58c8226e8361063cd161f383128f1818ea3b86aa0e28342092868e1ba8e7253946eb5718e72629a50e624468f61c986653698327a8a389194c23e0108d621a78d2e32044d71099251087dae66b586066b8418b1119fb503bc04208f80ee087818a135865242b83c244a8d621a78d2e3208d2a5ef918a24292b9194ca4e13580ee06283c244a81260879b4219492f678e97be21f465313580ee06283c2166895e85d453762793c29fd95dd135c0ee06283c244a8126358a94290b8de612643c74a88cc27aa420790b8a8a8f080421668d6229385b2372910e4488b767d8418b29380ee8f0823e010859a3588b522748dca062a42e4488a8a2a48de23798d4649084020f19eba2ee89c2a44418b08f8b5285f80ee010818a2578966320893e87989ba6c58525062c23e2938d622748dca2d4821e85f80ee8f08042166818a26485361498d421b884024d18d4621d868e439832a6d682064148dea38d8b5ea5787961ba865213587521db85324b246eb2e89fea7ef8bde8174207166a3c20818a4e358821e264887685f90e66d6915a37a8e361e59dc11a3ca4e358a3c2087859a062899203b823e274853614988760518c561a3820667294069fd90e6589468f2938d622748dca08f80ee166a3c2087818a264853614986e2087a17e03ba3c229390e66d6976e37a8e361e59e123839df114dcd6237284322d48bfea07920a4d18c8e78e8d46a5c9e7e8d7418b315823e2938d622748dca10c86aa2d483b208780ee8f08d16010859a36188e625c818a1498bfe14d90be4d18c8e3518b821ba878609d90e6495824a270a422248a35e230876a2e2868e5db8ba24ab982e907998e42693f52e8ddce3839dbd2e2c2064569dce6eb9dc6772892b32d8ba11a3c972239868e0b88b8a24a87524a5492b814a04e76f98ba812468f1a3a84e19487521928f563d78fd23b882be2768a3224a940d2e2dd127458e722e8418b8f08189274c23e2d4821e85f80ee8f08042166910a2ec8bce44889d214996f26cd818a26449d34de893e78e42e37058e0e702421f08f821e2cd8e4d087c23e0ba8a828d780762a18a7e03ba3c244a83c242b812612687c68d5821e6be93226d79b6a32d8e0e5d5421f293807603b83c28f08a828d790ae44a812612687c68d5a2b23588dca1aa899a166820608782e285c89661ba895e13589d2a13a4da19449d3166a3c203b8a828d780760f090ae44a812612687c68aca356135820626689d27b19a5a16194dd0b8ca4e01d80ee0f0a3c22a0a35e42b912a049849a1f1a3561248d6237280420b8818241842e3266a3c21668a828d7807603b83c2087820642b912a049849a1f184921aaa17e03682e20cc91ea)) (q (ReplayFast.packedGroup 6 0x4f49169123c36247191fe12380464b4448f44a83621238ad247e8e320ea814a1138b2e6bd80465f287aa25a8ff92a1d76e204d15a1fece6e17144e73ff84e613b9ad51edca860c48ead1acc07e04786b1090d332325807504ec13a09047b324292f51c8cb8241446932b78afa30f868d00ac02a565455f2488e6639c98bd132da5a2fe4497245809647244572f08b59107d12a490838e2f743d71b8855d0e5c6e293e414b25f8a4e03983960f5814a186898e25a8ce285f92220ca801a46e87de1078ac631e441f48b812649f414b2638456052841d115ca4e0f591ba0e580e62668ce20d8896a3d8844e00681c61ec8e32114d76e1b78ff9052c1361d684520f5897e24b893a308814a3389d45114ca4e0f591ba0e58136039a6be25a841e01181c626187de3388e32113976e05987b27dd8721107c3d60e5896a01181c64568ce238c43d70e5813625f8a4e039845226a849610784ca44a928e2fca8f63138b96413a5d23498d6a115898e304a6be85f80460c9a39694989860f593ba1a787fa356814a25a84ca46281be5c08ece1d384e1115c396107912a25f84962fc8c4e114928e26aa8f61a4866d107c39625f84564a3841d115c396107849611489aa04d897e2938bf2a3d8c4e1158d6a974449711489aa0e5897e14683c24a3a8f61ed44530e5897e01084524a392861258b462c08bf214688032619715125c97e114928e0e58a4e125851a1eda8f696e97091edc61a2008a4e19b8cdaa31461b25f898e333449725f84524a3839604d8a4e2fc8c4e2e58b42974a6ae35a861a115904e1258c121a4e5963a0449725f892e04d898e24e814a5ce4457367897e26391c9114c396107d12a0f0897e2938bca46e8452107898e49784550e5d24229380e62f287b610984962ea83962b48b4a33a896a326461b1d3875a67643972938bca49087b6109849636e84026f1813625f8d860108f4e45b921644580222638bd6a3188122fc869227490fe0e58b1224e892e052861a3d291661628cf649a8c2a2f98e3930acb6a8f7a219204c8121494497490897e1a5918e47c8b523508c4e007852696584951edcbca1ed8b528a84bdf9af90722eb465340c90da1944baf0d19a3e0cf4b9725f9cde3134b8b5ab96752ddc0ea7b64b6f10ba7150d5c35615f94d12d7d9366798746248446711998461d298712cbc7626f447431d089212cad3e20bd4a4313684c279944bf29084bd129c4a67004aff79b84a679d4ae3814a10232ba10d12fe8be12fa079290e8be13684a680c44bf1309ffd03bc0ee76b84be76f49d33e38f1a3dc49bb032a79126bddd277189ae75a47071c19246362499f2b49215251ca42a41492b2c18b82565423f2c5823d090c242126461b7419d221869c8906cc1b244b492304d899d243e5960d0830652c423f2218b6608f8b9d095c132047825521dcd4214947fb21d87fa03a801650a47fb54687fa554487768095f266248733298caa7e7480b1f7a4fa87c47a72fa8df51e1cc9e86c913639747031da8e2a1e546eb2ca8b2e84546e71b99f9a1839f551b9c63a181a0ad1a7c69e6f99bf21839be11a7c69e70b863a707469f1818616712468f0e883aa0f042672468c49097c25e3ec82660d146772c7943e43646530d1833a95d8b1d184d00261d45bb3cc924916cc0924a0454331693ea7b044bb883890e15044b312e905a13984b2700459b66981a2584455f35a85372938dc9138dea667d42037f5a01a77f820284044c71d38465113d1d611384ee1399cc1113db867de43d745e9fd90e2c01650243230c8838a13184ee801438b73984c244043238029d3212fa0c108fc88640e90423e78ea24f3814a695421f10984422d6420784083d683e41e72b5a57d063ce6e7bd416751a8a5903bdc7271d84a671b40e703b823e0108d62293a17e039895e059818e16c8dca4278e4e004820624f8e3678e842e3328361063c0e606386521a3418f2938d6203b818e9af859a8f080e61b884d608f8166257a17e43984e236b86aa3458d6231f96ee251818a10386e2079a35e1da87ce8f1a8ee425838a087844e07586e60c88a59113dace6af86066b2432324e9ec6a548eea4d341e715d8dea30a86ea565a95e1e599220cc82760c881e6113834a4288e7215794d1079c796079853616e8e725d845bb5f593e6067960514dc76e1cd878e15795a9079c5361be87a669685ba4a740e708f859a03981e618481e61668289184d34635141e70398a4e439823e3588e4aa50a42e3788de63518ace07987cd15cccb632a90cd14dd93264fa4da63044671d6a8b9039ca4e0108d621a780e6448868e4a940e7358869e266818e85f8a4e43980ee8f0823e010859a36196ee6f4818a13584662b88b5e2db8c362e086e21e1a3a6039833215c97be1e583224568dde7de9c3683a9b7239c976d0c8dac275c863676340e7293859a010823e85f8d6203ba3c2135846630d869e2b88b821e1a3a61b886aa2e18b6e0629bd243996ee26689aa) (ReplayFast.packedGroup 6 0x151a0c2315820a83b87ee167843a2b8408b8148b6a83082da987a0ee0829dfd016c00a0218016814843a8408b6210c84068309fd60169dfe022a112057903688582da02fa0ee825870a47e408b002808647c405b00281563ca901a05791f28444017002801610a9c41005c00a00584f21ea805a83e808a87980f32619bd1022c00a00584f201bc7aa018c97e6f4405b002801613c87aa10ba1020ff9fd62da8b16221805a23993ce3e99042093405b002801613c87aa10ba102109a0c20ff9fd6a079d46366823d005c00a806842610a842e0ffa0c2710a1027f590c602b855a005a6363c98f2a3a8901a016a0fa2c588862e79c9e3659e9a463a111016dbc600240070018009005c00a14284720459d45001c14e001806e239a5e283e400b0229fd6002912a0f080166de80622c99c421278059018c08a7f59f12005800a095912a0f0868e6de83660bd904a0169d6e71080b6018408b7c48016002825644a83c21a387aa6de80ca26e81c20d98942018ccca45d97761c789f1016c00a44aa0527e185d68958061002df1203c9c42005800a0d8808a01681ce7f580ae45f8bd61ea801283b856a0f88f2a3e09bd2579905e84041cf30187aa6de8319022cb6a2d88089016c00a7519f86073a10210584427f5a0c20168f1e3c1a5fe0efa6b618aa0fa3379e99016e0c2005805a7e141cf03c9c427e1922a3c0a2160058c5607382f27f541cf866856a46a400b03c9c420059f8631581ce01884f63c0a01a0029fd6105a1022d882f3103a0c27299cb5073c7aa6f4897e25a9221054c916025928103cc01610fa0c201e892203c844684040f33159ca5022c8f6840407b02d9f865d0862a0109e9a020823a07386b20d840738309f860ef903e0eda0fa840a6b618a88b224b405b89b91a9005ddfe00580727109f8601683c20498b2a81480623c18f4632c83d101cc05a0059dfe814854e7e18072108841a840a0c22c6848e289407301680160f081268149dfe7e19fd602c997a3c78f062caa0520efa0fa5bc891622ba96e84085ce84440170169dfe0059c4201c84f6806a2823cd8f2210487f901cc016710805a77f9f860e487aa111843e84084128308b1a2d89fd69878f1e87d80724978cce498a01a0228be211ea0fa1bc880e01e90128278cee17b974101cddfe7f5a61e3c78f9e830805a01f9f861ea9b7a2398172245890a83e807a20d883e827888226aa6b618a97420109e9a08e8d0217ba2620cc832ea1280521c3a1da0bc40170369dfe0169f86710801613da01a8a08f36872806348aa1025bc83be83e40170169c4277f80167c483327a69f8601880aa1ea80f28408b1a2d89bd232783869af838225f898625a8166a5b80ea01ca0f903cc44210596f28309fd683e862a3ac40170169dfe1eaa6be29680163159f120cc9e9a0aca0c2110840e8409fd6729856e5bf93964e8a01a568814a48486ed016ddfe751912a03c81527108ce61ea9bd21059fd6987805a3c7415344a844603cc0f283ea1022d89f862c69d4644a87aa0549c4207580aa221a9563d48ea6406824f2e681af3279bd1054d12a1049f868409d4601a912a3159fd69878f1e3ca8f06406903e10f9f868408b1a23f9ca66d440f3840912a25580f210f9c4103cd12a03c8e9a885a61e06b40f31ea9d46075866a7e180aa2c6912a48f80f27a6815206bc40e7f5415301a81120e4a61e8278f1e0938e7d03cdf8675181d602a806a03c88821ea81129a28ade7f5a61e06b8f1e2498f063aa922a11381522644adf1039129255df868408b1a751806a44aa0c22559c4207580aa2ba9e9a2be80f22208ade9a2a1112bedf868309d4601a83626de8e9e3c1a98a48aa6b65d090561c783124784aeb01a862a0ac8bd2a624adf840a0c22d88b1a36594aa3c5901a8a44ac7220a689255e0c27e188ae1049fd6827862a9ad892f9a29e9923dc4167f541af02c856e06b47fb9879fd5168c3327a6450714185a1054c8e605447ab0e39f111c4c34a1abc6c6248450784086ae6f1a0f9072c78607244e746384e61468bf22d08c4e25f91ed139d18e14184e513bc22240a44e70cc8f0d128dcca76f40032d980022e64387113897e2619aba9109262006814a13987129e484a224b838625a84ed0e1c12647282f60238f2e38383851c4c01a25f92629e4896a335915a409812647282f60239aee6c09b066c28c266bc44a3113897e2619aba9109262006814a308896a98384e633584ee04991ca0bd808e0e1807612844ef40987fa5db44e7113848f0f093e2127444f57980463a38e32052919e113901e3638ac5113c14a139844e13b8986011a6be0d8912a1ed8c06064848e10f9da64ee8aea23d80c225585c513bce0e13b87ea1ea99ed123c046139848e0d8814a1c487aa2b1c96a171471313a9f8e6f99b2638081d60bd919235644e7123897e0d8912a301870a1c4871619b8db6110843e46782e60cf80122618f6238c919a3ff84e66dd9ae662e9acd1ead19e9688d8e))) (q (q (ReplayFast.packedGroup 6 0x168c223808e0a37e806a58380ea568960e000a6be0399f060168c22071976e7819bb252391265869ed66ae8d6e9c3912901ac97e039896a006a6be261805a231827a2aa81a224d82fa0bf99268ac8dea07197de9079b025688d6ea089dbe360918a3de405b66993f266c96126628aaa5464017261a6be006896a25f801601d805a39b806e01a81c6456800a6ec949a022955a5538072520408b03a96326849a0201cc78a55f95a101bc05a39b801601d89869af801a25a897e071915a01b9dbe0029bb215f835603a97fd016c01601d89869af801a25a80e625f800207185c6001806e6ec807203a94ce55d805a55240735fe9a3267f805b15f8c22016406f01a9dbe33a88061129de501adda6568842a46182f60d840071718005005c9869af801a25a80e625f8c560718016171806a01b80072969412508934a50c80064e6406f315800201b94ce15f8cd62e8406f01b962e5fe99fe683827a2318932906a8dd01bca3203a806e602964a1e28fed01bc0ea28c88666418fda3f98fb63b2888e643a85e23a980501ad45a6099a8e55d9a3215f936d005c96a071897e3278e6e5d5800a0059482534955a0d5954e1e2957e016d5a276f401739b86d228d8c5600597fe58c9a1215f878a953906d005c0ea3359dbe1fd857e3fb95bd002ca5a4e794264d3943650580071e28831000c7aa016801a0058002039896a0718009000c00601680161b787aa9af8a5a25f942a000a10e261941a01a8a4e25a937250e8cd64f6a27641d8fda24e8eda7d0830101ac7aa0018626005c7aa016801a25a8015016c06a01b8e6e01b805a00187aa528406f01680061ea945a00187aa5b8406b1ea8006016805f6cf93fd016c7aa03980064d54017071976e77f400b2049dfd001c0028439b7a001a0520029dfe0769d467c4832a8588ab20779c4201fa6be1ea801624f896a2598a96042907e2df8e2e3224017001a0520029dfe7c483820769d46000a10e1ea9b7a5db858a1fd904a05ba0ee4bd8cca38d8ffa1b78c91002c00a0e09f11002c00284387aa8d54007000a10e0029dfe00180161ea9f12335894e5bb8012a169346a5a995a83b9fd680683629ef84260a685ee522a095002c00a0019d460059fd602c81d6710842a000a10e7519b7a7e1836201a844610fa10283080723c0a21659ea3b283b864e195a0967a3870a04f9e3a1f440070059fd6000a10e1ea99228069f120169c4202b808a83080be031842e024a10201b8b664a09dfe0cca1c27a68f2601782b23a880f6220888600140c71ea9f120169c4202280be0058002843845a3349bd102fc0167f5a0c202b80028439922806850a7e180be84080c677f801283b855219683da3c78f06451862a16840c763996f283e408b110805a71087aa1099f867c48002843992280680167f5a10202f806e06b808902fd22a3c0a21640ba19a72f9dfd022c0167f5805a7108002843992280687aa335800a48a8f023c5902e4069dfe09688822ae407b9af8349016df120058002843805a3278cd225f843e10aa1028308d9a8409fd62d9807e000a10e648a01a1ea9f862c68202004928201ea0ed016c0167f587aa6f4805901ee0c27e18552022865a77f83de01ea625022df86830865a3c2846a9ad862a5d086f24159e99016c50a000a10e648a01a1ea805a77f9f8610f902e3c2a0c23c0a6b618a83be7a6a0fa22ba689016c0b6253a56d005c0028438412710800a33583fe0059dfe0759d467c4800284384127108cd60ff801677f80aa7e18416840922a3c48ea2103a0c241281820cc9e9a72788822219c9a83e40172e192665df8361002c00284387aa3359bd1001e1e683e40030028c561ea801681480027109f1200181e20779d4677f811e0229fd6100840a01680ca830a1022b8a0ee1fb8b6215280be13fa6428068f422f8901689f8c6d02fc00a0229fd6102a1020009c42005a05200181de77f81e275187aa16c8152239a0fa4f38b162219919022c002710801681480060789d460779dfe00287aa151808a16c81522398faa081408b005a0520009c427408002710801681480060779dfe7c4808a0da85d63c7a1f600281e275184fe80692b61bc8be2151811e1ea9b7a16596fe2528e1e24987d698380c60338ab2286880619fa0c1022c016814800271085d68858f42437a0ed001c0027108016814800a3158006022840a7f58cb2169408b1ea8ae233a93fd001c0068308016201a051016c1fe6938525001c0027108016814800a31584361008ae27f58546175a2163d08505000c00a02287aa02180029af96e9000c016315800a10e8ae2840805a7f5808a8148006806853a2f885261ea888222ba0fa2c580023ce88e616c408b0058006002808a1019fd5022ddfe814a01a2f8800a2daa94a88b8f2a10e901a10ca102830815e21da111001c00a0169fd610c8005016c4060024007002805a13f9d46005a0520228f1e3aa80be77f81da044800502fc016002805a022a2163d0a052) (ReplayFast.packedGroup 6 0x86a836a39d805d0f8ca4a022405f001805d0f7e3be24842971f182950dac0060da945e50043db120847e0fd43bf4fc80ea54643b7260804625781c50dacfc6039944d0a1c98602240d302e80d20a19ee90d7c7321cb85de1f742f30bc9be90d6d6ce67b4107266810687843030c09f167ab864279043030c09eb618f9e350c0c63a18d9e490bcdc261819c3d0b6c97202242b39fb88950a6c8c62658a22209963a302417796ca0a5052c52677a8519022c14a0a9808a58c808a0ac82f1022c14a2638176039808a0bc829a6528e6e653429b001817625a829a039897e0bc82da2798e6e67f42db0bc817625a829a0688bbe3bd8fde3bb82fe1dd80e625f8aae6809a329af88c6955953e31591f609282da374a7c29b4a7ea68742db05d80e668c836a9f698fe3db892105dc3020b6817662142db0c0836a68b96360a9c98e00641770c09a3a0bc808a654836a68b817639b99024dc9a35052c36a05282f1022c2f2022836a052c3020a9408b022814a0c082da18b82f10b6c97e02282f225a80e6263a2b20d7829a00182da0ac96310b6c2f20b68e6e67f97c255f42db0bc9a025f1957d022c36a0c082f202282a768b80e68489a25022c3b6479830202282a6039896a6008302039963600182f207195a24dc87dea35408b479800625f83b60ef83120c082f21b482da68e9632680896a37aa2b209e829a071929a5ff97c663f835a2319e9e3548ef2907808a3da8a0aa35866246285b61cc42db39b82f10a9d1e6001897e0ed83be0a983020bc9a3658b99fe25aa2b209e829a56e97fa5f098fa9bb857e8e682da2768eba3b4902207b83d3092814696543bf0c082f29af95420399f1d0edc36a0c083b61f19a2e47980190ede88e0a542db0bc86be0b643931e2a4ad0dac2f20da830239c9a390dac2f239c82f20398e7668c43030c082f21b78e5a68a43571b780790cbc6c6905430339982f30d58a4e0bca31a4fb42f30d580e666882f2662832e0a6a6be5458302583827a5f78367068a4ca319a3ad0d5d99e0cb829a0c0960e0d593ee06882f29af9516662999a231827a4938aa23948e6a66899960d9a41e35b8d760da909224d8fbe37f969230b80150dae6be545999a0bc998a0c0960e39499a209e832e0a688c60d593ee0688aa20d9a41e35e98d61b08d4e28282fa0bf8a966498a8e48287321da85b692843670cb829a0bc998a0c0960e9af95163748dea60e89350d5e6be54582f26628302583999a09ea95a176432f0d5896a0cb4357039896a86899990bcc97e665999e0bc897e0cbdf3e665430343a83010c6c74a00043036668aee006a1a10bcce6a03999990b6c6ba54e42b339b962e03996b10a6d98e684829a39b9a0d0a6d98e0399a161b78e66682427f09f9181096dc3a23a9ba1095ca467dc424f1d1952d08fc2b27b8833279c423326a9e729b58232529a035082e6be29b954d081c27a8cf40af02b90f5080c27a90541ff010802e007a52631041cf85d8361053e58a05341af049899e124415f7299ca9056de0232a9df9055cb0637b90b63df8d65047c75a18c811e000414f8a7867a298413f44f920e2fa8bee49d8a95044c1120009e6a12b9e71047e00612ba03d045c1161299c15045c4c21369bf9044ca422bf410b234a7c9033c91a01140cb146891a0f040c70c3a8cd02fc0be7259e9102fc0be796860a7d540bf18d9e8102cc30648e40930d1a8b246f4073174875d001e6be296801a25f8986001838a1b7941a50a935225a943a4e8800b1e288d5001e6be01c80e625a8986006897e0018e6e456800901cc0e625a807230389869af8a5a006897e43493f250093f64d093ee28d827a01b893a28ea8861d8876a02c4073261a6be296801a25f807225a80e602493f24fd93424fb8a864e388321e887ae4f7a2b24f2409301c80e625f9f5201c80e60068d5601c80e625a89869af801a25f809250da6be296898625f801a01c896a039801602494161fa80b32a18831024ce6e0014073261a6be296801a25f838a1b7941a50a935201c897e006838a1b7a6be296935209e89865068a325189aba25a943a04d87521b1809209290223b4a1b6a3793a1024ca3a0e2a6be296a5960c0834215085760be8ef901cc93a3e5813501bc8c621989962a6882623b406b3319fb9016cbda1518159005c9869af801a25a80e625f80020059f0637e8e0a016806a500952a58899c666690a6068893603a824a0be948e0d09aba675406b25a801a9af898600580020399f0625f805a30895a2380806a29693424fd93ee09e806e3f6976e5b4406f25f8eda3fc8eb624e8a3a0c0824a1a0813501ac96a006a6be261801600080e67c1897e0168c225688e0201a9472547951691d8fd62e98eb65489aba5c28a3a0c0852e149912a32e832648297066d389c501ac96a006a6be261801600080e67c1897e0168c225688e0201a998e00081c65db9e06449a3ba77d882623a99be6ae9c7501ac002006896a9af898603980167c1897e)) (q (ReplayFast.packedGroup 6 0x99c2d631042470a48245096cbce022423f022898a00141cf1f881cd08cc47208c81de0789c7908cdba60769bb508bc7121b3422719ca801088c0aa1f68f99085d152000a04e12ba015084c91641a41f31ce8015070c6e683c9f7a185a09105fc1d215d976e07c41673b68b225c982b5054c1a291d91b220c8fe61fb8eca4bc414f6cb963d04ae0a27088886829411b1c080a903ddbd67609eed024d04a02440f3394994102bc3121cc40ab4b096f681c97c9019c8862744063835a0b6183a081016c3a20d1825e41c86762eb4057005970213ca8cd006c12a1ec4017018805a015801a0898015016c01a0168ce66f4405b0068226015c05a0069bd202b8056006822e053405702a806603c80563fa81d6001801a08ba80d03cc0ae006a5f202a805a0159bd2084a80d02ac05a00680aa038c1d26f440ab00680aa00140af015836200680f2016811902ac22e728405b0158066018805a00095e64678986022888674f84ea7df40570068056338811a02a80660189d3e0389d42221898a02240ab006806602a805602b842e018801a03d811a0858481046dbd200640f72d2808a6f481d2085897a77d9dfa7688c4649685fe76c855a78040af01980562d280aa00681d600180f6038822e02b808a25e925a7af811a15b8556807411b0758a7a52740af006800601880ad03dd20e01540af08b84c5015c0ae015801a6f480f308b90b102bc06203880aa019801a2638986001808a10980ea10881669aea0be02ba0b9038c42e006405702a801a11481660159bd102ac3fe006405708b8055019c0660068ce207080660068ce26f440670069ba200084ea6f9842e70f800232d801a6e884ea6f983fe018825a1099c320598d9a6f489828f09a5d018c06200680aa01980e2018801a02a9bd225f89860e1801e027a59612240e30d883fe10983220599bd1018c01a02a806202580aa47280660158332726801a03c80ab019801a0e382260d1833e6f187b69ac40670168912312405b338801b019805a006891e312805a0198802006406b22f8089006c066016801a746898e006c006019805a01a801a113808a261805a099806501ac91a3368c49019c05a05f823e088806a10281520ef844e02280aa0198972a0740ab054805a08f822201a840a0ef844e022817e25c85b1019c1527f984a20469c0a02a817e00199fa0e683be016823e088806a102833208c805a0549c0a02a83be812806608f822201a840a11380f610080e108cdc0a8128066203a04e3a68e9e39e8f9e08c88390efdbc608f4153016823e088806a102817e001801a054891612584a207783bd088c23e05f80060169b5e041848d01ac41e2de841e08f849e12a9bc68139fba000822208f817e016a04a1139b96022853201a85b2256949112ac23e3ea8059127c002088823e05f800601681de1288152123cfaa006441f127805908fc48e016422370284ae6ff417f263823e262808a016817e08884da13b423f016817e088800213b973e10d851d038c23e80f405b038841e01644a71e587ce1c1447b37a831242340e3038805a070c98231240e3263805b0019702016921e00184a612a805a244897202280ea25fa6be133834a1468b4a1408f9249e8c6a3a591227c89ef9016c0065c0852646d800212a84a61418972257808a07080e211e8f6214b85920789d4a74e8e26016452f815a0462f68ca672c44ab00184a6141970212a852604c82f512ac4aa0019702487851912ac0063128fca12a45076d781e26b944cf11380ea164834912ac4a633689d2261808a879844e22181e274f44a77029ba212984ce12a80026f98abe6ff401b164857a162801a5fa44ff8e789210efc0024e284aea079bfd006c58a07483be70e897e25a89860069262022a60e67e9bb26ac859a5d2882606899bd112c97602243bf16483be11284fe25c808a03a807913fc1d249892829af808e0d2852203aa60e137c966022444b0ef81de164858a07899fa77d9dfa2ac8886022897225988be66b99c2218a3b62318fd63f091c267943bf077858a074897e498896a261a6be006808a6aea60e03a83be77d882654840177248ce2005897e25a8986006844a488808a1209bb1136e1e6131dbca7c388867c2444f702844e81344a770284de6e8447b6fd9fba0789cd90e1e1e691ea3ba0e144530d884260c841672638165112c00625a8451059c96a25f8ce61aaa6be006898602281668798459059c1c60018ce632784223388cd6000844a11e80ea059848377e888677d447b70f8b0e6ec44737039d0e0759dc103fd12a2d080fd11ac7ce1c986a1119c30a31d444f221a049112dc4683f888684144236fd9fce2219fd1106e04a254a069104c7ce1e58f99103c466131858d0fdd52e1d295010e2e8967f7436b2088a5503fd12a9db8519017c0fe022400700180e610340070da805e0fd838a0da8e6a00193fd0e2c0e60e2440f00193550fdcd5a03983f5017cd8601743f700194527c99405017c006) (ReplayFast.packedGroup 6 0x1190e643a970a092814628083e284f836e03a819207a82c23af8ec26a58ba63b6a5027949a5e2fe80b224687be47e80e22de422f1a28d0a17a404b01299ae00a8522092a6be0d28382248817a0af80ea43a970a678822e674827e27a8d210afc3e22ad42970f890e5012c02a0118522023a6be0e09272012817a02c81721d0912e00580b6076c1d20b6417b13a8029012c02a43a81ca0a5802b0af853200a8bfa07680e6012817a6ab83de65d404b07680e614c817a6aba6be0d2804a0af981e0e48ef23bd8eda3b183229a4453307680e60af99e2679853266b8546150838e64da58a5c28ab6051800667483e2308a725151d7ea14c99ae00a8bfa07680e66788d5267982be0a0819e1eba6be52d834a92c8eee3bc8ef63f08eda3da8fde3b1820648da3e6199824a13799c214e923295599369659a228ce453300a8bfa07680e667882be14697ea9af94b60d2a4b23bc8eda08182d900ac1da9af802a039822d00ac02a67981da03982be8ac993615085329af9ef1150c38e2ad970a0f8850614699d267092c666b453300a81da8ac993667980e667882be14c99c22aa853a0b699ad14ecdda7b345330af81da039802a6788a368ac99360bf9b32067a15203a84dd00ac1da35e80e60af804a05e9aae4b7a6be0d28a3609e86d28ac99760bfa2ba1dda52203a824a0f884de0b69a8669881a2231911e55fa41e218802a9f041d3074a48914bc1d266a451f074977906fc1d206f41c707481c5001db3a001451b2608005141c96e00144ef263800508ac22a001438f0e3800513acaee00143db1c283d90a6ca9e0a6406f288806d136c2ca2ca44bb0ca84b90a7ca2223e40d30a780d10d7cdee0d744cf19b8ac1132cb8a67d43cf0f3986112bd3a658844ab8ac8a75045c11600544a335a8945127c13618444972a685c90a8d162005403b00e80a90a5c2a20a54213025821104ec71a04e40c705c80c5123cb1a1ba40a704d80a5120c88221344732208859114c882214408b2568089108c8aa022441f22b8089100c8a202243d322680890efcbb6022439b2f180890e1c89e022437322e80890dac8a6022435328f80890cfc86e022432f21a808909fca320dc417b076817a8ac8e6e2fe81da03982be012827e92c981909fc17a9af834a07680e60af804a0748ef23bd8eda3f78ec609f808a25c8966697a1a66a0a3b6276981a94183230f4a81105ec1da0afa6be0d280e601281d239b9972248941e1e3404b00182be076a31a25ba95a039898a0e3898227fa7aa022804a6ab8a5e6a19a9a222817a31596f9012c006262808a0e38982a56a7aa25b8e6e6a09a96697817a4b180490afd61e59981da39b80e659841db0cb83225ad8322076832e9af834a0af8a2a1e4a6be0d28fc6396895e25c9a861df81a23fb4323076832e9af834a0af8a2a3f181d259a895e25c95866a2808a03a825346c87f23fb41db248833e2fe8fc69af834a07680ea02280da0cb82be28a82529368d1a5999ab66988ed639883222a68ba66ab8d1626d8bce28483690cfcfc69af834a07680ea022832e0af89220cf96666ad8e620c8959a6ab433f0cb82be9af834aa54827a5b142c71d58015076c32e9af834a1ab832e9af834a0af8fc60cf838607696b60cb41db28a827a1e482c63b48ed686d8fc2a38835206881da2998a723969a626a188f220984dd0e1c32e9af834a0e182bd0cfc32e9af834a0af833e0e1dab64d789210cfc32e9af834a0af8a2a3f18e5a5999a6209e87920b1a03a3b48ede6a1a1b63b18966022827a9049f46092814624383420be83510cbc32e0af81ca26aa6be64484c90cbc2be679a6be0d2961e09e8fc602280ea13f42bf9af8fc60d282be58799ea6748a3a072970a248832e022833e25799c246c9f0235a937d0cfe6be0d2808a28c80ea2489ab20cf83120c283262d791ae9b09226873a1e66f0433f0d2827a0d0824a0ae8ed286da4ca5fa432f0d2827a25c896666b99c20d997e90afd6ba0af96966a742bf24882be9af834a09e8fc61b1832e8c48ef20728eda8cf808a2f399123578bfa1f585e61db432f56799750afe6be0d28fc60cf82be24886c625c895e02291b20e142bf248833e9af8fc60d2827a1b182be022a33e3b4a1b60e48e5a60742bf0cf8fc60af87525a8a6be0d287526d5827a0d9981d0afc33e6d58fc60cb89660e1a39a55f8ed228e83125a280029af834a0cf9b561b18fc60cb83860af81c90e1ce5a6a142bf211888228e899a09e81d20689e1ea3889da3bd82be3f7824a396a55646ba5969b08ca205ba2ce82f9dfa369a2d606f433f9af8fc60cb834a6ad89221b1833e6998aa20e1839a0ef824a965a6c2051882225989e26a243bf9af834a09e8fc640889da9bb969d0e6e6be3f181d20d28ed286da8e225995850e1e6be0d2827a3f1808a8cf8ed286d8392608433f9af834a3f1897202291b22579a890cbc7921e298210c8c27a3ba832e1e48a9a6994277860827690742939dc80ae1f0a12d)))) (q (q (q (ReplayFast.packedGroup 6 0x10f87861a780ea9de885e0939ef21dc815e78e81c1018c36228e89ce098a6be11f80a600a806211d878612a86ed018c5ea8ac81c9017c052477912a02588561148b4e015ca3a65b89cd014c0a22d580562158286017802a014850a1458b560288056215806203984de08a40bb02e81de3309c5902eccc278840630418b56028805690988560148516142802a01784de5c283c60cc9b5a91389c9017c0566454053014850e01583a20288b56909885604180620a1823e01183529cfa5da8848a920c48b1e0c9811a0cf805e14f80f213787ce0718231018c0569098b5602888560d48ab5014cb560288056215805208f405b48283124aea821014c0562d580a2215804602e80560288b560e8a6be9098856016806213c842610b83fe16b802a030805200b8c42373830e011835205088da2308a8a2378dc6034854e002804600a83d20358c92029885e04c800232da72d04cc7461cd947a589827667240d738f8785034c30e05088de2a288da01580a22d583a200ba42603088560d4a6be041928a0c7822e0f4868609540c300c826231040530118352014833e13781c67768a16030831296582aa37a8e3e20782e5030c00a17887ce1e586fa37286b632da0cd018c05a0158b56028885614980620cf828600a8046030991613783c685c80d603480c70398c91030c0562d580a221580bb13781c5018c52601680569098b5602888560d481060e88c421948dce4368262121847e04ca19691f99160a183a202e80c601840bb0f18029018c4de5c0800a00a840e324838238d82321bd8e0621787ea1e89625016e5e2015c0a22d583a2412805600b897e00a805a47a806210a843a01780c202e8472860a7fe73a911630c83c63258525018c05a4128346244838e2d580a201691be0c1904a0ef806247a897e015803225782da11c89ce87383ee09f8e160fa427f00b91be0c1904a47a83a2495852610983fe135846a09f81c90fbc95e9d780e60fa84d615543eb00a8a1636883fe08acc920f1406341283b5016c0569afa39626f8ab60e383829af8326015a396270897e00a8b5602881060e88912240895e2a5805a10a843a0cd83c63418549016c03200b904a0e8805a10983fe2db83b628581ca37a8d1211a83ea1ad879601880a5016c1c6149802e4cc83a22c18dea0fc81ca2858059015c97e015410b002824e0fb40c7445805b5af84368b04057028904a2d583a231082da11c90da0168b1e9af8106244822a154810a03180560e3456b002804e0f38d4a8ff95cd015c3a2436904a016852611f8132015800a149802a0e0895e94e856a03980a621787461cd824e7bf99c915ac1ca5d386e26d2422b0748229154c3a2028904a2d58c420b68472436891201680c6149813211f848626f8b1e041851a0e0895e0428552155c0aa1f68231154c02a4038f865128b720f140c741284f20ed80c5153d00e072454b8588b7e2c045471f0800914cc96a14c454318e876514cd9ca9af82a654b91b258944b370d8886839446fa1ca13d103c586165804e1d197f10fbd4da1cf94e50f7e6be01090da0fc887a0cd845a77686ed0efc3e228e84710dbc0020db9f5a17d9f6d0dbc0021878606821432f0cb83be01a435b8ac80090d5c96a00a42af3ed8eda0ab434b0278bad0c8cb8220642df724828625a81c6409946a03a84b201fc07e074802e147416b05a83590b0d6c261c42bf0af87561d698610afd9ca1d3989d05ec6f205e424f00282de093425f0f1818d07ac97e00a418f33a8029040c6e20fb40f335aa27a77640ef6be8eae03b400b03c818e0408e6600280e6661418f0408e7203cc10203c800a00a93721b780e66344103002818e2f2810200a418f00280f20f598c103cc0f20a9800a039818e57e864e1e7818e03c800a097897e25a81ea0a1992a64b81a220c418f03c800a09786ba1b780e60a9896a07a828658291b265a40f300280e600a818e03c8e66661418f00281030399942395993d002c18e00281020af8e7639b802a13b828625a8e8a659400b0af800a0638e6e633410306382be0b082a604042c3581818e39b82bf06382be58082a64e442bf0639392063825e00298ca1ae896a658828646c84ed03cce7200a400b00297d200280f200a832265f40f303c800a580818e1e2825e0b0995625a82862359961002c2be00a82c203c818e25a8286002818e39b9605002c25e11b8e6e659800a5f542c325f802a0c882c265f432339c818d0b0c97e00a82bf39d818d03ce9b603c41bb0e39709063c1ba64e818e64f41bb64e825e0a182a625a95fa64b8aaa13b40f303c993e097878600a82a625f896a1b7960a06e996a0a1815213b4267001834503cc0f21e1802a1b7998103cc0f264e425f9af82bd040ce7600a40fb04080fa099825d0afc2be540835654480e65428e6e54342bf54082be39995110afd5020398e76542427f412a7c239041eb0e3a17d05ec40e005407b4128855012d5a200ac07a012817a00a83060e08522) (ReplayFast.packedGroup 6 0x85c845e03186ee072a2b2090403302c83262ac83a29af804625782da25f802e14688ca423810200c803e08d823a06f80fa03b8b722069ada44640ef146897e00a82da00b804e03b8cc232c9bbe71781d675740fb72b832256540ef146970202c908e00b82ee30e8ab20e8897e00a895e0b6804e03b80fa0759c126fe9c0632a86fe706800a72b8929040c0b20c9a6be00b88ca42382ee30e809a0e8804601382729ab8cfe34e911a03981020aa87a503edb9e4e1888674540ef6eb9dc62219dc902cc02e48e834641c8465004c51a071846e00480b1033c02a39c8e6a7bc96222dd99c5022d9ca589889254b4067306831900bc51a00b897e038402f01983a200b40670328066244891a0b29156139a6be9ab81fd019c0ca44a812603e402f00b81ae42f402f00b8016022891224682a216e80ce336806611240cf022802e24682a2246813e146802a16482da25780ea03383129af81c651a80ed022c02e00585265328112022897e1d581f200a800a0c481161308ee637a895e324915e7fe4117149811225f802a5328ee637a895e324915e81d4113146859207a408b149802e04594ca005851a25f808a9af82da3b980ea0c483f5022c526245841a00b8116005851a9af82da03a88860fd821637a8df237b90b6072402f00b891a02281120ce87b62de411305c80fa044917212441132468b79022c38200b891a1a3808a48681da07094ca04482221048d7a04d41130ca890a044835e3b98bf6047854a04dcab241f411f2b3812e2588c99044cdea332408b00b817203e833202281da24681c204494ca0ca868e242818607e822a091811e1f78e363b9411f9dc8f9a01d91f212f916e10c811e04d812d08ad4ca101868e088841241e8d7a332843238d86a507ec3320ca837a0c58cca858870e38d92e5022c18614681fa02d8b26022837e07441db00b891a05c80fa10e825d070c02e05c80fa10e891a314825d03ec4da032402f146822a03e83120d080820b581c203284da00b81d9070c0fa0c4897e04f81c103ec50214680fa08b802e00781d908bc22a122869a149843a08b897e04f422f1498a920c184a625f8ab23e49a6e9f681c908ac34642c91d1089ca0628389f66d8933e4c890466c8421312ca0e9083c3da1a841c342f852506dd1162ec90b6096a4462068da9058c6f28ff90ba573415711f8009050d07e074413b9658009027d11615340771388376132405f36f8dca1a59115013c0060b6804e017804e2d18006137823e0da90e6071828600a82da108841e30f81322fa8bf201d80d66c29e260278cc27a2813901dcb4630f8bea01d809e391413b02a87da818851203c404f001836a439828600a823e137842201380bf05781c602f81325629e2d04cd47a39a8e5656e80e63fe40bf0718ca632d8e0e51e9e25013c00610882da0a184de013836a2ad83d210780524ac8c920a2934602f8f8637a8e2e5658b86116813208985f104cc0060a1802a0da90e61378c9203980520b68ab6108804e02f8dea046887e002828a4ac8f862e18e362a4885e08f81c604c8dce0d084f61be8cb60e2a02504cc1c2029411b002885e1dc87a25898e6a12b40bf6d683620169205013c02a26680be0a2821201340bf01d80d66e38cb66e2409f2d1805e008a21101ec312a08405f2d1820d013c99a94783a5008ca920c48161001c0520018b46244805e2158482011801e008809e28e89ce965a7c29e98a52013a5da4b48e45013e7c200e87da01e4007001804e2d38ac6017a596001804e2b18b4e01783420c3830a9f083a60148362148920604680c24b480bd041dd5278481d671340f37149d560759e15035d15e39c826902fcac601ee1ce02f8055017c09601e400701480060e3851a0d890329628346126809e2b48855013e6be014804e01880460d8805e07f8ab203c8312965809e09c847211489a608e8ace2ce890225f895e2a58e864ae802a37a815e84780d61e187ea3819a6e13840f39de849a0308c0211887da02a80d70708055030c3aa32584aa12687ce2b481b5018c0964128451017c34a0d14057157849d013c05e0148a3a273809e5688056412890221280620d88046212895e240802a0108a3a273841611080c20398c92034804e0b98c020559b4a37d404f0c4832602a804d034c13a33c82e5030c99a2108ae602987e65ed8475018c0625c2404f1f681c20139f1a3179465018c95e28e89ce0c982e64128362300804600a8a3a2738262010a6be0ed80620398f864038dea34483de00b81d20308002029869e2178cb603a947677e40c315a869e03a824d018c0621c587d9018c02a324815e33c806202a81c215a4063010847e2c190da0fc89fa072405701795a200a8a3a27382620278052215a2ce2b38062039805601183628ad84a2a31815e84787de03081c238187ea13840c338182c1018ca3a273996e01840a337a8291018c0520d88a3a273809e2158ad601795a28b3802a098899a9af806200285ee02987e6)) (q (ReplayFast.packedGroup 6 0x8980ea0d5804a69080632bd88660188a729d6404b039822603a8356054808a3bc8ef63b68ec6012408b0898392602406303a8fda3f98eda3b2804b081880607d402b0058332051822a9af81ca0d58226018821e012802a02240db01f82c5022c00e5549486557808791da36e921404b03682c60124063003951a51c951e2a8a4763f58fc23f88822209a6c2548404b08a80da9af81ca087802a55e948603c8086248800653f87521e087de084402b0038e6e08aa6be072835608980e6555947e552a47627981a23f9835a3bf94f65f0a981005c016012802a005818240c822a5c2a17e9af81ca0d582262488d3e022a39678f8302018843610c84c5022c1d206f99f900ac02a005818285f970a08aa6be072835608981c62488d3e022802e069a2be8e5823a07480f6381860e51e9d75022c03e04281622aa824d00ac04a005c00e2ad89f608aa6be072822607e807e005802a022812200790720bd82dd048c00e9af970a14781228af407f003807d00ac22a051970a85f8ab6287825600a875a248402b0038356089802a66d99da67b99ca364a4f1095c2261629ee21d38921093c7461cd99c9091c2be005406b0cf8069083cc9e515410b1bc8109002c20e00241cf32781cd046c6f2046407b01e8009030c6f2030405b016800900ac53200a4243327852d08dcc9e72440e332780e108bcc9e96f422b0a18029089c4ee00a40af02b800903fcc9e03f42230f68009087c6de00a414b3278149085cc9e1b541ff3279de907ec61a00a41eb2948029078cc9e1a441db327a2b5075c6f23ab41cb0a98029070cc9e9e641b732787e106bcc9e31241a75a68009062c6f245341872b6800905dc6f21794173a088009050cc9e22d413f327968904de58a002412f327812d047c6f21c941171bca965044c6f29824103327a21103ed2ba00240f34dc802903bcc9e89640d7327a1bd033c6f29d940cb327a73d031cc9e9d540b7327a72902ccc9e9a340ab4228009028c6f2415409f3278c91024cdea002408b3388029021cbca00a40833278c8d017c6f212640373278c8500ccc9e322402f0c48009009c6f21f640131bc87d1003c02e412802e013851a0b6a6be004802600c800e30c88ce2ee4033146895e011801225f802a00b8c3a5c1828a44a844602f402700d8026074400f14682da25780469af8012024897e00a803215d843e0038ab2293a58a0028132033808a75f87fe75e400f004803210f844610a802e013800e02090820178602029400f0b6851a9af801200c844610a895e011809225f802a00b804e23981d202184fa027818a0508336268800e34d81326bc9ad212384b5027c97e0274087004851a0b6a6be25f802e0138bba29f808500cc01200c80a29af8a3a2ac8bad028c01200c851a257804625f802a0b6a6be02480a2021c09e050403300b80820218031028c0a204c885e1619af9028c9a242d8a69024c0b6074801e06f4073069819e5854013004897e9af895e024807202c80a20d881ca8aca9421bb9141028c072010809202a831200b91ea25f890630e8c3213e90f22b980a207240b3010809202a831200b91ea0118a0a02c890630e8c3213e847a43c8d7e0aa40b300b809247a801201c80b201080aa25f804e2ee88ce153821e029847608ea6ca07240b32578046146897e00a802e33e8da230e828a02f4073010809202a80120c4802e47a804601380b22ee88ce01c92d64458d6a1caa4fa115407300b804e2ee88ce908897e004895e0398c9202a804614681c64808ab247a86f200a80c611090b63708cee340880a19381320359dee7789e027d787fe01c40c703983d62028db902cc0e6010802e2418c3a30c84fa43c82aa2ec83d502ac95e011851a00481c60c4897e00a82da00b804e44a890630e8c3204c90f202a80e62ec8c920359bbd02ac02e30c8c3a241831200a804e14688e6072885e11e8dea8b6900e1618225024c97e00aa6be011895e0b6851a02a80b2071809102cc00a15d81c600a80a60338132022873639d9f666ec40ab25f802a011895e14680e60718c9202a87da03580f1024c0c6002403349580c9004c97e00aa6be011895e0b6802e013851a0e880b22ac801202491ea9f083a69b08c3a30c850e00283ca3108032445a27a031d702058810a22483ce1d18736022403300a80c634f800a00c8b9200f8cc2113403f950986e1d199ed00cc00a00c816204280ea42a9c1271883ce16585f900cc44e70f81e2750401302c8ab200b804e00c850e2ee88ce004803b0e8970644584d5004c97e257a6be02c803200b804e143a42210ba45213c832602683a200a8046146970610983fe004803aa3ea1fe9ab403b1cc800a00e846a0418cb605d403302680b22aca6be25782da25f802e01380322eea42229f88ce00f84362cf80ee96f8b7244e89c60b340ef2cf843602683a24458dc244e90b60eb8d2e0b3a39606d40c796fa2da072403f00b804e00c852691480b20c9897e00aa6be25783c6) (ReplayFast.packedGroup 6 0x142572248005094cfce001424f0039b5905cc00e05c4247003975e0014143050800508ec00e5c7800504fc006003813d08ac85e001412f04b8005089c00e0fe4103001800e040421f4b38005037c0de0014213277800503bc00e03b8005082c00e4bd420792f8005035c00600380d5032c00e0328005031c00600380c502dc00e02d800507ed72200141f39be800502cc00600380b107ae59200141e70038dcd027c09e00141d332a8005072ccc200141bf32c8005069cc1e00141a33298005066ccbe001419732d8005063cc1a0014183305800505fc00e88e8005059c00e66e415300399b1020c082001403700d800500cc032001414f2e48005048ce5600140f739a800503cce7200140db00399b5033cc62001408b1608005021c586001407f0039a7101cc786001406339d8005012c00e69a402b3998005009ca1a14a89a609c83a5005c00e2bc8d0e5a34007003835608981ca9af822a00a804a009821e00180e6591948603a80165978ffa523401708a8226072804a9af80260878006039948603a8a4e0d589221b18ffa57081663b0a85d001c026012a6be07296da08a802a2198a3208980ea00980160188006092804a9af81ca1b282b63b78fba223880e8dc8ed63d68a3a0598fda5c28326266821e0d5807e2a996d289d8196066882a20b8b6201c808659c8e6e59d4087003805a024835a93e80ad01cc00e9d78d1624881ca0d58162191864a0e785c216f83b22b281ea2f6920a00082e69618de203340070038a3a04e88e207980060f981f1018c026012802a005822a0728226018824a04e83420be8071018c07e03a80860189655021ce6e1b4a412596407308a822603a8026012802a072835601f8072596947a523407f003814d01cce6e376829a595402701281ca00a822a5898026039962a37595b200380e658a96121f280f257a402700381ca0128026589822a9af947228c822603a961200a83565888072394899a58a807a4bb876a68195b1009c00e08aa6be01281ca51c8a3208980ea584802a0d58026588807228e807e8dc8b8e3668d8e0598fda3b0908689d817e315818e30396260588aa2a49407f00381ca08a802a01282265848fae3f4972a56c40730039612089961a2a688260a7881626c4063209829e9404027039804a07283560898162071877a56c802601c9df1012c00e08a802a2198016089804a0188a3209e90a646c90aa2aa824a1aa8b8e04e82fe44786da66c8d4e14d4063003a6be012806254c822600a822a546a4763f98efe06894c231987ba27b4063003822600a822a012a6be546a4763f98efe039952a3a294ee0d6a376530404b003802a08981a208aa6be0128062039808601f835a2ef8ef63f796d27d28209021c00e2198e8a1e082829bb954901fd4fa39b94f5018c00e089822a00a804a08781a29af955291d8fe63bfa89253f80f255e404b06880ea28c825100ac00e00a822a9af8356089804a672951e66980ea28c827a01880e6671807e0218eee3bc8ba63ed8eda47382060ae99be36682b1021c35699897e101fc0620d5a6be012951e00a801608a822604e835a09297e2637819e1eb9099018c02a0d5a6be012951e09e822a28c822603a8016673806204e824a0ae8ed286da4ca5f840630d5804a67299ce375822a089802a9af951e09e8a3203a82fea4a971a3bb8ef23dd8eda8be8921012c02a08aa6be0728356089821e012955e03a8a32018a92a3fe8fed018c02a087a6be0d5955e09e822a28c822603a801604e824a0ae8ed286d8392604404b00a801608aa6be0728356089804a39b955a03aa2ba04e835a092947a5f19099012c0e600a801608aa6be07283560899556012813a0d6824a56e97c2426404b28c822603a83560398776a478fed00ac1ca0d5961608796520398799005c1ca0d5802a018804a005964d012c00e018802a0d59a45005c062005833208a804a9b0802a9af81ca0d582265569a7a67280ea209821e6a480e66a386d28ae8b220d68ef251e97c6a384063005833208a804a9b0802a051a6be089807e0688062021a47603a8fe63b281ee1259565018c00e01f802a051822a089820a01899b501fc00e00a814608aa6be072807e590822646980ea520407f005833208a804a9b0802a0729659012c00e02584522158b4e9ff402b00380160cc814608a81ca0d5822600a80ea28c804a01f961658491a62a8961a9fca38501fc00e012822a089802a03a8146072835601f859a669990e2bd88663ae8a725a9407f08a822600a80ea051a6be0d58086022807e091408b089822a051802a03a808609e822a089804a00a80ea00583320d580069b084fe66f404b003822a089802a03a80160cc81469af81ca0d5821e036804a022806203d9a49018c0ea01840f7089835605480069b09a7e3d98921022c00e0d5964659491a659780069b0404b003822608a8e6e00a8a3203a80160cc81460728356039804a58f964a2a891a68e1a7f2595404b00380e6))) (q (ReplayFast.packedGroup 6 0x580729af80f609a8ab609e838e00399da2658a9a00c82fa0bf805a05c403300e88c60d3900a315a7e1003c03a2ad838e094804e09e899a238800e0928032275a14e1a0401b005806601ca6be58899ee671952a09e806a08f801a675899a003821e5fb406b00e853a003805b28280a9005c0669af801628e83e2008962267b99c654a99d60958019008c066008803a00783e228ea6be03d826a676827a22281a201b401f03d99c9005c01e00580662ad81c60e3401f01ca6be2828a8209a8ab60e3805200799ca03d99c5014c066009d622008c0f6589401f00e88c609ea721006c03a006823e0928281005c05a2ad838e090801600780d606b838e0198072047811a06d802202c80262c2839a014815a01a9e32381854101ac1d201d8e0678a405376781d2765401f019807207f8de62f992d9005c05a005806601c8ab60e38242047805207580c2055a196013801e02f8de29f083868938a1a9ab82cd014cab60e38242149836203883a2014842a10b83ca0cb806a02f8b1e8588081016c01601ca6be151809204d805a02b813a0e3a4fa01e85260d880e2014a6aea3e407b01c809204e805a02b80ca84b401701c81462ad838e0268016024805a12e8066027811a08a80be76e9e2e021855a773841676a401701980722ad809a0cc832a0e3824201e801602f84222cda6c234ea2f233f827d005c0660518ab60e3809e01e82429af826a01c809a0cc832a9ff807e02584020dc801609740979ff80be0898095027c03a066818209181a29fd99c9026ce36093409709080be0e180167f181be71981de78b401708d850a1338686005817501ee6be09a8ab60cc832a0e3806601ca20e05f8b460ee802604f84ba03b8e3601f811a01e407f00e961a676853a66f407b26b81be0729e2501dd9ca03397f1019c4ea0908295015c056387a6be001405f826832604f4057017838e019807603a805604897f101dc03a019827a017838e04884de67283665fc406701783820489625017ce1e012e17e01c403b012803a0364057021819e1eea059012c02a018803a01f80e6012403b03c8039006c38e006833a06b806600b403b00e8122059403f0bf87a2037403b039821500dc1ae063875a000401300480f603ca6be00d803200e803e000805601c86ee054952a0d68d7a2a88dda02c8b469ab8d1e38699d5015e6be03c812200486aa43a80e6013a6ae58a8006a0e99dd00fc0f204880f6060823a039816500ec0f200c80369af81223848e061d1803a01c835a1bb403b9af80121aa90ea039804e9ab962a0018202677403300c80a500dc0f203d81ae06380021d6949600cc0e6127401300c844207880322cd80120318d3e9168da2086822e10d835203f83c295d81269af86ee41e814100cc01200c81ba34f403300c80129af807200d803a031836100ec0329af801201c803603f81c210f80461aa8d3e916a75e1bb80a6266835a044804e017811601ea6c2865824a028803a38d813204184de073819604a86067e4403b01e80be05784de00f81620428a2e46840370048b521098e4e913a75e1bb814a86584a900cc032004996e34f40330048d3e14f899a28e88e233fa13a02540272d080b62668101006c38e09940130108da636b8db29af90ea85f80e60e380060068332079832604b803203f825e14984321b882ea0268bfe00d90521c8832e00980ea98e80fa004823201d82e238380b900dc2d26d0a83600d403336ca17e006832604b8da6135a17e00683320e380e643a8dae36c836200c8396015827205e843e0bc403303980569af800685f838e076809e6d084de24f843e03480ea0bc81960009c2a1819bed006c0e6015a17e0e390ea36b8db21aa801a00e81461598236144804e9b085aa0629b4200c418b15da6be001815e05e81f63b08eda0ad863609d9faa0659fa105ee6be00180ea13780bd00ec01a04e811201385aa00e8b4205f403b006813a044804e16a83420c3803a4da805e0d8411310f817900ecaf204e83420c3801a36c811200e8361044caf2017401b039805685f838e43a8dae36c801a0e9813a8cba7c203f843205e80524da85aa032814a09781126c6970208c87461cd8189006e17e0ca801a04bc13e032a8f5006e17e039838e097801a07b83c2049809604b9b15025c04e025828507bcb5235080526c540fb702819a0004013055809e004893e03e415738d9e3a8658209002c156010800a0888d6a35c8d3a11d41cf83a804e12c84dd064c1ee064828d001c20e0014067019800504cc1ce00140bf02f8005046c132001407b0468005003c00e01e40bb02e8005016c00e0164243001800e0904287003851d08dc23600140e3038800508bc22e00140ff001800e03f414b003814a001415f0578005056c15a001421700382160014283476800507fc00600381fd09fc00e5a341e3001800e07841db076800509dc872001427315c800509adede00141c3001800e07041b706d800506bc00e06b8005043c10e) (ReplayFast.packedGroup 5 0x1e00083820008522011808e13a830600882420018a3a098813e01081b2049816e0388b79001c00685f8015001c00213a80220908522011808e051824a9af830600a800a014805a013972e3fd90320038ec606440039af80220008506006801200b8006039803e00c81aa00e40070e38049000c02200180ea000820600640033aea1b60008019008c23e0f884de0048026439811a001801a00780023bd8fde0158036039803d007c02608a80e600840079af801200180e600c401b009801200780e600640030e4800100ec83200e405b9408039015c1f200e40532098039003c00e452404f069803900fc00e6a340370039a9100cc00e55d402f1e2800100ac08a000402700a8001008c00e60a401f003966d006c00e59d401700380020189aa1004c062000400f03c8001002c5220058045000c03a002800e015a17e0398a4e67d818200699de004987601387460178001006c05600380e667da17e0e3a6be54c801a67384de03a90ea58a827a401401b00e800e03980569af953243a962a002a17e0e3853a67d4017051803a09284d2137400b004800a85f800d004c00e01580e661d803667d400b00e802e0038056005801a9af835a61d99f654c8186293838e004818258a827a0078b3604b804e008a2e2677a09a0cc826e5fd8086810842e105800a0d8402300e80560d699f6060800e293802e04b8002061962a61d8b8e188825a0ab80ea5fd8ec2081401f572800d006e6be00380e600e801600b800e015987667d95327b298f22938382004a4da06099de04f8002381804e838a09a93e836e1f7840a197401700e804200b800e015801a9af801661d99f654c9eca63c8a4e004a4da06099de04f80028368e06074a0e28378dca34c8b31006c00e35a805600599f629380123724017039800f006800e00584de053801e01c835a9af80f609a98ee00897f20e387ae03a8211008c03a006801600380f609a856205a970a14199da20981e9007e6be006801600380f609a84de00797f1006c01a01599f2005800e0d6a6be13797ee54a801f00f8505006c00e137a6be54a801663a850603a810e5fb40170058a3a4398025005c03a00384de00696226758522011824a051801667b401b13780f6006802203a801e67640239af952d007c03a07e824a1489625006c4ea589401706084d1003c05200e801a008801e))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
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
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z462:=zu 9 0 [8,11,25] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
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
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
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
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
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
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3160:=zu 61 0 [60,63,53] (by decide)
  have Z3162:=zu 61 0 [60,63,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3172:=zu 61 0 [63,53,45] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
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
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3542:=zb 22 4 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3601:=zb 29 2 (by decide)
  have Z3602:=zb 29 3 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3674:=zb 37 2 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3679:=zb 37 5 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3686:=zb 38 4 (by decide)
  have Z3688:=zb 38 5 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  intro h16 h64 h78 h84 h87 h90 h94 h96 h104 h112 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u40 := (R u104 (m.sepC 39 (by decide)) 104)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u112 (R u109 (R u78 (zu 45 1 [44,47,13] (by decide)) 78) 109) 112)
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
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
  have good : Claims4 f s28147 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 42 0 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R u84 Z1017 84),(R (zp true [7,31,59] [] 0 0 (by decide)) u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u64 Z1640 64),(R (zp true [22,35,62] [] 0 0 (by decide)) u87 87),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,20,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u84 Z181 84),(R (zp true [7,61] [16] 1 0 (by decide)) u126 126),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R u84 Z181 84)⟩,⟨Z1128,(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),Z1128,Z1128⟩,⟨(R u104 Z1970 104),(zp true [26,35,62] [] 0 0 (by decide)),(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨bk113.2.2.2.1.2.1,(zp false [5,20,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z382,(R (zp true [25,62] [16] 1 0 (by decide)) u90 90),Z382,Z382⟩,⟨Z1311,(zp true [14,28,59] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u64 Z3169 64),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨Z1477,(R (zp true [21,28,61] [] 0 0 (by decide)) u126 126),Z1477,Z1477⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3488,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 51 4 (by decide)),(zp false [23,27,53] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨(R u84 Z1033 84),(zp true [7,41,59] [] 0 0 (by decide)),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1768,(R (zp true [25,26,62] [] 0 0 (by decide)) u90 90),Z1768,Z1768⟩,⟨(R Z2782 u126 126),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z244,(zp true [11,55] [32] 0 1 (by decide)),Z244,Z244⟩,⟨Z1154,(zp true [11,35,62] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨(R u104 Z2026 104),(R (zp true [28,31,62] [] 0 0 (by decide)) u96 96),(R u104 Z2026 104),(R u104 Z2026 104)⟩,⟨(R Z2996 u90 90),(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [28,62] [16] 1 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1327,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z1327,Z1327⟩,⟨bk107.2.1.2.2.1.1,(zp true [37,38,59] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1524,(zp true [21,37,55] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3545,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z3545,Z3545⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 7 (by decide)),(zp false [24,27,30] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1077,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z1077,Z1077⟩,⟨Z1837,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u90 90) u126 126),Z1837,Z1837⟩,⟨Z2830,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u78 Z290 78),(zp true [14,59] [32] 0 1 (by decide)),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1210,(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),Z1210,Z1210⟩,⟨(R u112 (R u104 Z2090 104) 112),(zp true [28,59,62] [] 0 0 (by decide)),(R u112 (R u104 Z2090 104) 112),(R u112 (R u104 Z2090 104) 112)⟩,⟨Z3047,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),Z3047,Z3047⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [31,61] [16] 1 0 (by decide)) u96 96) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1397,(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),Z1397,Z1397⟩,⟨bk109.1.2.2.1.1,(zp true [38,55,59] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3322,(zp false [9,24,30] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u78 Z807 78) 112),(R (R (zp true [7,22,25] [] 0 0 (by decide)) u87 87) u90 90),(R u112 (R u78 Z807 78) 112),(R u112 (R u78 Z807 78) 112)⟩,⟨Z1578,(zp true [21,59,62] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk113.2.1.1.2.1,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3613,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [7,26] [32] 0 0 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.2.1⟩,⟨Z1104,(R (R (zp true [11,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z1104,Z1104⟩,⟨Z1890,(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),Z1890,Z1890⟩,⟨(R u64 Z2858 64),(zp false [5,17,30] [] 0 0 (by decide)),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z349 u87 87),(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1261,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1261,Z1261⟩,⟨Z2201,(R (zp true [31,38,55] [] 0 0 (by decide)) u96 96),Z2201,Z2201⟩,⟨(R Z3101 u128 128),(zp false [6,23,30] [] 0 0 (by decide)),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z589,(R (zp true [38,61] [16] 1 0 (by decide)) u126 126),Z589,Z589⟩,⟨Z1423,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1423,Z1423⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,20] [40] 1 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3394,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),Z3394,Z3394⟩⟩,⟨⟨(R Z907 u20 20),(R (R (zp true [7,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1611,(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),Z1611,Z1611⟩,⟨(R u84 Z2669 84),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3672,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 44 0 (by decide)),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),bk1.1.1.2.2.2.1⟩,⟨(R u84 Z1021 84),(zp true [7,35,59] [] 0 0 (by decide)),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [22,38,62] [] 0 0 (by decide)) u87 87),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨Z2742,(zp false [3,23,51] [] 0 0 (by decide)),Z2742,Z2742⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [7,62] [32] 0 0 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk1.2.2.1.2.1.2⟩,⟨Z1137,(zp true [11,28,62] [] 0 0 (by decide)),Z1137,Z1137⟩,⟨(R u104 Z1981 104),(zp true [26,55,59] [] 0 0 (by decide)),(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z2942,(zp false [5,23,33] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z387,(zp true [26,55] [16] 1 0 (by decide)),Z387,Z387⟩,⟨Z1315,(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),Z1315,Z1315⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [35,38,61] [] 0 0 (by decide)) u126 126),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u64 Z3174 64),(zp false [6,30,53] [] 0 0 (by decide)),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1506,(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),Z1506,Z1506⟩,⟨bk49.1.2.2.1.1,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3495,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 53 2 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R u65 Z34 65)⟩,⟨(R u84 Z1037 84),(R (zp true [7,55,61] [] 0 0 (by decide)) u126 126),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1779,(R (zp true [25,28,59] [] 0 0 (by decide)) u90 90),Z1779,Z1779⟩,⟨(R Z2786 u126 126),(zp false [3,30,54] [] 0 0 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z269 u14 14),(zp true [11,62] [16] 1 0 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1159,(zp true [11,37,62] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z2038,(zp true [28,35,62] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨bk43.2.2.2.1.2.1,(zp false [5,30,53] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z475,(R (zp true [31,35] [32] 0 0 (by decide)) u96 96),Z475,Z475⟩,⟨Z1361,(zp true [14,38,62] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(zp true [37,41,59] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,⟨(R u64 Z3265 64),(zp false [9,17,27] [] 0 0 (by decide)),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R Z747 u16 16),(zp true [7,14,62] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1532,(zp true [21,38,55] [] 0 0 (by decide)),Z1532,Z1532⟩,⟨bk113.1.2.2.2.2.2,(zp false [20,53] [40] 1 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3557,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 62 3 (by decide)),(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.2.2⟩,⟨(R Z1091 u87 87),(zp true [11,21,26] [] 0 0 (by decide)),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1862 u40 40),(R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u126 126),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R Z2837 u87 87),(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z300,(zp true [14,62] [32] 0 1 (by decide)),Z300,Z300⟩,⟨Z1217,(zp true [14,21,41] [] 0 0 (by decide)),Z1217,Z1217⟩,⟨(R u104 Z2098 104),(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),(R u104 Z2098 104),(R u104 Z2098 104)⟩,⟨(R u64 Z3065 64),(zp false [6,17,33] [] 0 0 (by decide)),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [35,37] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1404,(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),Z1404,Z1404⟩,⟨bk109.2.1.2.1.1,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3337,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),Z3337,Z3337⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,22,41] [] 0 0 (by decide)) u87 87),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1582,(R (R (R (zp true [22,25,31] [] 0 0 (by decide)) u87 87) u90 90) u96 96),Z1582,Z1582⟩,⟨Z2645,(zp false [53,57] [40] 1 0 (by decide)),Z2645,Z2645⟩,⟨Z3618,(zp false [17,30,51] [] 0 0 (by decide)),Z3618,Z3618⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [7,31] [16] 1 0 (by decide)) u96 96),(zp false [27,30,53] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1108,(R (R (zp true [11,22,61] [] 0 0 (by decide)) u87 87) u126 126),Z1108,Z1108⟩,⟨bk109.1.1.2.1.2,(zp true [26,28,62] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2873,(zp false [5,18,20] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨Z353,(R (R (zp true [22,61] [32] 0 1 (by decide)) u87 87) u126 126),Z353,Z353⟩,⟨Z1276,(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),Z1276,Z1276⟩,⟨(R Z2206 u110 110),(R (zp true [31,41,55] [] 0 0 (by decide)) u96 96),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3105,(zp false [6,23,57] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z594,(zp true [41,55] [32] 0 1 (by decide)),Z594,Z594⟩,⟨Z1432,(zp true [21,26,37] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk113.1.1.1.2.2.1,(zp false [5,6] [40] 1 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3432,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z3432,Z3432⟩⟩,⟨⟨(R Z934 u90 90),(zp true [7,26,55] [] 0 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1620 u87 87) u96 96),(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨Z2675,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z2675,Z2675⟩,⟨Z3680,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 10 (by decide)),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.1⟩,⟨(R u84 Z1025 84),(zp true [7,37,59] [] 0 0 (by decide)),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1731,(R (zp true [22,55,62] [] 0 0 (by decide)) u87 87),Z1731,Z1731⟩,⟨Z2754,(zp false [3,24,30] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [11,25] [16] 1 0 (by decide)) u90 90),(zp false [51,54,57] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨Z1144,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z1144,Z1144⟩,⟨(R Z1994 u110 110),(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2962,(zp false [5,23,57] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨(R u104 Z394 104),(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1319,(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),Z1319,Z1319⟩,⟨bk43.2.1.2.1.2.1,(zp true [35,41,62] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u64 Z3216 64),(zp false [6,51,53] [] 0 0 (by decide)),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [7,11,55] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R Z1513 u94 94),(R (R (zp true [21,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,23] [40] 1 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3501,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),Z3501,Z3501⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 54 5 (by decide)),(zp false [23,30,54] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R u84 Z1041 84),(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1784,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u90 90) u96 96),Z1784,Z1784⟩,⟨Z2797,(zp false [3,51,57] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨(R Z273 u14 14),(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1164,(zp true [11,41,59] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨(R u104 Z2078 104),(zp true [28,38,59] [] 0 0 (by decide)),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨bk107.2.2.2.2.1.2,(zp false [5,51,57] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1383,(zp true [14,55,59] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk45.1.2.2.2.1,(R (zp true [37,55,61] [] 0 0 (by decide)) u126 126),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u64 Z3271 64),(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z752,(zp true [7,21,28] [] 0 0 (by decide)),Z752,Z752⟩,⟨Z1541,(zp true [21,41,55] [] 0 0 (by decide)),Z1541,Z1541⟩,⟨bk49.2.1.2.1.2.1,(zp false [23,33] [40] 1 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3572,(zp false [17,24,57] [] 0 0 (by decide)),Z3572,Z3572⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [7,14] [32] 0 0 (by decide)),(zp false [24,30,33] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1096,(zp true [11,21,37] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨(R u104 Z1870 104),(R (zp true [25,38,62] [] 0 0 (by decide)) u90 90),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨Z2841,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2841,Z2841⟩⟩,⟨⟨Z309,(zp true [21,26] [32] 0 1 (by decide)),Z309,Z309⟩,⟨(R Z1224 u20 20),(zp true [14,21,62] [] 0 0 (by decide)),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3080,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z3080,Z3080⟩⟩,⟨⟨Z559,(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),Z559,Z559⟩,⟨Z1410,(R (zp true [21,22,62] [] 0 0 (by decide)) u87 87),Z1410,Z1410⟩,⟨bk45.2.1.2.1.2.1,(R (zp true [41,59,61] [] 0 0 (by decide)) u126 126),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3357,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1586,(R (R (zp true [22,25,41] [] 0 0 (by decide)) u87 87) u90 90),Z1586,Z1586⟩,⟨(R Z2653 u20 20),(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3635,(zp false [17,51,54] [] 0 0 (by decide)),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z148,(zp true [7,38] [32] 0 0 (by decide)),(zp false [27,53,57] [] 0 0 (by decide)),Z148⟩,⟨Z1112,(R (zp true [11,25,59] [] 0 0 (by decide)) u90 90),Z1112,Z1112⟩,⟨Z1939,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z1939,Z1939⟩,⟨(R u104 Z2882 104),(zp false [5,20,24] [] 0 0 (by decide)),(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨Z365,(R (zp true [25,28] [16] 1 0 (by decide)) u90 90),Z365,Z365⟩,⟨(R Z1301 u90 90),(R (zp true [14,25,62] [] 0 0 (by decide)) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨bk43.1.2.2.1.2.1,(R (zp true [31,55,59] [] 0 0 (by decide)) u96 96),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [6,24,54] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z608,(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),Z608,Z608⟩,⟨(R u84 Z1448 84),(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨bk113.1.1.2.1.2.2,(zp false [5,24] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3437,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),Z3437,Z3437⟩⟩,⟨⟨(R Z959 u20 20),(zp true [7,28,41] [] 0 0 (by decide)),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1626,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u87 87) u96 96),Z1626,Z1626⟩,⟨bk49.2.2.1.2.1,(zp false [3,17,24] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3686,(zp false [20,23,24] [] 0 0 (by decide)),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 48 5 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R u84 Z1029 84),(zp true [7,38,59] [] 0 0 (by decide)),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1748,(R (R (zp true [25,26,31] [] 0 0 (by decide)) u90 90) u96 96),Z1748,Z1748⟩,⟨Z2770,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),Z2770,Z2770⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1149,(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),Z1149,Z1149⟩,⟨(R Z2020 u40 40),(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2986,(zp false [5,27,53] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [28,55] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1323,(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),Z1323,Z1323⟩,⟨bk43.2.1.1.2.2.1,(R (zp true [35,59,61] [] 0 0 (by decide)) u126 126),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3250,(zp false [6,54,57] [] 0 0 (by decide)),Z3250,Z3250⟩⟩,⟨⟨(R u78 Z708 78),(R (zp true [7,14,22] [] 0 0 (by decide)) u87 87),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R Z1517 u94 94),(zp true [21,35,55] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk113.1.2.2.1.1,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3519,(zp false [17,20,23] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 59 1 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1065,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z1065,Z1065⟩,⟨bk107.1.1.2.2.2.2,(R (R (R (zp true [25,31,61] [] 0 0 (by decide)) u90 90) u96 96) u126 126),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2815,(zp false [5,6,23] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨(R u78 Z282 78),(zp true [14,41] [16] 1 0 (by decide)),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1172,(zp true [11,55,62] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨(R u112 (R u104 Z2086 104) 112),(zp true [28,55,59] [] 0 0 (by decide)),(R u112 (R u104 Z2086 104) 112),(R u112 (R u104 Z2086 104) 112)⟩,⟨bk107.2.2.1.2.2.2,(zp false [6,9,30] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z509 u90 90),(R (zp true [31,55] [16] 1 0 (by decide)) u96 96),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1390,(zp true [14,59,62] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨bk45.1.2.1.2.1,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R u64 Z3279 64),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R Z773 u111 111),(zp true [7,21,55] [] 0 0 (by decide)),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1574,(zp true [21,55,59] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk113.2.1.2.2.1,(R (zp false [29,30] [40] 0 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3585,(zp false [17,27,54] [] 0 0 (by decide)),Z3585,Z3585⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [7,22] [32] 0 1 (by decide)) u87 87),(zp false [24,53,54] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1100,(R (zp true [11,21,61] [] 0 0 (by decide)) u126 126),Z1100,Z1100⟩,⟨Z1879,(R (zp true [25,55,62] [] 0 0 (by decide)) u90 90),Z1879,Z1879⟩,⟨(R u64 Z2849 64),(zp false [5,17,20] [] 0 0 (by decide)),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z341,(zp true [21,55] [32] 0 1 (by decide)),Z341,Z341⟩,⟨(R (R Z1251 u87 87) u96 96),(R (R (zp true [14,22,31] [] 0 0 (by decide)) u87 87) u96 96),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨Z2176,(R (zp true [31,37,59] [] 0 0 (by decide)) u96 96),Z2176,Z2176⟩,⟨Z3094,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z3094,Z3094⟩⟩,⟨⟨Z579,(zp true [37,59] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1416,(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),Z1416,Z1416⟩,⟨(R u112 (R u104 Z2479 104) 112),(zp true [55,59,62] [] 0 0 (by decide)),(R u112 (R u104 Z2479 104) 112),(R u112 (R u104 Z2479 104) 112)⟩,⟨Z3378,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z3378,Z3378⟩⟩,⟨⟨Z883,(R (zp true [7,25,37] [] 0 0 (by decide)) u90 90),Z883,Z883⟩,⟨Z1590,(R (R (zp true [22,25,62] [] 0 0 (by decide)) u87 87) u90 90),Z1590,Z1590⟩,⟨(R u84 Z2663 84),(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3653,(zp false [18,20,24] [] 0 0 (by decide)),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(zp true [7,55] [32] 0 1 (by decide)),(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),(R Z164 u20 20)⟩,⟨Z1122,(zp true [11,26,55] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨(R Z1965 u40 40),(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨bk49.2.2.2.1.2.1,(zp false [5,20,33] [] 0 0 (by decide)),bk49.2.2.2.1.2.1,bk49.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (zp true [25,55] [16] 1 0 (by decide)) u90 90),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1306,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1306,Z1306⟩,⟨(R u43 Z2225 43),(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk109.2.2.1.2.1,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z616,(zp true [59,62] [32] 0 1 (by decide)),Z616,Z616⟩,⟨Z1466,(zp true [21,28,37] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk113.1.2.1.1.1,(zp false [6,17] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3463,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),Z3463,Z3463⟩⟩,⟨⟨(R u84 Z972 84),(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u64 Z1632 64),(R (R (R (zp true [22,31,61] [] 0 0 (by decide)) u87 87) u96 96) u126 126),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.2.2.1.1.1,(zp false [3,17,57] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨Z3710,(zp false [20,23,51] [] 0 0 (by decide)),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 42 2 (by decide)),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),bk1.1.1.1.2.1⟩,⟨(R u84 Z1018 84),(R (R (zp true [7,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u64 Z1643 64),(R (zp true [22,37,59] [] 0 0 (by decide)) u87 87),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,23,24] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u84 Z187 84),(R (zp true [7,61] [32] 0 0 (by decide)) u126 126),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R u84 Z187 84)⟩,⟨Z1131,(zp true [11,28,55] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨(R u104 Z1972 104),(zp true [26,37,55] [] 0 0 (by decide)),(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨bk113.2.2.2.2.2.1,(zp false [5,23,24] [] 0 0 (by decide)),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨(R u104 Z383 104),(zp true [26,28] [32] 0 1 (by decide)),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1312,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z1312,Z1312⟩,⟨bk107.1.2.2.1.2.1,(zp true [35,37,62] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u64 Z3171 64),(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [7,11,25] [] 0 0 (by decide)) u90 90),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1489,(zp true [21,28,62] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨(R u113 Z2521 113),(zp false [6,53] [40] 1 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3489,(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 51 5 (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.2⟩,⟨(R u84 Z1034 84),(R (zp true [7,41,61] [] 0 0 (by decide)) u126 126),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1772,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u90 90) u96 96),Z1772,Z1772⟩,⟨Z2783,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z2783,Z2783⟩⟩,⟨⟨Z247,(zp true [11,59] [32] 0 1 (by decide)),Z247,Z247⟩,⟨Z1155,(zp true [11,37,41] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨(R u104 Z2028 104),(zp true [28,35,55] [] 0 0 (by decide)),(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z455,(zp true [28,62] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1330,(zp true [14,37,62] [] 0 0 (by decide)),Z1330,Z1330⟩,⟨bk107.2.1.2.1.1,(R (zp true [37,38,61] [] 0 0 (by decide)) u126 126),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R (R Z3261 u111 111) u128 128),(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(zp true [7,14,41] [] 0 0 (by decide)),(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1526,(zp true [21,37,59] [] 0 0 (by decide)),Z1526,Z1526⟩,⟨bk113.1.2.2.2.1,(zp false [20,30] [40] 1 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3546,(zp false [17,23,53] [] 0 0 (by decide)),Z3546,Z3546⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 61 2 (by decide)),(zp false [24,27,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1078,(zp true [11,14,62] [] 0 0 (by decide)),Z1078,Z1078⟩,⟨Z1853,(R (zp true [25,35,62] [] 0 0 (by decide)) u90 90),Z1853,Z1853⟩,⟨Z2834,(zp false [5,9,20] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨(R u78 Z291 78),(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1211,(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),Z1211,Z1211⟩,⟨(R u112 (R u104 Z2092 104) 112),(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),(R u112 (R u104 Z2092 104) 112),(R u112 (R u104 Z2092 104) 112)⟩,⟨Z3052,(zp false [6,17,20] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [31,61] [32] 0 1 (by decide)) u96 96) u126 126),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1398,(R (zp true [21,22,35] [] 0 0 (by decide)) u87 87),Z1398,Z1398⟩,⟨bk109.1.2.1.2.2.1,(R (zp true [38,55,61] [] 0 0 (by decide)) u126 126),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3325,(zp false [9,24,57] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z814 78),(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1579,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z1579,Z1579⟩,⟨bk113.2.1.1.1.2.2,(zp false [33,53] [40] 1 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3614,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [7,26] [32] 0 1 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.1⟩,⟨Z1105,(R (zp true [11,22,38] [] 0 0 (by decide)) u87 87),Z1105,Z1105⟩,⟨bk45.1.1.2.2.1,(zp true [26,28,55] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u104 Z2869 104),(zp false [5,17,51] [] 0 0 (by decide)),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R Z350 u87 87),(R (R (zp true [22,31] [16] 1 0 (by decide)) u87 87) u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1266,(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),Z1266,Z1266⟩,⟨(R Z2202 u110 110),(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3102,(zp false [6,23,33] [] 0 0 (by decide)),Z3102,Z3102⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1425,(R (zp true [21,25,62] [] 0 0 (by decide)) u90 90),Z1425,Z1425⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,23] [40] 1 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3395,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z3395,Z3395⟩⟩,⟨⟨Z908,(R (zp true [7,25,62] [] 0 0 (by decide)) u90 90),Z908,Z908⟩,⟨Z1614,(R (R (zp true [22,26,61] [] 0 0 (by decide)) u87 87) u126 126),Z1614,Z1614⟩,⟨(R u84 Z2670 84),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3674,(zp false [18,27,53] [] 0 0 (by decide)),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 44 1 (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R u1 Z18 1)⟩,⟨(R u84 Z1022 84),(R (zp true [7,35,61] [] 0 0 (by decide)) u126 126),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [22,41,55] [] 0 0 (by decide)) u87 87),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2748,(zp false [3,23,53] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [11,14] [16] 1 0 (by decide)),(zp false [33,51,57] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1140,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z1140,Z1140⟩,⟨(R u104 Z1982 104),(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨Z2946,(zp false [5,23,51] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u104 Z389 104),(zp true [26,55] [32] 0 1 (by decide)),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1316,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1316,Z1316⟩,⟨bk107.2.1.1.2.1.2,(zp true [35,38,62] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3176,(zp false [6,30,54] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,11,35] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1507,(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),Z1507,Z1507⟩,⟨bk49.1.2.1.2.2.1,(zp false [9,53] [40] 1 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3496,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z35,(zb 53 5 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z35⟩,⟨(R u84 Z1038 84),(zp true [7,55,62] [] 0 0 (by decide)),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1780,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u90 90) u126 126),Z1780,Z1780⟩,⟨Z2787,(zp false [3,33,53] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z270,(zp true [11,62] [32] 0 1 (by decide)),Z270,Z270⟩,⟨Z1160,(zp true [11,38,59] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨(R Z2048 u111 111),(zp true [28,37,59] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨bk43.2.2.2.2.2.1,(zp false [5,30,54] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z480 u14 14),(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1362,(zp true [14,41,59] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk107.2.1.1.2.2.2,(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R u64 Z3266 64),(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1534,(zp true [21,38,59] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk113.1.2.1.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3563,(zp false [17,24,30] [] 0 0 (by decide)),Z3563,Z3563⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [7] [16,32] 1 0 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.1⟩,⟨Z1093,(zp true [11,21,28] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨(R Z1863 u40 40),(R (zp true [25,38,55] [] 0 0 (by decide)) u90 90),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R Z2838 u87 87),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z304,(R (zp true [21,25] [16] 1 0 (by decide)) u90 90),Z304,Z304⟩,⟨Z1221,(zp true [14,21,55] [] 0 0 (by decide)),Z1221,Z1221⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [31,35,55] [] 0 0 (by decide)) u96 96),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3067,(zp false [6,17,51] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [35,55] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1407,(R (zp true [21,22,55] [] 0 0 (by decide)) u87 87),Z1407,Z1407⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(zp true [41,55,59] [] 0 0 (by decide)),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨Z3339,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),Z3339,Z3339⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,22,55] [] 0 0 (by decide)) u87 87),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1583,(R (R (zp true [22,25,35] [] 0 0 (by decide)) u87 87) u90 90),Z1583,Z1583⟩,⟨(R Z2650 u20 20),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3620,(zp false [17,30,53] [] 0 0 (by decide)),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z139,(R (zp true [7,31] [32] 0 0 (by decide)) u96 96),(zp false [27,30,57] [] 0 0 (by decide)),Z139⟩,⟨Z1109,(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),Z1109,Z1109⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u104 Z2876 104),(zp false [5,18,23] [] 0 0 (by decide)),(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨Z354,(R (zp true [22,62] [16] 1 0 (by decide)) u87 87),Z354,Z354⟩,⟨Z1278,(R (zp true [14,25,55] [] 0 0 (by decide)) u90 90),Z1278,Z1278⟩,⟨bk43.1.2.2.2.2.1,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z602,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z602,Z602⟩,⟨(R Z1434 u20 20),(zp true [21,26,38] [] 0 0 (by decide)),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨bk113.1.1.1.2.2.2,(zp false [5,17] [40] 1 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3433,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z3433,Z3433⟩⟩,⟨⟨Z936,(R (zp true [7,26,61] [] 0 0 (by decide)) u126 126),Z936,Z936⟩,⟨(R Z1621 u96 96),(R (R (zp true [22,28,61] [] 0 0 (by decide)) u87 87) u126 126),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨Z2681,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),Z2681,Z2681⟩,⟨Z3682,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 48 0 (by decide)),(zp false [20,30,51] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨(R u84 Z1026 84),(R (zp true [7,37,61] [] 0 0 (by decide)) u126 126),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1742,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u87 87) u126 126),Z1742,Z1742⟩,⟨Z2756,(zp false [3,24,51] [] 0 0 (by decide)),Z2756,Z2756⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [11,26] [32] 0 1 (by decide)),(zp false [53,54,57] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨(R Z1145 u94 94),(R (zp true [11,31,55] [] 0 0 (by decide)) u96 96),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1996,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),Z1996,Z1996⟩,⟨Z2965,(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u104 Z395 104),(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1320,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1320,Z1320⟩,⟨bk43.2.1.2.2.1.1,(zp true [35,55,59] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u64 Z3220 64),(zp false [6,51,54] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u78 Z698 78),(zp true [7,11,59] [] 0 0 (by decide)),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1514 u94 94),(R (zp true [21,31,62] [] 0 0 (by decide)) u96 96),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3505,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Z3505,Z3505⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 9 (by decide)),(zp false [23,30,57] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1042,(zp true [11,14,21] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u90 90) u96 96),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2807,(zp false [3,53,54] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R u78 Z275 78),(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1165,(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),Z1165,Z1165⟩,⟨(R u112 (R u104 Z2080 104) 112),(R (zp true [28,38,61] [] 0 0 (by decide)) u126 126),(R u112 (R u104 Z2080 104) 112),(R u112 (R u104 Z2080 104) 112)⟩,⟨bk107.2.2.2.1.2.2,(zp false [5,53,57] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R u78 Z496 78),(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1385,(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),Z1385,Z1385⟩,⟨bk45.1.2.2.1.2.2,(zp true [37,55,62] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R u64 Z3273 64),(zp false [9,20,23] [] 0 0 (by decide)),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z755,(R (zp true [7,21,31] [] 0 0 (by decide)) u96 96),Z755,Z755⟩,⟨(R Z1545 u14 14),(zp true [21,41,59] [] 0 0 (by decide)),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨bk49.2.1.1.2.2.2,(zp false [23,51] [40] 1 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3574,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,(zp true [7,21] [16] 1 0 (by decide)),(zp false [24,30,51] [] 0 0 (by decide)),Z88⟩,⟨Z1097,(zp true [11,21,38] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨(R u104 Z1874 104),(R (R (zp true [25,41,61] [] 0 0 (by decide)) u90 90) u126 126),(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨(R u64 Z2842 64),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z310,(zp true [21,28] [16] 1 0 (by decide)),Z310,Z310⟩,⟨(R Z1226 u20 20),(R (R (zp true [14,22,25] [] 0 0 (by decide)) u87 87) u90 90),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3082,(zp false [6,18,30] [] 0 0 (by decide)),Z3082,Z3082⟩⟩,⟨⟨Z565,(zp true [37,41] [16] 1 0 (by decide)),Z565,Z565⟩,⟨Z1411,(R (zp true [21,25,26] [] 0 0 (by decide)) u90 90),Z1411,Z1411⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp true [41,59,62] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3359,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z3359,Z3359⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,25,26] [] 0 0 (by decide)) u90 90),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1587,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u87 87) u90 90),Z1587,Z1587⟩,⟨(R Z2654 u20 20),(zp false [3,5,30] [] 0 0 (by decide)),(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3639,(zp false [17,51,57] [] 0 0 (by decide)),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z152,(zp true [7,41] [16] 1 0 (by decide)),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z152⟩,⟨Z1113,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1113,Z1113⟩,⟨Z1943,(R (zp true [26,31,55] [] 0 0 (by decide)) u96 96),Z1943,Z1943⟩,⟨(R u104 Z2885 104),(zp false [5,20,27] [] 0 0 (by decide)),(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R Z374 u16 16),(R (R (zp true [25,31] [16] 1 0 (by decide)) u90 90) u96 96),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1302 u90 90),(zp true [14,26,28] [] 0 0 (by decide)),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨bk43.1.2.2.1.1,(R (R (zp true [31,55,61] [] 0 0 (by decide)) u96 96) u126 126),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z609,(zp true [55,62] [32] 0 1 (by decide)),Z609,Z609⟩,⟨Z1449,(zp true [21,26,62] [] 0 0 (by decide)),Z1449,Z1449⟩,⟨bk113.1.1.2.2.1,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3439,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),Z3439,Z3439⟩⟩,⟨⟨(R Z960 u20 20),(R (zp true [7,28,61] [] 0 0 (by decide)) u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1627,(R (R (zp true [22,31,41] [] 0 0 (by decide)) u87 87) u96 96),Z1627,Z1627⟩,⟨bk113.2.2.1.2.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3688,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 51 0 (by decide)),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.2⟩,⟨(R u84 Z1030 84),(R (zp true [7,38,61] [] 0 0 (by decide)) u126 126),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1754,(R (zp true [25,26,55] [] 0 0 (by decide)) u90 90),Z1754,Z1754⟩,⟨Z2773,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),Z2773,Z2773⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [11,35] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1151,(zp true [11,35,41] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨(R Z2021 u40 40),(R (zp true [28,31,55] [] 0 0 (by decide)) u96 96),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R Z2993 u126 126),(zp false [5,27,57] [] 0 0 (by decide)),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [28,59] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1324,(zp true [14,35,62] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨bk43.2.2.1.1.1,(zp true [35,59,62] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3252,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z3252,Z3252⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),(R (zp true [7,14,25] [] 0 0 (by decide)) u90 90),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1520,(zp true [21,35,59] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨bk113.1.2.2.1.2.1,(zp false [20,23] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3521,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 8 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1067,(zp true [11,14,38] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u90 90) u96 96),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2818,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),Z2818,Z2818⟩⟩,⟨⟨(R u78 Z284 78),(zp true [14,55] [16] 1 0 (by decide)),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1201,(R (zp true [11,59,61] [] 0 0 (by decide)) u126 126),Z1201,Z1201⟩,⟨(R u104 Z2087 104),(R (zp true [28,55,61] [] 0 0 (by decide)) u126 126),(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z512,(R (zp true [31,55] [32] 0 1 (by decide)) u96 96),Z512,Z512⟩,⟨Z1391,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1391,Z1391⟩,⟨bk45.2.1.1.2.2.2,(zp true [38,41,59] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R u64 Z3282 64),(zp false [9,23,53] [] 0 0 (by decide)),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨(R Z774 u111 111),(zp true [7,21,59] [] 0 0 (by decide)),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1575,(R (zp true [21,55,61] [] 0 0 (by decide)) u126 126),Z1575,Z1575⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3591,(zp false [17,27,57] [] 0 0 (by decide)),Z3591,Z3591⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [7,25] [16] 1 0 (by decide)) u90 90),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.2.2⟩,⟨Z1101,(zp true [11,21,62] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨(R u104 Z1880 104),(R (R (zp true [25,59,61] [] 0 0 (by decide)) u90 90) u126 126),(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨(R u64 Z2851 64),(zp false [5,17,23] [] 0 0 (by decide)),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z344,(R (zp true [21,61] [16] 1 0 (by decide)) u126 126),Z344,Z344⟩,⟨Z1254,(R (zp true [14,22,35] [] 0 0 (by decide)) u87 87),Z1254,Z1254⟩,⟨Z2177,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u96 96) u126 126),Z2177,Z2177⟩,⟨Z3098,(zp false [6,20,30] [] 0 0 (by decide)),Z3098,Z3098⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1417,(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),Z1417,Z1417⟩,⟨(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128)⟩,⟨Z3388,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z3388,Z3388⟩⟩,⟨⟨(R Z904 u20 20),(R (zp true [7,25,38] [] 0 0 (by decide)) u90 90),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1591,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z1591,Z1591⟩,⟨(R u84 Z2664 84),(zp false [3,6,30] [] 0 0 (by decide)),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3654,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(zp true [7,59] [16] 0 0 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R Z165 u20 20)⟩,⟨Z1124,(zp true [11,26,59] [] 0 0 (by decide)),Z1124,Z1124⟩,⟨(R Z1966 u40 40),(zp true [26,35,55] [] 0 0 (by decide)),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨bk49.2.2.2.1.1,(zp false [5,20,51] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (zp true [25,55] [32] 0 1 (by decide)) u90 90),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1308,(zp true [14,26,62] [] 0 0 (by decide)),Z1308,Z1308⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u96 96) u126 126),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z3153 u126 126),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z617,(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),Z617,Z617⟩,⟨Z1467,(zp true [21,28,41] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk113.1.1.2.2.2.2,(zp false [6,20] [40] 1 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3464,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u94 94),Z3464,Z3464⟩⟩,⟨⟨Z982,(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),Z982,Z982⟩,⟨(R u64 Z1634 64),(R (R (zp true [22,31,62] [] 0 0 (by decide)) u87 87) u96 96),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.2.2.2.1.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,⟨Z3712,(zp false [20,23,53] [] 0 0 (by decide)),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 42 3 (by decide)),(zp false [20,27,53] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R u84 Z1019 84),(R (zp true [7,31,62] [] 0 0 (by decide)) u96 96),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1646 u16 16),(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2731,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z189,(R (zp true [7,61] [32] 0 1 (by decide)) u126 126),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z189⟩,⟨Z1133,(zp true [11,28,59] [] 0 0 (by decide)),Z1133,Z1133⟩,⟨(R u104 Z1973 104),(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z384,(zp true [26,35] [32] 0 1 (by decide)),Z384,Z384⟩,⟨Z1313,(zp true [14,28,62] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨bk107.1.2.2.1.2.2,(zp true [35,38,55] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u64 Z3172 64),(zp false [6,30,33] [] 0 0 (by decide)),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [7,11,26] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1503,(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),Z1503,Z1503⟩,⟨Z2522,(zp false [6,54] [40] 1 0 (by decide)),Z2522,Z2522⟩,⟨Z3491,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 53 0 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.2.2⟩,⟨(R u84 Z1035 84),(zp true [7,41,62] [] 0 0 (by decide)),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1774,(R (zp true [25,28,38] [] 0 0 (by decide)) u90 90),Z1774,Z1774⟩,⟨(R Z2784 u126 126),(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z263,(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),Z263,Z263⟩,⟨Z1157,(zp true [11,37,59] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨(R u104 Z2029 104),(zp true [28,35,59] [] 0 0 (by decide)),(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨(R (R Z2998 u90 90) u126 126),(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨Z459,(R (zp true [31,35] [16] 0 0 (by decide)) u96 96),Z459,Z459⟩,⟨Z1333,(zp true [14,38,59] [] 0 0 (by decide)),Z1333,Z1333⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(zp true [37,38,62] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,⟨(R (R Z3262 u111 111) u128 128),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨Z724,(zp true [7,14,59] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1528,(R (zp true [21,37,61] [] 0 0 (by decide)) u126 126),Z1528,Z1528⟩,⟨bk113.1.2.2.1.2.2,(zp false [20,33] [40] 1 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3547,(zp false [17,23,57] [] 0 0 (by decide)),Z3547,Z3547⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 61 4 (by decide)),(zp false [24,27,54] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨(R Z1089 u87 87),(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z1858 u40 40),(R (zp true [25,37,55] [] 0 0 (by decide)) u90 90),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R Z2835 u87 87),(zp false [5,9,23] [] 0 0 (by decide)),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u78 Z293 78),(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1215,(zp true [14,21,26] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨(R u112 (R u104 Z2093 104) 112),(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),(R u112 (R u104 Z2093 104) 112),(R u112 (R u104 Z2093 104) 112)⟩,⟨(R u64 Z3057 64),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1399,(R (zp true [21,22,37] [] 0 0 (by decide)) u87 87),Z1399,Z1399⟩,⟨bk109.1.2.1.2.1,(zp true [38,55,62] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3327,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u112 (R u78 Z816 78) 112),(R (zp true [7,22,28] [] 0 0 (by decide)) u87 87),(R u112 (R u78 Z816 78) 112),(R u112 (R u78 Z816 78) 112)⟩,⟨Z1580,(R (R (zp true [22,25,26] [] 0 0 (by decide)) u87 87) u90 90),Z1580,Z1580⟩,⟨Z2626,(zp false [51,54] [40] 1 0 (by decide)),Z2626,Z2626⟩,⟨Z3615,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [7,28] [32] 0 0 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.2⟩,⟨Z1106,(R (zp true [11,22,55] [] 0 0 (by decide)) u87 87),Z1106,Z1106⟩,⟨bk109.1.1.2.1.1,(zp true [26,28,59] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2870,(zp false [5,17,53] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨(R Z351 u87 87),(R (R (zp true [22,31] [32] 0 1 (by decide)) u87 87) u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1267,(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),Z1267,Z1267⟩,⟨(R Z2203 u110 110),(R (R (zp true [31,38,61] [] 0 0 (by decide)) u96 96) u126 126),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R Z3103 u128 128),(zp false [6,23,51] [] 0 0 (by decide)),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z591 u16 16),(zp true [38,62] [16] 1 0 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1426,(R (zp true [21,26,31] [] 0 0 (by decide)) u96 96),Z1426,Z1426⟩,⟨(R u49 Z2505 49),(zp false [3,24] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3399,(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),Z3399,Z3399⟩⟩,⟨⟨(R u84 Z921 84),(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1617,(R (R (zp true [22,28,31] [] 0 0 (by decide)) u87 87) u96 96),Z1617,Z1617⟩,⟨(R u84 Z2672 84),(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3675,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 44 5 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.1⟩,⟨(R u84 Z1023 84),(zp true [7,35,62] [] 0 0 (by decide)),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [22,55,59] [] 0 0 (by decide)) u87 87),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2749,(zp false [3,23,54] [] 0 0 (by decide)),Z2749,Z2749⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [11,14] [32] 0 1 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨(R Z1142 u94 94),(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u104 Z1985 104),(zp true [26,55,62] [] 0 0 (by decide)),(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2958,(zp false [5,23,53] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨Z390,(zp true [26,62] [16] 1 0 (by decide)),Z390,Z390⟩,⟨Z1317,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z1317,Z1317⟩,⟨(R (R u107 Z2241 107) u111 111),(zp true [35,41,59] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3183,(zp false [6,33,53] [] 0 0 (by decide)),Z3183,Z3183⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [7,11,37] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1509,(R (zp true [21,31,55] [] 0 0 (by decide)) u96 96),Z1509,Z1509⟩,⟨bk49.1.2.1.2.1,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3498,(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 54 0 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.1.2⟩,⟨(R u84 Z1039 84),(R (zp true [7,59,61] [] 0 0 (by decide)) u126 126),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1781,(R (R (zp true [25,31,35] [] 0 0 (by decide)) u90 90) u96 96),Z1781,Z1781⟩,⟨Z2795,(zp false [3,51,53] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨(R Z271 u14 14),(R (zp true [14,25] [16] 1 0 (by decide)) u90 90),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1161,(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),Z1161,Z1161⟩,⟨(R u104 Z2076 104),(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨bk43.2.2.1.2.2.1,(zp false [5,51,53] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨(R Z484 u14 14),(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1365,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1365,Z1365⟩,⟨bk107.2.1.1.2.2.1,(zp true [37,41,62] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u64 Z3268 64),(zp false [9,17,30] [] 0 0 (by decide)),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [7,21,25] [] 0 0 (by decide)) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1537,(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),Z1537,Z1537⟩,⟨Z2574,(zp false [20,57] [40] 1 0 (by decide)),Z2574,Z2574⟩,⟨Z3564,(zp false [17,24,53] [] 0 0 (by decide)),Z3564,Z3564⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [7,11] [32] 0 0 (by decide)),(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.2.2⟩,⟨(R Z1094 u87 87),(R (zp true [11,21,31] [] 0 0 (by decide)) u96 96),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u104 Z1864 104),(R (zp true [25,38,59] [] 0 0 (by decide)) u90 90),(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨(R Z2839 u87 87),(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z307,(R (zp true [21,25] [32] 0 1 (by decide)) u90 90),Z307,Z307⟩,⟨(R Z1222 u20 20),(zp true [14,21,59] [] 0 0 (by decide)),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u64 Z3070 64),(zp false [6,17,53] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [35,59] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1408,(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),Z1408,Z1408⟩,⟨bk45.2.1.2.2.1,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3351,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1584,(R (R (zp true [22,25,37] [] 0 0 (by decide)) u87 87) u90 90),Z1584,Z1584⟩,⟨(R Z2651 u20 20),(zp false [3,5,20] [] 0 0 (by decide)),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3632,(zp false [17,30,57] [] 0 0 (by decide)),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),(zp false [27,51,53] [] 0 0 (by decide)),Z141⟩,⟨Z1110,(R (R (zp true [11,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1110,Z1110⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u104 Z2878 104),(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z356,(R (zp true [22,62] [32] 0 1 (by decide)) u87 87),Z356,Z356⟩,⟨Z1292,(R (zp true [14,25,59] [] 0 0 (by decide)) u90 90),Z1292,Z1292⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u96 96) u126 126),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk45.2.2.2.1.1,(zp false [6,24,30] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z603,(zp true [55,59] [32] 0 1 (by decide)),Z603,Z603⟩,⟨(R Z1439 u20 20),(zp true [21,26,41] [] 0 0 (by decide)),(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨bk113.1.1.1.1.2.2,(zp false [5,20] [40] 1 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3434,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z3434,Z3434⟩⟩,⟨⟨(R Z957 u20 20),(zp true [7,26,62] [] 0 0 (by decide)),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1622 u87 87) u96 96),(R (zp true [22,28,62] [] 0 0 (by decide)) u87 87),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨bk49.2.2.1.1.2.2,(zp false [3,17,20] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3683,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 48 1 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R u84 Z1027 84),(zp true [7,37,62] [] 0 0 (by decide)),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1743,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u87 87) u126 126),Z1743,Z1743⟩,⟨Z2757,(zp false [3,24,53] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [11,28] [32] 0 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R Z1146 u94 94),(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z2017 u40 40),(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2968,(R (zp false [5,27,29] [] 0 0 (by decide)) u94 94),Z2968,Z2968⟩⟩,⟨⟨(R u104 Z397 104),(zp true [28,35] [32] 0 1 (by decide)),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1321,(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),Z1321,Z1321⟩,⟨bk43.2.1.2.1.1,(R (zp true [35,55,61] [] 0 0 (by decide)) u126 126),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3237,(zp false [6,51,57] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨(R u78 Z699 78),(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1515 u94 94),(zp true [21,35,37] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,53] [40] 1 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3506,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z3506,Z3506⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 57 3 (by decide)),(zp false [23,33,53] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z1063,(R (zp true [11,14,22] [] 0 0 (by decide)) u87 87),Z1063,Z1063⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [25,31,55] [] 0 0 (by decide)) u90 90) u96 96),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2809,(zp false [5,6,17] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨Z276,(zp true [14,35] [16] 1 0 (by decide)),Z276,Z276⟩,⟨Z1166,(zp true [11,55,59] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨(R u112 (R u104 Z2083 104) 112),(zp true [28,38,62] [] 0 0 (by decide)),(R u112 (R u104 Z2083 104) 112),(R u112 (R u104 Z2083 104) 112)⟩,⟨bk107.2.2.2.1.2.1,(zp false [6,9,23] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z498 78),(R (zp true [31,41] [32] 0 0 (by decide)) u96 96),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1387,(zp true [14,55,62] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨bk45.1.2.2.1.1,(R (zp true [37,59,61] [] 0 0 (by decide)) u126 126),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R u64 Z3275 64),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z758,(zp true [7,21,38] [] 0 0 (by decide)),Z758,Z758⟩,⟨Z1572,(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),Z1572,Z1572⟩,⟨bk49.2.1.1.1.2.1,(zp false [23,53] [40] 1 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3575,(zp false [17,27,51] [] 0 0 (by decide)),Z3575,Z3575⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [7,21] [32] 0 1 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1098,(zp true [11,21,55] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨(R u104 Z1875 104),(R (zp true [25,55,59] [] 0 0 (by decide)) u90 90),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u64 Z2845 64),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z320,(zp true [21,28] [32] 0 1 (by decide)),Z320,Z320⟩,⟨(R u84 Z1239 84),(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2155,(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),Z2155,Z2155⟩,⟨Z3092,(zp false [6,18,53] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨Z567,(zp true [37,41] [32] 0 1 (by decide)),Z567,Z567⟩,⟨Z1413,(R (zp true [21,25,28] [] 0 0 (by decide)) u90 90),Z1413,Z1413⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3373,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z3373,Z3373⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [7,25,31] [] 0 0 (by decide)) u90 90) u96 96),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1588,(R (R (zp true [22,25,59] [] 0 0 (by decide)) u87 87) u90 90),Z1588,Z1588⟩,⟨Z2659,(zp false [3,6,17] [] 0 0 (by decide)),Z2659,Z2659⟩,⟨Z3641,(zp false [17,53,54] [] 0 0 (by decide)),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z159,(zp true [7,41] [32] 0 1 (by decide)),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z159⟩,⟨Z1114,(R (zp true [11,25,62] [] 0 0 (by decide)) u90 90),Z1114,Z1114⟩,⟨Z1962,(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),Z1962,Z1962⟩,⟨(R Z2888 u128 128),(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (zp true [25,37] [16] 1 0 (by decide)) u90 90),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1304 u90 90),(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [31,55,62] [] 0 0 (by decide)) u96 96),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk109.2.2.2.2.1,(zp false [6,27,30] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z612,(R (zp true [59,61] [32] 0 1 (by decide)) u126 126),Z612,Z612⟩,⟨(R u84 Z1459 84),(R (zp true [21,28,31] [] 0 0 (by decide)) u96 96),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨bk113.1.1.2.1.2.1,(zp false [5,53] [40] 1 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3460,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Z3460,Z3460⟩⟩,⟨⟨(R u84 Z970 84),(zp true [7,28,62] [] 0 0 (by decide)),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u64 Z1629 64),(R (R (zp true [22,31,55] [] 0 0 (by decide)) u87 87) u96 96),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,17,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3707,(zp false [20,23,30] [] 0 0 (by decide)),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 51 1 (by decide)),(zp false [23,24,57] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨(R u84 Z1031 84),(zp true [7,38,62] [] 0 0 (by decide)),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1755,(R (zp true [25,26,59] [] 0 0 (by decide)) u90 90),Z1755,Z1755⟩,⟨Z2779,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z2779,Z2779⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [11,37] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1152,(zp true [11,35,59] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z2022,(R (zp true [28,31,59] [] 0 0 (by decide)) u96 96),Z2022,Z2022⟩,⟨(R (R Z2994 u90 90) u126 126),(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1325,(zp true [14,37,41] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,⟨Z3255,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z3255,Z3255⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(zp true [7,14,26] [] 0 0 (by decide)),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1521,(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),Z1521,Z1521⟩,⟨bk113.1.2.1.2.2.2,(zp false [20,24] [40] 1 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3525,(zp false [17,20,30] [] 0 0 (by decide)),Z3525,Z3525⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(m.conC 0 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1068,(zp true [11,14,55] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨bk107.1.2.1.1.1,(R (zp true [25,35,55] [] 0 0 (by decide)) u90 90),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2821,(zp false [5,6,30] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨(R u78 Z287 78),(zp true [14,55] [32] 0 1 (by decide)),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1204,(zp true [11,59,62] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨(R u104 Z2088 104),(zp true [28,55,62] [] 0 0 (by decide)),(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [31,59] [16] 1 0 (by decide)) u96 96),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1392,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1392,Z1392⟩,⟨(R u45 Z2312 45),(R (zp true [38,41,61] [] 0 0 (by decide)) u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3317,(zp false [9,24,27] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨(R Z776 u111 111),(R (zp true [7,21,61] [] 0 0 (by decide)) u126 126),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1576,(zp true [21,55,62] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk113.2.1.2.1.1,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3601,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (zp true [7,25] [32] 0 0 (by decide)) u90 90),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.2.2⟩,⟨Z1102,(R (R (zp true [11,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1102,Z1102⟩,⟨(R u104 Z1882 104),(R (zp true [25,59,62] [] 0 0 (by decide)) u90 90),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2853,(zp false [5,17,27] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R Z347 u87 87),(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1255,(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),Z1255,Z1255⟩,⟨Z2178,(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),Z2178,Z2178⟩,⟨(R Z3099 u128 128),(zp false [6,20,53] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [38,55] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1419,(R (zp true [21,25,38] [] 0 0 (by decide)) u90 90),Z1419,Z1419⟩,⟨bk49.1.1.1.1.2.2,(R (zp true [59,61,62] [] 0 0 (by decide)) u126 126),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3392,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z3392,Z3392⟩⟩,⟨⟨(R Z905 u20 20),(R (zp true [7,25,55] [] 0 0 (by decide)) u90 90),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1592,(R (R (zp true [22,26,31] [] 0 0 (by decide)) u87 87) u96 96),Z1592,Z1592⟩,⟨Z2665,(zp false [3,6,53] [] 0 0 (by decide)),Z2665,Z2665⟩,⟨Z3656,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),(zp true [7,59] [32] 0 0 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R u84 Z175 84)⟩,⟨Z1125,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z1125,Z1125⟩,⟨(R Z1967 u40 40),(zp true [26,35,59] [] 0 0 (by decide)),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨bk113.2.2.2.1.2.2,(zp false [5,20,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z380,(R (zp true [25,59] [16] 1 0 (by decide)) u90 90),Z380,Z380⟩,⟨Z1309,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Z1309,Z1309⟩,⟨bk107.1.2.2.2.1.2,(zp true [35,37,41] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u64 Z3160 64),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩,⟨⟨Z618,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),Z618,Z618⟩,⟨Z1468,(zp true [21,28,55] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk113.1.1.2.2.2.1,(zp false [6,23] [40] 1 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3465,(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),Z3465,Z3465⟩⟩,⟨⟨(R Z988 u87 87),(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1636,(R (zp true [22,35,59] [] 0 0 (by decide)) u87 87),Z1636,Z1636⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,20,23] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,⟨Z3713,(zp false [20,23,54] [] 0 0 (by decide)),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 42 5 (by decide)),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.2⟩,⟨(R u84 Z1020 84),(zp true [7,35,38] [] 0 0 (by decide)),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [22,38,61] [] 0 0 (by decide)) u87 87) u126 126),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2734,(zp false [3,23,30] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z194,(zp true [7,62] [16] 1 0 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z194⟩,⟨Z1134,(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),Z1134,Z1134⟩,⟨Z1979,(zp true [26,38,55] [] 0 0 (by decide)),Z1979,Z1979⟩,⟨bk113.2.2.2.2.2.2,(zp false [5,23,30] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z385,(zp true [26,37] [32] 0 1 (by decide)),Z385,Z385⟩,⟨Z1314,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z1314,Z1314⟩,⟨bk107.1.2.2.1.1,(zp true [35,38,59] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u64 Z3173 64),(zp false [6,30,51] [] 0 0 (by decide)),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [7,11,28] [] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1505,(R (zp true [21,31,37] [] 0 0 (by decide)) u96 96),Z1505,Z1505⟩,⟨bk49.1.2.1.2.2.2,(zp false [9,20] [40] 1 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3493,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 53 1 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.1⟩,⟨(R u84 Z1036 84),(zp true [7,55,59] [] 0 0 (by decide)),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1778,(R (zp true [25,28,55] [] 0 0 (by decide)) u90 90),Z1778,Z1778⟩,⟨(R Z2785 u126 126),(zp false [3,30,53] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z268 u14 14),(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1158,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),Z1158,Z1158⟩,⟨(R u104 Z2032 104),(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2999,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),Z2999,Z2999⟩⟩,⟨⟨Z462,(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),Z462,Z462⟩,⟨Z1360,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z1360,Z1360⟩,⟨(R u112 bk107.2.1.2.2.2.2 112),(zp true [37,41,55] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.2 112),(R u112 bk107.2.1.2.2.2.2 112)⟩,⟨(R Z3263 u111 111),(zp false [9,17,24] [] 0 0 (by decide)),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1530,(zp true [21,37,62] [] 0 0 (by decide)),Z1530,Z1530⟩,⟨bk113.2.1.1.1.1,(zp false [20,51] [40] 1 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3553,(zp false [17,24,27] [] 0 0 (by decide)),Z3553,Z3553⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(m.conC 6 (by decide)),(zp false [24,27,57] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨(R Z1090 u87 87),(R (zp true [11,21,25] [] 0 0 (by decide)) u90 90),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z1859 u40 40),(R (zp true [25,37,59] [] 0 0 (by decide)) u90 90),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R Z2836 u87 87),(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z296,(zp true [14,62] [16] 1 0 (by decide)),Z296,Z296⟩,⟨Z1216,(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),Z1216,Z1216⟩,⟨(R u112 (R u104 Z2095 104) 112),(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),(R u112 (R u104 Z2095 104) 112),(R u112 (R u104 Z2095 104) 112)⟩,⟨(R u64 Z3063 64),(zp false [6,17,30] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1403,(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),Z1403,Z1403⟩,⟨bk109.1.2.1.1.2,(R (zp true [38,59,61] [] 0 0 (by decide)) u126 126),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3328,(zp false [9,27,57] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨(R u112 (R u78 Z818 78) 112),(R (R (zp true [7,22,31] [] 0 0 (by decide)) u87 87) u96 96),(R u112 (R u78 Z818 78) 112),(R u112 (R u78 Z818 78) 112)⟩,⟨Z1581,(R (R (zp true [22,25,28] [] 0 0 (by decide)) u87 87) u90 90),Z1581,Z1581⟩,⟨Z2628,(zp false [53,54] [40] 1 0 (by decide)),Z2628,Z2628⟩,⟨Z3616,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [7,28] [32] 0 1 (by decide)),(zp false [27,30,51] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1107,(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),Z1107,Z1107⟩,⟨bk109.1.1.2.2.1,(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u104 Z2872 104),(zp false [5,17,57] [] 0 0 (by decide)),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R Z352 u87 87),(R (zp true [22,55] [32] 0 1 (by decide)) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1275,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1275,Z1275⟩,⟨(R Z2204 u110 110),(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R Z3104 u128 128),(zp false [6,23,53] [] 0 0 (by decide)),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z592,(zp true [38,62] [32] 0 1 (by decide)),Z592,Z592⟩,⟨Z1429,(zp true [21,26,35] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨bk113.1.1.1.2.1,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3417,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u84 Z922 84),(zp true [7,26,41] [] 0 0 (by decide)),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1619 u87 87) u96 96),(R (zp true [22,28,55] [] 0 0 (by decide)) u87 87),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u84 Z2674 84),(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3679,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(m.conC 4 (by decide)),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.1⟩,⟨(R u84 Z1024 84),(zp true [7,37,41] [] 0 0 (by decide)),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [22,55,61] [] 0 0 (by decide)) u87 87) u126 126),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2750,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z2750,Z2750⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),(zp false [51,53,57] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨(R Z1143 u94 94),(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1988,(R (zp true [26,59,61] [] 0 0 (by decide)) u126 126),Z1988,Z1988⟩,⟨Z2959,(zp false [5,23,54] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨(R u104 Z392 104),(zp true [26,62] [32] 0 1 (by decide)),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1318,(R (zp true [14,31,55] [] 0 0 (by decide)) u96 96),Z1318,Z1318⟩,⟨Z2242,(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),Z2242,Z2242⟩,⟨Z3211,(zp false [6,33,54] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [7,11,38] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1510,(R (zp true [21,31,59] [] 0 0 (by decide)) u96 96),Z1510,Z1510⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,20] [40] 1 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3500,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),Z3500,Z3500⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(m.conC 3 (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨(R u84 Z1040 84),(zp true [7,59,62] [] 0 0 (by decide)),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1782,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u90 90) u96 96),Z1782,Z1782⟩,⟨Z2796,(zp false [3,51,54] [] 0 0 (by decide)),Z2796,Z2796⟩⟩,⟨⟨(R Z272 u14 14),(zp true [14,28] [32] 0 1 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1162,(zp true [11,38,62] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨(R u112 (R u104 Z2077 104) 112),(zp true [28,38,55] [] 0 0 (by decide)),(R u112 (R u104 Z2077 104) 112),(R u112 (R u104 Z2077 104) 112)⟩,⟨bk107.2.2.2.2.1.1,(zp false [5,51,54] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z486 78),(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1371,(zp true [14,41,62] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk107.2.2.1.1.1,(zp true [37,55,59] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R u64 Z3269 64),(zp false [9,17,57] [] 0 0 (by decide)),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z750,(zp true [7,21,26] [] 0 0 (by decide)),Z750,Z750⟩,⟨(R Z1540 u14 14),(zp true [21,38,62] [] 0 0 (by decide)),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨Z2575,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z2575,Z2575⟩,⟨Z3569,(zp false [17,24,54] [] 0 0 (by decide)),Z3569,Z3569⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zp true [7,14] [16] 1 0 (by decide)),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),bk65.1.2.2.2.1.1⟩,⟨Z1095,(zp true [11,21,35] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨(R u104 Z1869 104),(R (R (zp true [25,38,61] [] 0 0 (by decide)) u90 90) u126 126),(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨Z2840,(R (zp false [5,15,27] [] 0 0 (by decide)) u16 16),Z2840,Z2840⟩⟩,⟨⟨Z308,(zp true [21,26] [16] 1 0 (by decide)),Z308,Z308⟩,⟨(R Z1223 u20 20),(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp true [31,35,61] [] 0 0 (by decide)) u96 96) u126 126),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3076,(zp false [6,17,54] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [35,61] [16] 1 0 (by decide)) u126 126),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1409,(R (R (zp true [21,22,61] [] 0 0 (by decide)) u87 87) u126 126),Z1409,Z1409⟩,⟨bk45.2.1.2.2.2.1,(zp true [41,55,62] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3352,(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [7,22,61] [] 0 0 (by decide)) u87 87) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1585,(R (R (zp true [22,25,38] [] 0 0 (by decide)) u87 87) u90 90),Z1585,Z1585⟩,⟨(R Z2652 u20 20),(zp false [3,5,23] [] 0 0 (by decide)),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3633,(zp false [17,51,53] [] 0 0 (by decide)),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z146,(zp true [7,37] [32] 0 1 (by decide)),(zp false [27,53,54] [] 0 0 (by decide)),Z146⟩,⟨Z1111,(R (zp true [11,25,55] [] 0 0 (by decide)) u90 90),Z1111,Z1111⟩,⟨bk109.1.2.1.1.1,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2879,(zp false [5,20,23] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨Z359,(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),Z359,Z359⟩,⟨Z1293,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1293,Z1293⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [6,24,33] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z605,(R (zp true [55,61] [16] 1 0 (by decide)) u126 126),Z605,Z605⟩,⟨(R u84 Z1447 84),(zp true [21,26,59] [] 0 0 (by decide)),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨bk113.1.1.1.1.2.1,(zp false [5,23] [40] 1 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3436,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z3436,Z3436⟩⟩,⟨⟨(R Z958 u20 20),(R (zp true [7,28,31] [] 0 0 (by decide)) u96 96),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1623 u87 87) u96 96),(R (R (zp true [22,31,35] [] 0 0 (by decide)) u87 87) u96 96),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,17,23] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3684,(zp false [18,30,51] [] 0 0 (by decide)),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 48 4 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨(R u84 Z1028 84),(zp true [7,38,41] [] 0 0 (by decide)),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1744,(R (zp true [25,26,28] [] 0 0 (by decide)) u90 90),Z1744,Z1744⟩,⟨Z2764,(zp false [3,24,57] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R Z1147 u94 94),(R (R (zp true [11,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z2018 u40 40),(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2975,(zp false [5,27,51] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨(R u104 Z399 104),(zp true [28,55] [16] 1 0 (by decide)),(R u104 Z399 104),(R u104 Z399 104)⟩,⟨Z1322,(zp true [14,35,59] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨bk43.2.1.1.2.2.2,(zp true [35,55,62] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3248,(zp false [6,53,54] [] 0 0 (by decide)),Z3248,Z3248⟩⟩,⟨⟨(R u78 Z702 78),(zp true [7,11,62] [] 0 0 (by decide)),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1516 u94 94),(zp true [21,35,38] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk49.1.2.1.1.2.2,(zp false [18,20] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3517,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(m.conC 2 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z1064,(R (zp true [11,14,25] [] 0 0 (by decide)) u90 90),Z1064,Z1064⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u90 90) u96 96),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2810,(zp false [5,6,20] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨(R u78 Z281 78),(zp true [14,37] [16] 1 0 (by decide)),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1167,(R (zp true [11,55,61] [] 0 0 (by decide)) u126 126),Z1167,Z1167⟩,⟨(R u112 (R u104 Z2084 104) 112),(zp true [28,41,55] [] 0 0 (by decide)),(R u112 (R u104 Z2084 104) 112),(R u112 (R u104 Z2084 104) 112)⟩,⟨bk107.2.2.2.1.1,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1389,(R (zp true [14,59,61] [] 0 0 (by decide)) u126 126),Z1389,Z1389⟩,⟨bk45.1.2.1.2.2.2,(zp true [37,59,62] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨(R u64 Z3277 64),(zp false [9,20,53] [] 0 0 (by decide)),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R Z772 u111 111),(zp true [7,21,41] [] 0 0 (by decide)),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1573,(zp true [21,41,62] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3578,(zp false [17,27,53] [] 0 0 (by decide)),Z3578,Z3578⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [7,22] [32] 0 0 (by decide)) u87 87),(zp false [24,30,57] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1099,(zp true [11,21,59] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨(R u104 Z1876 104),(R (R (zp true [25,55,61] [] 0 0 (by decide)) u90 90) u126 126),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2847,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z2847,Z2847⟩⟩,⟨⟨Z323,(zp true [21,55] [16] 1 0 (by decide)),Z323,Z323⟩,⟨(R u84 Z1240 84),(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2175,(R (zp true [31,37,55] [] 0 0 (by decide)) u96 96),Z2175,Z2175⟩,⟨Z3093,(zp false [6,20,23] [] 0 0 (by decide)),Z3093,Z3093⟩⟩,⟨⟨Z573,(zp true [37,55] [32] 0 1 (by decide)),Z573,Z573⟩,⟨Z1414,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1414,Z1414⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp true [55,59,61] [] 0 0 (by decide)) u126 126),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3375,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,25,35] [] 0 0 (by decide)) u90 90),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1589,(R (R (R (zp true [22,25,61] [] 0 0 (by decide)) u87 87) u90 90) u126 126),Z1589,Z1589⟩,⟨Z2662,(zp false [3,6,23] [] 0 0 (by decide)),Z2662,Z2662⟩,⟨Z3652,(zp false [17,53,57] [] 0 0 (by decide)),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(zp true [7,55] [32] 0 0 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),(R Z162 u20 20)⟩,⟨Z1115,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Z1115,Z1115⟩,⟨(R Z1964 u40 40),(R (R (zp true [26,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2893,(zp false [5,20,30] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (zp true [25,38] [16] 1 0 (by decide)) u90 90),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R Z1305 u90 90),(zp true [14,26,55] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u96 96) u126 126),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk109.2.2.1.2.2.1,(zp false [6,27,54] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z615,(zp true [59,62] [16] 1 0 (by decide)),Z615,Z615⟩,⟨(R (R Z1462 u90 90) u96 96),(zp true [21,28,35] [] 0 0 (by decide)),(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨bk113.1.1.2.1.1,(zp false [6,9] [40] 1 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3462,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),Z3462,Z3462⟩⟩,⟨⟨(R u84 Z971 84),(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1630,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u87 87) u96 96),Z1630,Z1630⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,17,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3708,(zp false [20,23,33] [] 0 0 (by decide)),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 51 2 (by decide)),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.2.1⟩,⟨(R u84 Z1032 84),(zp true [7,41,55] [] 0 0 (by decide)),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1756,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u90 90) u126 126),Z1756,Z1756⟩,⟨(R Z2781 u126 126),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [11,55] [16] 1 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1153,(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),Z1153,Z1153⟩,⟨(R u104 Z2025 104),(R (R (zp true [28,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨(R (R Z2995 u90 90) u126 126),(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1326,(zp true [14,37,59] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨bk107.2.1.2.1.2.1,(zp true [37,38,41] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R (R Z3258 u111 111) u128 128),(R (zp false [9,15,27] [] 0 0 (by decide)) u16 16),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(zp true [7,14,28] [] 0 0 (by decide)),(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨Z1523,(zp true [21,35,62] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk113.1.2.1.2.2.1,(zp false [20,27] [40] 1 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3542,(zp false [17,20,53] [] 0 0 (by decide)),Z3542,Z3542⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(m.conC 1 (by decide)),(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.2⟩,⟨Z1076,(zp true [11,14,59] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1833,(R (zp true [25,35,59] [] 0 0 (by decide)) u90 90),Z1833,Z1833⟩,⟨Z2827,(zp false [5,6,53] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨(R u78 Z288 78),(zp true [14,59] [16] 1 0 (by decide)),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1209,(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),Z1209,Z1209⟩,⟨(R u112 (R u104 Z2089 104) 112),(R (zp true [28,59,61] [] 0 0 (by decide)) u126 126),(R u112 (R u104 Z2089 104) 112),(R u112 (R u104 Z2089 104) 112)⟩,⟨bk107.2.2.1.2.2.1,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1393,(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),Z1393,Z1393⟩,⟨bk109.1.2.1.2.2.2,(zp true [38,41,62] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3319,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z804 78),(zp true [7,21,62] [] 0 0 (by decide)),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1577,(R (zp true [21,59,61] [] 0 0 (by decide)) u126 126),Z1577,Z1577⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3602,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [7,25] [32] 0 1 (by decide)) u90 90),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.1⟩,⟨Z1103,(R (zp true [11,22,28] [] 0 0 (by decide)) u87 87),Z1103,Z1103⟩,⟨Z1887,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u90 90) u126 126),Z1887,Z1887⟩,⟨(R u64 Z2855 64),(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z348,(R (zp true [22,28] [16] 1 0 (by decide)) u87 87),Z348,Z348⟩,⟨Z1260,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u87 87) u126 126),Z1260,Z1260⟩,⟨Z2196,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Z2196,Z2196⟩,⟨(R Z3100 u128 128),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z588 u16 16),(zp true [38,59] [32] 0 1 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1420,(R (zp true [21,25,55] [] 0 0 (by decide)) u90 90),Z1420,Z1420⟩,⟨bk49.1.1.1.2.1,(zp false [3,17] [40] 1 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3393,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),Z3393,Z3393⟩⟩,⟨⟨(R Z906 u20 20),(R (zp true [7,25,59] [] 0 0 (by decide)) u90 90),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1610,(R (zp true [22,26,55] [] 0 0 (by decide)) u87 87),Z1610,Z1610⟩,⟨Z2668,(zp false [3,6,54] [] 0 0 (by decide)),Z2668,Z2668⟩,⟨Z3671,(zp false [18,23,30] [] 0 0 (by decide)),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),(zp true [7,59] [32] 0 1 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),(R u84 Z177 84)⟩,⟨Z1127,(zp true [11,26,62] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨(R Z1969 u40 40),(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨bk113.2.2.2.2.1.1,(zp false [5,20,54] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z381,(R (R (zp true [25,61] [16] 1 0 (by decide)) u90 90) u126 126),Z381,Z381⟩,⟨Z1310,(zp true [14,28,55] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨bk107.2.1.1.1.1,(zp true [35,37,59] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u64 Z3162 64),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,11,14] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1471,(zp true [21,28,59] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk113.1.2.1.1.2.2,(zp false [6,24] [40] 1 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3467,(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),Z3467,Z3467⟩⟩,⟨⟨(R u84 Z1016 84),(R (zp true [7,31,55] [] 0 0 (by decide)) u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u64 Z1638 64),(R (R (zp true [22,35,61] [] 0 0 (by decide)) u87 87) u126 126),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,⟨Z3715,(zp false [20,23,57] [] 0 0 (by decide)),Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
