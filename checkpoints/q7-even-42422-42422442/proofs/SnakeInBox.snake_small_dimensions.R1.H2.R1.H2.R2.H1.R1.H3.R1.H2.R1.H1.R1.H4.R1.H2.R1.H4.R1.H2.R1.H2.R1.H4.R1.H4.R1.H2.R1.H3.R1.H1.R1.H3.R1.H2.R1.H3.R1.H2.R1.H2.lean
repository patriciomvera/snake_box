import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s29679 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144008871808172060) (lf 57349) (lf 57349)) (node (lf 117111747322053) (lf 8855365006862502707272) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 7674611236765148987428) (lf 15906676901) (lf 15906676901)) (lf 3359067)) (node (node (lf 112711552868493) (lf 8855211861385427648542) (lf 112711552868493) (lf 112711552868493)) (node (lf 100344827939107644646129676) (lf 14161281086) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175194347) (lf 130857722298476) (lf 16175194347) (lf 16175194347)) (lf 116561319460892)) (node (node (lf 10478164980977407000588) (lf 1144024264971190312) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 114912858284177) (lf 17180983304) (lf 114912858284177) (lf 114912858284177)) (lf 1711436586065690716) (lf 954875276826345539)) (node (node (lf 130303739125925) (lf 1008911876090232884) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728667) (lf 140748226986004) (lf 1728667) (lf 1728667)) (lf 3440913) (lf 1080943082922737680))) (node (node (node (lf 13221568645) (lf 1135012667535654940) (lf 13221568645) (lf 13221568645)) (node (lf 13893181639) (lf 8855392030659290234956) (lf 13893181639) (lf 13893181639)) (node (lf 7315742795) (lf 1062952877159186468) (lf 7315742795) (lf 7315742795)) (lf 3178861)) (node (node (lf 10671480971) (lf 8265006123018195828766) (lf 10671480971) (lf 10671480971)) (node (lf 8707854109071898132676) (lf 1099000916034355242) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657386792662138960) (lf 1098992666072973368) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 1135014319085289502)) (node (node (lf 10805829777) (lf 1144052852273938472) (lf 10805829777) (lf 10805829777)) (node (lf 8855446076609906966672) (lf 140748226920460) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 9445872513900345000124) (lf 1144037459110920259)) (node (node (lf 31339638464533) (lf 1080977167783411764) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101305045) (lf 140750106034196) (lf 15101305045) (lf 15101305045)) (lf 3326245) (lf 7822338300747308433424))) (node (node (node (lf 13490004101) (lf 1008919572671741980) (lf 13490004101) (lf 13490004101)) (node (lf 114912455614601) (lf 9372026966613175435342) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792429645) (lf 936852087995236394) (lf 68726792429645) (lf 68726792429645)) (lf 3506557)) (node (node (lf 114908697059465) (lf 7822347315643144585246) (lf 114908697059465) (lf 114908697059465)) (node (lf 8191291231262545068174) (lf 2097375) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727329415221) (lf 140753461805166) (lf 68727329415221) (lf 68727329415221)) (lf 954857684640227372)) (node (node (lf 88255274378863047984037892) (lf 9298023798844391161900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1098999269653364884) (lf 17181016076) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 140204511707358) (lf 1134986279256293392)) (node (node (lf 137451571331226) (lf 8265042170506912530496) (lf 137451571331226) (lf 137451571331226)) (node (lf 1843297) (lf 13959954512) (lf 1843297) (lf 1843297)) (lf 3375425) (lf 9372080975723843518480))) (node (node (node (lf 24740957888523) (lf 864777994169024542) (lf 24740957888523) (lf 24740957888523)) (node (lf 13893214411) (lf 14161117196) (lf 13893214411) (lf 13893214411)) (node (lf 139104127590573) (lf 15570796648) (lf 139104127590573) (lf 139104127590573)) (lf 107212047810576)) (node (node (lf 2080563219) (lf 927836086473162792) (lf 2080563219) (lf 2080563219)) (node (lf 62127843418185) (lf 140751649931332) (lf 62127843418185) (lf 62127843418185)) (lf 2097396) (lf 918841539252813888)) (node (node (lf 1400875) (lf 9298086849239174463532) (lf 1400875) (lf 1400875)) (node (lf 1007709) (lf 1153051256375050252) (lf 1007709) (lf 1007709)) (lf 17248952545) (lf 1080943082922639376)) (node (node (lf 12953551008) (lf 8855392024062220468288) (lf 12953551008) (lf 12953551008)) (node (lf 1925315) (lf 936856485370658884) (lf 1925315) (lf 1925315)) (lf 3440973) (lf 112155286634524)))) (node (node (node (node (lf 1597573) (lf 113254932578332) (lf 1597573) (lf 1597573)) (node (lf 117111478853765) (lf 9371900862525073948744) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 107763145932836) (lf 7449944167) (lf 7449944167)) (lf 3408225)) (node (node (lf 7527046280383705464964) (lf 900806791724957726) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130305886871749) (lf 122609506451536) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773485263) (lf 12616974392) (lf 140203773485263) (lf 140203773485263)) (lf 139651063988252)) (node (node (lf 1279072873654419468) (lf 1008919572671741992) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 123709085556937) (lf 936852085713534984) (lf 123709085556937) (lf 123709085556937)) (lf 141304224768189) (lf 1144026468625399884)) (node (node (lf 130303739076749) (lf 954873077803057204) (lf 130303739076749) (lf 130303739076749)) (node (lf 9224371956932425629850) (lf 1153011674492731412) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3375389) (lf 7527136352371890192400))) (node (node (node (lf 11074183301) (lf 954873077803057180) (lf 11074183301) (lf 11074183301)) (node (lf 57729796874309) (lf 9298167931624653324364) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 9002947946860493013028) (lf 15906726091) (lf 15906726091)) (lf 3457393)) (node (node (lf 1187857) (lf 7527172388865490616350) (lf 1187857) (lf 1187857)) (node (lf 8707854107422429315212) (lf 1826872) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303419347177) (lf 114361826410558) (lf 141303419347177) (lf 141303419347177)) (lf 113262784528424)) (node (node (lf 123705863954577) (lf 927836086473228332) (lf 123705863954577) (lf 123705863954577)) (node (lf 1745107) (lf 1153011673955860492) (lf 1745107) (lf 1745107)) (lf 2089087) (lf 1144052856904466556)) (node (node (lf 1387139475112755220) (lf 1080980466318344244) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 16980353237) (lf 1153055654958497812) (lf 16980353237) (lf 16980353237)) (lf 3195179) (lf 9371864802941729341456))) (node (node (node (lf 2885787659) (lf 1008922871206674460) (lf 2885787659) (lf 2885787659)) (node (lf 128106595131529) (lf 9371954912317672259668) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057873101) (lf 1153049059365027882) (lf 132507057873101) (lf 132507057873101)) (lf 3408255)) (node (node (lf 114909770817677) (lf 9298113863140357341214) (lf 114909770817677) (lf 114909770817677)) (node (lf 1712209) (lf 122609505796152) (lf 1712209) (lf 1712209)) (node (lf 68727329169461) (lf 1153051260133146692) (lf 68727329169461) (lf 68727329169461)) (lf 1144021519279570988)) (node (node (lf 15302230181) (lf 8855337969871575646252) (lf 15302230181) (lf 15302230181)) (node (lf 974937) (lf 140746884055052) (lf 974937) (lf 974937)) (lf 17249067249) (lf 711647909451644944)) (node (node (lf 139101174472877) (lf 7600977398250670227520) (lf 139101174472877) (lf 139101174472877)) (node (lf 1585320401457348688) (lf 12617777208) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3506497) (lf 864777994168942620))) (node (node (node (lf 42334217707533) (lf 954849988058611742) (lf 42334217707533) (lf 42334217707533)) (node (lf 13893197963) (lf 122606285078542) (lf 13893197963) (lf 13893197963)) (node (lf 9298240007368016167084) (lf 2097340) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 954870333050617872)) (node (node (lf 1310868) (lf 1135001672419213352) (lf 1310868) (lf 1310868)) (node (lf 62127843418129) (lf 1099008066416705644) (lf 62127843418129) (lf 62127843418129)) (lf 8523849851) (lf 1080971125838446656)) (node (node (lf 11611234443) (lf 9298113870836938735660) (lf 11611234443) (lf 11611234443)) (node (lf 1007643) (lf 7674584203072756809742) (lf 1007643) (lf 1007643)) (lf 9482770506746634698944) (lf 7084324422609508073488)) (node (node (lf 140750441906336) (lf 9298167925027583557696) (lf 140750441906336) (lf 140750441906336)) (node (lf 7047258149) (lf 1062963872007028816) (lf 7047258149) (lf 7047258149)) (lf 3408207) (lf 131948911853596)))) (node (node (node (node (lf 2483134469) (lf 138546787024924) (lf 2483134469) (lf 2483134469)) (node (lf 8412670172896167502018) (lf 9372026963314640552008) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282160193960349040712) (lf 17181212708) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3514795)) (node (node (lf 1171471) (lf 1008893184392462366) (lf 1171471) (lf 1171471)) (node (lf 114912724033677) (lf 14966620196) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144046262788374734) (lf 134153036005432) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 107212987334686)) (node (node (lf 10551960982613777399830) (lf 1080980466318344232) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 123709085556881) (lf 78074720927756) (lf 123709085556881) (lf 123709085556881)) (lf 141304224719037) (lf 1135020368882270286)) (node (node (lf 1062944631225090188) (lf 927853678659469364) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8389402717) (lf 129752305074196) (lf 8389402717) (lf 8389402717)) (lf 3490077) (lf 8855301925681393827856))) (node (node (node (lf 1006706695) (lf 1144024264971190300) (lf 1006706695) (lf 1006706695)) (node (lf 99135754527527676485877828) (lf 9372081008709192351820) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040943787) (lf 107763548586026) (lf 16040943787) (lf 16040943787)) (lf 3449251)) (node (node (lf 44531361882121) (lf 8855337962174994251806) (lf 44531361882121) (lf 44531361882121)) (node (lf 100949364644900102929465414) (lf 14161576004) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9445818464107210014928) (lf 140750643232836) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 138551552344104)) (node (node (lf 15101075617) (lf 1135001672419278892) (lf 15101075617) (lf 15101075617)) (node (lf 102762974726248130400632900) (lf 7231889365801174908940) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 14093884496544902398014) (lf 79168327090192)) (node (node (lf 171528109367348) (lf 1135030259721961524) (lf 171528109367348) (lf 171528109367348)) (node (lf 794719) (lf 90170691403812) (lf 794719) (lf 794719)) (lf 3391797) (lf 8265096187314162008080))) (node (node (node (lf 11476770955) (lf 1080987063388209180) (lf 11476770955) (lf 11476770955)) (node (lf 1044945627757707400) (lf 9298240000213807661152) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307900154029) (lf 13959299128) (lf 130307900154029) (lf 130307900154029)) (lf 3539327)) (node (node (lf 936836693155217544) (lf 9371954882630858309662) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 44535523155985) (lf 17181696056) (lf 44535523155985) (lf 44535523155985)) (node (lf 16443547861) (lf 1153051260938453072) (lf 16443547861) (lf 16443547861)) (lf 123158389325876)) (node (node (lf 31338833158153) (lf 7822338316140471222316) (lf 31338833158153) (lf 31338833158153)) (node (lf 581655) (lf 1062952875548573708) (lf 581655) (lf 581655)) (lf 141304358904001) (lf 7822131135164449013776)) (node (node (lf 1581121) (lf 9298077853035035983936) (lf 1581121) (lf 1581121)) (node (lf 141302345375905) (lf 17181179960) (lf 141302345375905) (lf 141302345375905)) (lf 3293509) (lf 954849988058529820))) (node (node (node (lf 81000834017453136398098442) (lf 1144001175226744862) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 59928820162629) (lf 14161182740) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007367613317292) (lf 17181474884) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 1144021517400522768)) (node (node (lf 1269787) (lf 123151745187880) (lf 1269787) (lf 1269787)) (node (lf 62128917192721) (lf 140753864745076) (lf 62128917192721) (lf 62128917192721)) (lf 2072827) (lf 918844288233209928)) (node (node (lf 15771984011) (lf 9371954890327439704108) (lf 15771984011) (lf 15771984011)) (node (lf 1810635) (lf 936826793187803150) (lf 1810635) (lf 1810635)) (lf 3326211) (lf 8264916043329066860560)) (node (node (lf 1614019) (lf 9372081002112122585152) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1071986464424575084) (lf 7852564549) (lf 7852564549)) (lf 3178833) (lf 864785690750451740)))) (node (node (node (node (lf 4630814725) (lf 927847081589604380) (lf 4630814725) (lf 4630814725)) (node (lf 8412670172895966150788) (lf 8855365009061525962828) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241481) (lf 1062939679261130788) (lf 15638241481) (lf 15638241481)) (lf 3309923)) (node (node (lf 9731956875) (lf 7379562407478526738462) (lf 9731956875) (lf 9731956875)) (node (lf 130306960629957) (lf 1062972118612672548) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856913489) (lf 129749620342840) (lf 62129856913489) (lf 62129856913489)) (lf 927848736225869854)) (node (node (lf 999887088878043278) (lf 1135030259721961512) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 132505178546321) (lf 10738565132) (lf 132505178546321) (lf 132505178546321)) (lf 139104664527037) (lf 1144030866671910996)) (node (node (lf 1958059) (lf 1135019264605519924) (lf 1958059) (lf 1958059)) (node (lf 6241820701) (lf 936830091722686484) (lf 6241820701) (lf 6241820701)) (lf 3473695) (lf 7822320286348798918672))) (node (node (node (lf 9740205152082650513412) (lf 1080976068271767580) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 99135754527527676485861384) (lf 9371900865823608832078) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 68727060930661) (lf 17181261866) (lf 68727060930661) (lf 68727060930661)) (lf 3391869)) (node (node (lf 1225023080250834952) (lf 8265060166213724373022) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 100949364644899552838074382) (lf 15571083368) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1153054011731804368) (lf 140751448539216) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 900827139401121836)) (node (node (lf 352291) (lf 7600923344060025405484) (lf 352291) (lf 352291)) (node (lf 134705007206549) (lf 107761535320076) (lf 134705007206549) (lf 134705007206549)) (lf 141304358985967) (lf 927820693310242832)) (node (node (lf 12684976283) (lf 1144052852273938484) (lf 12684976283) (lf 12684976283)) (node (lf 1843423) (lf 1310776) (lf 1843423) (lf 1843423)) (lf 3178809) (lf 8855446040869469945872))) (node (node (node (lf 13624500363) (lf 1144046255204073500) (lf 13624500363) (lf 13624500363)) (node (lf 5302231115) (lf 14161084424) (lf 5302231115) (lf 5302231115)) (node (lf 139104396091597) (lf 2097208) (lf 139104396091597) (lf 139104396091597)) (lf 107212047712272)) (node (node (lf 46731190509573) (lf 94561490010152) (lf 46731190509573) (lf 46731190509573)) (node (lf 62128917192783) (lf 17181696188) (lf 62128917192783) (lf 62128917192783)) (lf 8523800679) (lf 139651063988276)) (node (node (lf 1333096278779002888) (lf 9371864818334892130348) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 6510288981) (lf 7674728317161321299980) (lf 6510288981) (lf 6510288981)) (lf 17249050817) (lf 9371657637358869921808)) (node (node (lf 21475369022) (lf 8855365002464456196160) (lf 21475369022) (lf 21475369022)) (node (lf 1153045214564843680) (lf 129754989854828) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3424585) (lf 94560953106460))) (node (node (node (lf 112709673787531) (lf 7527046288075924013086) (lf 112709673787531) (lf 112709673787531)) (node (lf 100344827939109294114947140) (lf 10738098232) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438324303) (lf 17181573200) (lf 69826438324303) (lf 69826438324303)) (lf 107215269134364)) (node (node (lf 10671579275) (lf 1008911876090232872) (lf 10671579275) (lf 10671579275)) (node (lf 132505178595533) (lf 140748226887688) (lf 132505178595533) (lf 132505178595533)) (lf 2072701) (lf 1135017070347386952)) (node (node (lf 59926403964941) (lf 900825483422728244) (lf 59926403964941) (lf 59926403964941)) (node (lf 2056415) (lf 738678309751390228) (lf 2056415) (lf 2056415)) (lf 3178765) (lf 864770297587728400)) (node (node (lf 46734412161093) (lf 8855355999663247949896) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 140753864228980) (lf 15638241477) (lf 15638241477)) (lf 3473749) (lf 954857684640038940))))) (node (node (node (node (node (lf 90117) (lf 105557411659804) (lf 90117) (lf 90117)) (node (lf 125907840344261) (lf 8265096218100487585864) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 1153014974101405732) (lf 16443547845) (lf 16443547845)) (lf 3391835)) (node (node (lf 112711552835717) (lf 9297933719155262193694) (lf 112711552835717) (lf 112711552835717)) (node (lf 100344827939109294114897932) (lf 14966587454) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203907735759) (lf 134156257230956) (lf 140203907735759) (lf 140203907735759)) (lf 123158389325852)) (node (node (lf 1279072873654468628) (lf 954875276826345512) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 132506252353743) (lf 103363220275208) (lf 132506252353743) (lf 132506252353743)) (lf 14020088513050675347548) (lf 954875284275494988)) (node (node (lf 130304812884139) (lf 1080969471201902644) (lf 130304812884139) (lf 130304812884139)) (node (lf 2056395) (lf 90169885884436) (lf 2056395) (lf 2056395)) (lf 3457297) (lf 1134986279256490000))) (node (node (node (lf 10000375941) (lf 1144019866924613660) (lf 10000375941) (lf 10000375941)) (node (lf 113263121064130) (lf 9298113888429124780108) (lf 113263121064130) (lf 113263121064130)) (node (lf 7315742763) (lf 1098981674178215972) (lf 7315742763) (lf 7315742763)) (lf 3375473)) (node (node (lf 13892706443) (lf 8855301933377975222302) (lf 13892706443) (lf 13892706443)) (node (lf 8117504253868195217548) (lf 140752455024682) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657386792527921232) (lf 140751447654456) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 1144021518340046878)) (node (node (lf 12953329823) (lf 864785690750517292) (lf 12953329823) (lf 12953329823)) (node (lf 8855446076609906933904) (lf 90169349013516) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 9445872513899808129212) (lf 1144037463741677664)) (node (node (lf 64325255864357) (lf 1135020364117164084) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101305037) (lf 8707800032884510294036) (lf 15101305037) (lf 15101305037)) (lf 3424553) (lf 8265060158517142978576))) (node (node (node (lf 13490069641) (lf 1080977167783411740) (lf 13490069641) (lf 13490069641)) (node (lf 128106595147913) (lf 9372081009808703979598) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 1062952877561839658) (lf 68726792233005) (lf 68726792233005)) (lf 3539325)) (node (node (lf 114909770817679) (lf 8265069173412979130398) (lf 114909770817679) (lf 114909770817679)) (node (lf 8781650092566125297806) (lf 14160478264) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 64329148440629) (lf 140751447654462) (lf 64329148440629) (lf 64329148440629)) (lf 1008913530458210348)) (node (node (lf 88255274414891845003001860) (lf 9371810775139363586092) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1098995421161226388) (lf 103363488710668) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17249067261) (lf 1143993478645252112)) (node (node (lf 12953559213) (lf 8855337980866691924032) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738600517712) (lf 15839002732) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408193) (lf 86864103194652))) (node (node (node (lf 15944059559941) (lf 900806791724859422) (lf 15944059559941) (lf 15944059559941)) (node (lf 15772262603) (lf 103363488931852) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 15839232108) (lf 130307497500845) (lf 130307497500845)) (lf 878307490117713936)) (node (node (lf 2080563207) (lf 954857684640038952) (lf 2080563207) (lf 2080563207)) (node (lf 44535388905489) (lf 1071979320820219984) (lf 44535388905489) (lf 44535388905489)) (lf 1999080) (lf 927848738507571264)) (node (node (lf 1342130966025822242) (lf 9371873825534146887724) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 761883) (lf 1153052355886694412) (lf 761883) (lf 761883)) (lf 17248952513) (lf 1134986279256391696)) (node (node (lf 17181450428) (lf 9298113881832055013440) (lf 17181450428) (lf 17181450428)) (node (lf 15705342146) (lf 1062957274937262148) (lf 15705342146) (lf 15705342146)) (lf 3457357) (lf 113254932480028)))) (node (node (node (node (lf 1597579) (lf 116553870114844) (lf 1597579) (lf 1597579)) (node (lf 125907571875973) (lf 8855446071655795523656) (lf 125907571875973) (lf 125907571875973)) (node (lf 1908841) (lf 129753378816036) (lf 1908841) (lf 1908841)) (lf 3440993)) (node (node (lf 918828891648401546) (lf 918821190502875166) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 112713566560397) (lf 127558315409512) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718443) (lf 114361826410552) (lf 17114718443) (lf 17114718443)) (lf 107212987236382)) (node (node (lf 1302559) (lf 1080977167783411752) (lf 1302559) (lf 1302559)) (node (lf 132505178579145) (lf 1044938476770623496) (lf 132505178579145) (lf 132505178579145)) (lf 139105067245757) (lf 954876383787122766)) (node (node (lf 130304812884109) (lf 1008916274136809524) (lf 130304812884109) (lf 130304812884109)) (node (lf 1810525) (lf 93468420816916) (lf 1810525) (lf 1810525)) (lf 3391773) (lf 7600923328666862616592))) (node (node (node (lf 13221666949) (lf 1008916274136809500) (lf 13221666949) (lf 13221666949)) (node (lf 44535120437257) (lf 9371954907919625748556) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 1153055656032239652) (lf 15906726059) (lf 15906726059)) (lf 3482023)) (node (node (lf 9346855575561) (lf 7600959365160463040542) (lf 9346855575561) (lf 9346855575561)) (node (lf 8707854109071898083468) (lf 1540179) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057856721) (lf 17181409342) (lf 132507057856721) (lf 132507057856721)) (lf 116561319460904)) (node (node (lf 123708011454623) (lf 954857684640104492) (lf 123708011454623) (lf 123708011454623)) (node (lf 1728707) (lf 93467883945996) (lf 1728707) (lf 1728707)) (lf 69827243663423) (lf 711647907975233552)) (node (node (lf 1387172460663054356) (lf 1135023662652096564) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 16980353229) (lf 11007164452) (lf 16980353229) (lf 16980353229)) (lf 3244331) (lf 7822347307946563190800))) (node (node (node (lf 5033271307) (lf 1080980466318344220) (lf 5033271307) (lf 5033271307)) (node (lf 128107132035209) (lf 9298239993616737894484) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057873069) (lf 1540152) (lf 132507057873069) (lf 132507057873069)) (lf 3441023)) (node (node (lf 114909770817673) (lf 9371900839435329765406) (lf 114909770817673) (lf 114909770817673)) (node (lf 44535523156041) (lf 134154579509304) (lf 44535523156041) (lf 44535523156041)) (node (lf 64328208916533) (lf 1153052359644790852) (lf 64328208916533) (lf 64328208916533)) (lf 107215269134388)) (node (node (lf 125355869642884) (lf 9298059827641410191404) (lf 125355869642884) (lf 125355869642884)) (node (lf 729111) (lf 882808890453426188) (lf 729111) (lf 729111)) (lf 17249067233) (lf 7084261372214724771856)) (node (node (lf 138551351550124) (lf 7822338327135587500096) (lf 138551351550124) (lf 138551351550124)) (node (lf 1585320401457315920) (lf 10737926200) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522881) (lf 900806791724777500))) (node (node (node (lf 42334217805837) (lf 1008893184392364062) (lf 42334217805837) (lf 42334217805837)) (node (lf 15772246155) (lf 1004392886386851854) (lf 15772246155) (lf 15772246155)) (node (lf 8855504637150434525356) (lf 13959299134) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1008913528579162128)) (node (node (lf 1212552) (lf 1144008871808172072) (lf 1212552) (lf 1212552)) (node (lf 62128917192777) (lf 140753327874156) (lf 62128917192777) (lf 62128917192777)) (lf 8389615723) (lf 1135012667535654947)) (node (node (lf 15772000427) (lf 9371900847131911159852) (lf 15772000427) (lf 15772000427)) (node (lf 104576584825608356753915930) (lf 12617629710) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3227907) (lf 7379472327789397770256)) (node (node (lf 1597507) (lf 9371954901322555981888) (lf 1597507) (lf 1597507)) (node (lf 7852630117) (lf 140751448309840) (lf 7852630117) (lf 7852630117)) (lf 3457359) (lf 138546786926620)))) (node (node (node (node (lf 4630618117) (lf 139646432870428) (lf 4630618117) (lf 4630618117)) (node (lf 7822338331541218279556) (lf 9372081006510169096264) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108807456308923179341512744) (lf 103365099323428) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3539297)) (node (node (lf 43432789811215) (lf 1080950779504132126) (lf 43432789811215) (lf 43432789811215)) (node (lf 130306960662733) (lf 122606552809508) (lf 130306960662733) (lf 130306960662733)) (node (lf 1974385) (lf 17181409336) (lf 1974385) (lf 1974385)) (lf 878307491057238046)) (node (node (lf 10551960982613777399822) (lf 1135023662652096552) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 132505178579089) (lf 8707502790911056789516) (lf 132505178579089) (lf 132505178579089)) (lf 141304224653533) (lf 1144027568137027662)) (node (node (lf 1062952877763674252) (lf 954875276826345524) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6510321693) (lf 17181081620) (lf 6510321693) (lf 6510321693)) (lf 3522845) (lf 9298023783451228373008))) (node (node (node (lf 1122313) (lf 927853678659469340) (lf 1122313) (lf 1122313)) (node (lf 99135164195684672269221896) (lf 8265096221399022469198) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15772246187) (lf 114360618450986) (lf 15772246187) (lf 15772246187)) (lf 3187075)) (node (node (lf 10035389073414974177288) (lf 9371846796239801221150) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 100948774286038799349235726) (lf 14966882372) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1153054011731837160) (lf 1044949475376562256) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 139651063988264)) (node (node (lf 123708011454609) (lf 1144008871808237612) (lf 123708011454609) (lf 123708011454609)) (node (lf 102762089264516544363790356) (lf 1153014972490792972) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 14093884496544365527102) (lf 864770297587531792)) (node (node (lf 1548459) (lf 1144037459110920244) (lf 1548459) (lf 1548459)) (node (lf 778319) (lf 1098968479770247204) (lf 778319) (lf 778319)) (lf 3424565) (lf 8855391997673941401616))) (node (node (node (lf 13624254603) (lf 1135030259721961500) (lf 13624254603) (lf 13624254603)) (node (lf 1044949476249747592) (lf 9372026976508780085344) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104396091621) (lf 15838576696) (lf 139104396091621) (lf 139104396091621)) (lf 139651063988259)) (node (node (lf 1220629) (lf 9298239963929923944478) (lf 1220629) (lf 1220629)) (node (lf 53331750412361) (lf 116012436914256) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104664461525) (lf 1153052360450097232) (lf 139104664461525) (lf 139104664461525)) (lf 131954482479156)) (node (node (lf 57728185999397) (lf 8265060173910305767468) (lf 57728185999397) (lf 57728185999397)) (node (lf 974871) (lf 1098981672567603212) (lf 974871) (lf 974871)) (lf 141304358772929) (lf 8264852992934283558928)) (node (node (lf 175926223028280) (lf 9371864829330008408128) (lf 175926223028280) (lf 175926223028280)) (node (lf 1153045214564942032) (lf 12617777214) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3342661) (lf 1080950779503951900))) (node (node (node (lf 81000834017453136196747268) (lf 774706000816341022) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 44535388872717) (lf 140751649538068) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 127557308317776) (lf 1957999) (lf 1957999)) (lf 107212987154460)) (node (node (lf 2080612379) (lf 138546787024936) (lf 2080612379) (lf 2080612379)) (node (lf 101553901283135817486237712) (lf 76974940848136) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 17114816747) (lf 927851487487967304)) (node (node (lf 1417261) (lf 9298239971626505338924) (lf 1417261) (lf 1417261)) (node (lf 2056413) (lf 8707800029585975410702) (lf 2056413) (lf 2056413)) (lf 3350935) (lf 8855211853688846254096)) (node (node (lf 1630403) (lf 7600977402648716738632) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 1099008062188847212) (lf 6778560549) (lf 6778560549)) (lf 3375445) (lf 900814488306286620)))) (node (node (node (node (lf 9463472261) (lf 954868679756480540) (lf 9463472261) (lf 9463472261)) (node (lf 1630279) (lf 9298086866831360507980) (lf 1630279) (lf 1630279)) (node (lf 16175145161) (lf 140748494667812) (lf 16175145161) (lf 16175145161)) (lf 3342691)) (node (node (lf 10671497359) (lf 7527136360068471586846) (lf 10671497359) (lf 10671497359)) (node (lf 121509793800333) (lf 140751649669156) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722695761) (lf 17180377144) (lf 62129722695761) (lf 62129722695761)) (lf 954870333990141982)) (node (node (lf 122056529404058) (lf 1144037459110920232) (lf 122056529404058) (lf 122056529404058)) (node (lf 132506252353681) (lf 103364831576076) (lf 132506252353681) (lf 132506252353681)) (lf 139104664395965) (lf 1080987068958376032)) (node (node (lf 16040419471) (lf 1144026463994478644) (lf 16040419471) (lf 16040419471)) (node (lf 8389369933) (lf 140747420925972) (lf 8389369933) (lf 8389369933)) (lf 3490079) (lf 9298059812248247402512))) (node (node (node (lf 9740205152083120300038) (lf 1135019264605519900) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 128106595147973) (lf 8855446074954330406990) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930637) (lf 93462649569322) (lf 68727060930637) (lf 68727060930637)) (lf 3416479)) (node (node (lf 79724190736521) (lf 8855355976573503766558) (lf 79724190736521) (lf 79724190736521)) (node (lf 114912858267791) (lf 15973736558) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153054011597586640) (lf 140753059151976) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 918841537910636588)) (node (node (lf 1351717) (lf 7822284272944942678060) (lf 1351717) (lf 1351717)) (node (lf 134704470204565) (lf 114358605185036) (lf 134704470204565) (lf 134704470204565)) (lf 1153061709118554334) (lf 954842291477118992)) (node (node (lf 16845873323) (lf 7527172407557188288576) (lf 16845873323) (lf 16845873323)) (node (lf 1827023) (lf 1540256) (lf 1827023) (lf 1827023)) (lf 3211583) (lf 9298167898639304491024))) (node (node (node (lf 7453250302387237781643) (lf 1144052852273938460) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7181295691) (lf 14966390792) (lf 7181295691) (lf 7181295691)) (node (lf 139104396091565) (lf 1540158) (lf 139104396091565) (lf 139104396091565)) (lf 878296495001272336)) (node (node (lf 46732801187861) (lf 864785690750451752) (lf 46732801187861) (lf 46732801187861)) (node (lf 53331750412305) (lf 116012436029502) (lf 53331750412305) (lf 53331750412305)) (lf 17248985321) (lf 900827140743299136)) (node (node (lf 1333122668064743460) (lf 7822347323339725979692) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 5973385289) (lf 1153029266142167052) (lf 5973385289) (lf 5973385289)) (lf 141304224686305) (lf 774698303698042896)) (node (node (lf 175926223028280) (lf 9298086860234290741312) (lf 175926223028280) (lf 175926223028280)) (node (lf 106994141370981130044981282) (lf 134153036365940) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162443) (lf 3489988636))) (node (node (node (lf 112711552835723) (lf 7600833264370896437278) (lf 112711552835723) (lf 112711552835723)) (node (lf 100344237589254090412032012) (lf 14161281080) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826438291535) (lf 129757942218856) (lf 69826438291535) (lf 69826438291535)) (lf 109964249595932)) (node (node (lf 1302683) (lf 1080969471201902632) (lf 1302683) (lf 1302683)) (node (lf 114912858316945) (lf 846766899026231304) (lf 114912858316945) (lf 114912858316945)) (lf 14020088513050675347548) (lf 1144024269602144328)) (node (node (lf 59926403915789) (lf 918839882200645684) (lf 59926403915789) (lf 59926403915789)) (node (lf 1826971) (lf 10738630676) (lf 1826971) (lf 1826971)) (lf 3244301) (lf 927820693310439440)) (node (node (lf 97926681079912863791333380) (lf 9371864833728054919240) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 93469494558756) (lf 15638241445) (lf 15638241445)) (lf 3490133) (lf 1008900880973791260))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 109955995041820) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 112713432342661) (lf 8855392028460266979400) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547813) (lf 11006312484) (lf 16443547813) (lf 16443547813)) (lf 3318163)) (node (node (lf 774698310208405636) (lf 9371720695450234617886) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130306155323595) (lf 114359947386960) (lf 130306155323595) (lf 130306155323595)) (node (lf 17114734831) (lf 17181802604) (lf 17114734831) (lf 17114734831)) (lf 131954482479132)) (node (node (lf 1279072873654468620) (lf 1144026463994478632) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 123709085573265) (lf 74770951897096) (lf 123709085573265) (lf 123709085573265)) (lf 1711436585663037532) (lf 1080976073842098252)) (node (node (lf 103915460010125) (lf 1135012667535654964) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663131) (lf 846766899831537684) (lf 1663131) (lf 1663131)) (lf 3490065) (lf 1143993478645448720))) (node (node (node (lf 11074117765) (lf 918844280247222300) (lf 11074117765) (lf 11074117765)) (node (lf 1646665) (lf 9371900864724097204300) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 140750106165284) (lf 16040960235) (lf 16040960235)) (lf 3408241)) (node (node (lf 13892837519) (lf 9298023791147809767454) (lf 13892837519) (lf 13892837519)) (node (lf 8707800064226900869260) (lf 679992) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141303419363565) (lf 140753326932024) (lf 141303419363565) (lf 141303419363565)) (lf 107213926793256)) (node (node (lf 15100813471) (lf 900814488306352172) (lf 15100813471) (lf 15100813471)) (node (lf 8855446076609772716176) (lf 738667308461096972) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 9335178535360133824700) (lf 1135039060579942512)) (node (node (lf 64325255864341) (lf 1144027563506122804) (lf 64325255864341) (lf 64325255864341)) (node (lf 16980386013) (lf 9002947938064399990804) (lf 16980386013) (lf 16980386013)) (lf 3506473) (lf 8855355968876922372112))) (node (node (node (lf 109960827576452) (lf 1135020364117164060) (lf 109960827576452) (lf 109960827576452)) (node (lf 128107132035269) (lf 8855446078252865290324) (lf 128107132035269) (lf 128107132035269)) (node (lf 110016382146554406048989228) (lf 1153029268155433002) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3359103)) (node (node (lf 88520417976457) (lf 8265096195010743402526) (lf 88520417976457) (lf 88520417976457)) (node (lf 8781650092566125265038) (lf 14965784632) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727329300565) (lf 8707800059272789360708) (lf 68727329300565) (lf 68727329300565)) (lf 1080971124496269356)) (node (node (lf 125905692565637) (lf 7527172396562072010796) (lf 125905692565637) (lf 125905692565637)) (node (lf 729171) (lf 76969975152652) (lf 729171) (lf 729171)) (lf 141304359002353) (lf 711647908646338576)) (node (node (lf 16980123837) (lf 9298059838636526469184) (lf 16980123837) (lf 16980123837)) (node (lf 12986944728738600517712) (lf 16375873652) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440961) (lf 774706000279355420))) (node (node (node (lf 24740957921293) (lf 918821190502776862) (lf 24740957921293) (lf 24740957921293)) (node (lf 13758980235) (lf 1004417075508805644) (lf 13758980235) (lf 13758980235)) (node (lf 139104127393965) (lf 15973449838) (lf 139104127393965) (lf 139104127393965)) (lf 900827137522073616)) (node (node (lf 10805747849) (lf 1008900880973791272) (lf 10805747849) (lf 10805747849)) (node (lf 62128917192781) (lf 140752455336016) (lf 62128917192781) (lf 62128917192781)) (lf 2097384) (lf 954870336271843392)) (node (node (lf 10994736873683535806474) (lf 8265096202707324796972) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1007691) (lf 87970460139534) (lf 1007691) (lf 1007691)) (lf 17248821441) (lf 1143993478645350416)) (node (node (lf 140750441906336) (lf 9371900858127027437632) (lf 140750441906336) (lf 140750441906336)) (node (lf 7315726437) (lf 140750643003460) (lf 7315726437) (lf 7315726437)) (lf 3490125) (lf 116553870016540)))) (node (node (node (node (lf 13020250244) (lf 123151745187868) (lf 13020250244) (lf 13020250244)) (node (lf 125908377247941) (lf 9298167929425630068808) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454243881) (lf 130852890460196) (lf 62129454243881) (lf 62129454243881)) (lf 3473761)) (node (node (lf 918828891447050372) (lf 927828389891833886) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130305886871693) (lf 134155385176180) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943823) (lf 127555966140472) (lf 16040943823) (lf 16040943823)) (lf 878296495940796446)) (node (node (lf 34636696838159) (lf 1144027563506122792) (lf 34636696838159) (lf 34636696838159)) (node (lf 114912724066449) (lf 140750105935880) (lf 114912724066449) (lf 114912724066449)) (lf 141304224719085) (lf 1008919579315667022)) (node (node (lf 846771849111306380) (lf 1135017065582231604) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510321749) (lf 9932570644) (lf 6510321749) (lf 6510321749)) (lf 3440925) (lf 7822284257551779889168))) (node (node (node (lf 13221798021) (lf 1080973869248479260) (lf 13221798021) (lf 13221798021)) (node (lf 57729259970569) (lf 9298239989218691383372) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846282987) (lf 11408965674) (lf 16846282987) (lf 16846282987)) (lf 3506545)) (node (node (lf 44531361898509) (lf 7822320294045380313118) (lf 44531361898509) (lf 44531361898509)) (node (lf 61028331806795) (lf 1728700) (lf 61028331806795) (lf 61028331806795)) (node (lf 141303419347153) (lf 936856487249707076) (lf 141303419347153) (lf 141303419347153)) (lf 123158389325864)) (node (node (lf 12953329809) (lf 1008900880973856812) (lf 12953329809) (lf 12953329809)) (node (lf 1744981) (lf 765688906225369100) (lf 1744981) (lf 1744981)) (lf 69826975227967) (lf 79167521783824)) (node (node (lf 1387172460461588500) (lf 1144030862041055284) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1135030266232471756) (lf 90170691354660) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3326251) (lf 8265069165716397735952))) (node (node (node (lf 9597722763) (lf 1135023662652096540) (lf 9597722763) (lf 9597722763)) (node (lf 1044949476249747652) (lf 9372026969911710318676) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127639757) (lf 507960) (lf 139104127639757) (lf 139104127639757)) (lf 3473791)) (node (node (lf 936828446616682632) (lf 8855446048566051340318) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 53331750412365) (lf 134155384815672) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980549861) (lf 8781713142954398154832) (lf 16980549861) (lf 16980549861)) (lf 113262784528436)) (node (node (lf 15302172804) (lf 9371846803936382615596) (lf 15302172804) (lf 15302172804)) (node (lf 778263) (lf 936852085981970444) (lf 778263) (lf 778263)) (lf 17249067201) (lf 7526983229984559317008)) (node (node (lf 69823350956063) (lf 8265060184905422045248) (lf 69823350956063) (lf 69823350956063)) (node (lf 141302345474257) (lf 114359947362360) (lf 141302345474257) (lf 141302345474257)) (lf 3547567) (lf 918821190502694940))) (node (node (node (lf 81000833945388945089052676) (lf 1080950779504033822) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8634004080183119200394) (lf 1071979316391034894) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9298240007368015970476) (lf 2097214) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 1080971122617221136)) (node (node (lf 1310856) (lf 105557411659816) (lf 1310856) (lf 1310856)) (node (lf 53331750363153) (lf 140753462091886) (lf 53331750363153) (lf 53331750363153)) (lf 17114833147) (lf 1135012667535679552)) (node (node (lf 1400971) (lf 8855446056262632734764) (lf 1400971) (lf 1400971)) (node (lf 1827037) (lf 114358739402766) (lf 1827037) (lf 1827037)) (lf 3252619) (lf 7527046280379342618640)) (node (node (lf 565315) (lf 9298239982621621616704) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 1062977066146562152) (lf 7315693637) (lf 7315693637)) (lf 3490127) (lf 139646432772124)))) (node (node (node (node (lf 2483200005) (lf 900825483422728220) (lf 2483200005) (lf 2483200005)) (node (lf 8412634141899923931268) (lf 7822347340931912024140) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175145189) (lf 90164114685988) (lf 16175145189) (lf 16175145189)) (lf 3162467)) (node (node (lf 43432789794823) (lf 1134993975837884446) (lf 43432789794823) (lf 43432789794823)) (node (lf 121510062301325) (lf 122608164306980) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856946281) (lf 107756703432760) (lf 62129856946281) (lf 62129856946281)) (lf 900827138461597726)) (node (node (lf 10551960982613777367054) (lf 1144030862041055272) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 132506252353737) (lf 1152999579327774732) (lf 132506252353737) (lf 132506252353737)) (lf 141304224653501) (lf 1008922877850550356)) (node (node (lf 1062952877763625100) (lf 1008918473160097844) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6241820749) (lf 103364025581588) (lf 6241820749) (lf 6241820749)) (lf 3359007) (lf 9371810759746200797200))) (node (node (node (lf 22541129293829) (lf 954875276826345500) (lf 22541129293829) (lf 22541129293829)) (node (lf 99135754491495030974873608) (lf 8855392031758801862734) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 9224444023324234301610) (lf 129753781469226) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3219847)) (node (node (lf 1225023080250851340) (lf 7600977379558972555294) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 100949364644900102929465358) (lf 14161674320) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1085498367919587536) (lf 1062963873886077008) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 107213926858796)) (node (node (lf 1008911880453079184) (lf 7379562415175108132908) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 102762974726248130400632852) (lf 9395699724) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 14093884494345342271550) (lf 900799095143366672)) (node (node (lf 1548443) (lf 1135039055815114804) (lf 1548443) (lf 1548443)) (node (lf 1040479) (lf 140748495519780) (lf 1040479) (lf 1040479)) (lf 3506485) (lf 9298113855443775946768))) (node (node (node (lf 10403045515) (lf 1144037459110920220) (lf 10403045515) (lf 10403045515)) (node (lf 1044949476249731208) (lf 9372081019704308629600) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132507057823949) (lf 15972810808) (lf 132507057823949) (lf 132507057823949)) (lf 107212047613968)) (node (node (lf 46731190509587) (lf 9372026940224896368670) (lf 46731190509587) (lf 46731190509587)) (node (lf 62127843434569) (lf 122609506680912) (lf 62127843434569) (lf 62127843434569)) (node (lf 138554908639444) (lf 1153055658985029712) (lf 138554908639444) (lf 138554908639444)) (lf 139646432870435)) (node (node (lf 57727112224777) (lf 8855355984270085161004) (lf 57727112224777) (lf 57727112224777)) (node (lf 103367511432038938879508502) (lf 140750105968652) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17249050865) (lf 8855148803294062952464)) (node (node (lf 175926223028280) (lf 7822347334334842257472) (lf 175926223028280) (lf 175926223028280)) (node (lf 1013431976714698912) (lf 107764757299268) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3375433) (lf 1134993975837704220))) (node (node (node (lf 81000834017453136398098436) (lf 7084324430306089467934) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 59928820162573) (lf 122606553661476) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856897103) (lf 129756331606096) (lf 62129856897103) (lf 62129856897103)) (lf 13086556188)) (node (node (lf 1946378259) (lf 139646432870440) (lf 1946378259) (lf 1946378259)) (node (lf 114912858317001) (lf 78074452492296) (lf 114912858317001) (lf 114912858317001)) (lf 2089211) (lf 954873085252239432)) (node (node (lf 24741897609229) (lf 9372026947921477763116) (lf 24741897609229) (lf 24741897609229)) (node (lf 1810587) (lf 8781587005880947834894) (lf 1810587) (lf 1810587)) (lf 3514795) (lf 9297933711458680799248)) (node (node (lf 1663171) (lf 7822338331533634011208) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 140753327358060) (lf 15906709733) (lf 15906709733)) (lf 3391829) (lf 918828887084204060)))) (node (node (node (node (lf 10000343173) (lf 1008911876090232860) (lf 10000343173) (lf 10000343173)) (node (lf 5302198343) (lf 9371873843126332932172) (lf 5302198343) (lf 5302198343)) (node (lf 131957033566408) (lf 936852087592583204) (lf 131957033566408) (lf 131957033566408)) (lf 3178857)) (node (node (lf 113810124972175) (lf 7600923336363444011038) (lf 113810124972175) (lf 113810124972175)) (node (lf 130305886822541) (lf 140752454975524) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488510992464) (lf 140750642249784) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 1008913529518686238)) (node (node (lf 122056529404046) (lf 1135039055815114792) (lf 122056529404046) (lf 122056529404046)) (node (lf 8855446076609906966728) (lf 936836692819181580) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 9445872513900345131228) (lf 1135030264486920288)) (node (node (lf 1958031) (lf 954876376337989684) (lf 1958031) (lf 1958031)) (node (lf 6241755165) (lf 1044938477575929876) (lf 6241755165) (lf 6241755165)) (lf 3522847) (lf 9371846788543219826704))) (node (node (node (lf 9740205152083120300036) (lf 1144026463994478620) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 110514274869385) (lf 9298167932724164952142) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930605) (lf 1062942977796014122) (lf 68727060930605) (lf 68727060930605)) (lf 3441021)) (node (node (lf 88520417992845) (lf 9298077834343338311710) (lf 88520417992845) (lf 88520417992845)) (node (lf 131405532684431) (lf 16376291444) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007157) (lf 1099008064067895404) (lf 2007157) (lf 2007157)) (lf 927848737165393964)) (node (node (lf 29140078370853) (lf 8265006130714777223212) (lf 29140078370853) (lf 29140078370853)) (node (lf 1098999269653364932) (lf 129751768203276) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140754603163870) (lf 1008885487810871312)) (node (node (lf 1400987) (lf 7600959383852160712768) (lf 1400987) (lf 1400987)) (node (lf 2089183) (lf 1310782) (lf 2089183) (lf 2089183)) (lf 3244351) (lf 9371954874934276915216))) (node (node (node (lf 1155085) (lf 774706000279437342) (lf 1155085) (lf 1155085)) (node (lf 5302214667) (lf 122604673761288) (lf 5302214667) (lf 5302214667)) (node (lf 132507057627309) (lf 13154877508) (lf 132507057627309) (lf 132507057627309)) (lf 79168327147536)) (node (node (lf 14295408773) (lf 900814488306286632) (lf 14295408773) (lf 14295408773)) (node (lf 62127843434513) (lf 122609505796158) (lf 62127843434513) (lf 62127843434513)) (lf 17181868264) (lf 918839882200645667)) (node (node (lf 1333122667058069512) (lf 8265069181109560524844) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 6510288969) (lf 8707800028486463782924) (lf 6510288969) (lf 6510288969)) (lf 141304224686273) (lf 954842291477217296)) (node (node (lf 21475369016) (lf 9371873836529263165504) (lf 21475369016) (lf 21475369016)) (node (lf 1925349) (lf 17181409440) (lf 1925349) (lf 1925349)) (lf 3375437) (lf 105557411561500))) (node (node (node (lf 95117487743109) (lf 7822194193255813709854) (lf 95117487743109) (lf 95117487743109)) (node (lf 100344827885064449117683724) (lf 14966587448) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140203907735787) (lf 130857453863016) (lf 140203907735787) (lf 140203907735787)) (lf 112163272884252)) (node (node (lf 1269899) (lf 1135012667535654952) (lf 1269899) (lf 1269899)) (node (lf 123709085573321) (lf 12617580552) (lf 123709085573321) (lf 123709085573321)) (lf 1711436586065756268) (lf 927853686511222860)) (node (node (lf 1351139264859242508) (lf 927847081589604404) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1728715) (lf 87970862792724) (lf 1728715) (lf 1728715)) (lf 3375377) (lf 954842291477315600)) (node (node (lf 97926681115941660810297348) (lf 7822347338732888768584) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 765702100364902436) (lf 16443613413) (lf 16443613413)) (lf 3539285) (lf 1080958476085461020))))) (node (node (node (node (node (lf 1138821) (lf 112155286732828) (lf 1138821) (lf 1138821)) (node (lf 125908377215173) (lf 9298113886230101524552) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 12617809956) (lf 15369543845) (lf 15369543845)) (lf 3375457)) (node (node (lf 918813498284261508) (lf 864777994169122846) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 114912724082829) (lf 116012436684880) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194319) (lf 17181868148) (lf 16175194319) (lf 16175194319)) (lf 138551552344092)) (node (node (lf 10478164980977407000588) (lf 954876376337989672) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 132505178595473) (lf 882808890184990728) (lf 132505178595473) (lf 132505178595473)) (lf 141304224768237) (lf 1135019269370642508)) (node (node (lf 130304812884133) (lf 1144019866924613684) (lf 130304812884133) (lf 130304812884133)) (node (lf 2056347) (lf 7674584206371291693076) (lf 2056347) (lf 2056347)) (lf 3522833) (lf 7379562399781945344016))) (node (node (node (lf 13221601413) (lf 927851479636181020) (lf 13221601413) (lf 13221601413)) (node (lf 40136939708425) (lf 8855446073854818779212) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846266603) (lf 8707800041680603316260) (lf 16846266603) (lf 16846266603)) (lf 3441009)) (node (node (lf 927828394321764490) (lf 9371810767442782191646) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8707854109071898132620) (lf 1728568) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 141303419363561) (lf 140753863868472) (lf 141303419363561) (lf 141303419363561)) (lf 107215269134376)) (node (node (lf 106113677910161) (lf 918828887084269612) (lf 106113677910161) (lf 106113677910161)) (node (lf 696403) (lf 846766899294666764) (lf 696403) (lf 696403)) (lf 9445872510601273245884) (lf 1144046259834699888)) (node (node (lf 64324987297813) (lf 1008922871206674484) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832804045) (lf 1153052356423565332) (lf 14832804045) (lf 14832804045)) (lf 3162411) (lf 9298077826646756917264))) (node (node (node (lf 1006739467) (lf 1144027563506122780) (lf 1006739467) (lf 1006739467)) (node (lf 114912455598217) (lf 9298167936022699835476) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104396091627) (lf 1153035865225297962) (lf 139104396091627) (lf 139104396091627)) (lf 3383707)) (node (node (lf 114908697043081) (lf 8855392005370522796062) (lf 114908697043081) (lf 114908697043081)) (node (lf 8781650092016033906830) (lf 116012436029496) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329300533) (lf 1153035866970128452) (lf 68727329300533) (lf 68727329300533)) (lf 1135014320024813612)) (node (node (lf 11544076420) (lf 8265042159511796252716) (lf 11544076420) (lf 11544076420)) (node (lf 729159) (lf 1062926485121597452) (lf 729159) (lf 729159)) (lf 141304359002337) (lf 6346391609265000529936)) (node (node (lf 16980091053) (lf 9371846814931498893376) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348696) (lf 2097312) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473729) (lf 86864908501020))) (node (node (node (lf 42333143965709) (lf 927828389891735582) (lf 42333143965709) (lf 42333143965709)) (node (lf 15772278987) (lf 1062965519932293132) (lf 15772278987) (lf 15772278987)) (node (lf 9298240007368016167116) (lf 16376103028) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 918841536031588368)) (node (node (lf 10738630792) (lf 1080958476085461032) (lf 10738630792) (lf 10738630792)) (node (lf 53331750395921) (lf 1071984269629177960) (lf 53331750395921) (lf 53331750395921)) (lf 2056315) (lf 1008913531800387648)) (node (node (lf 1417387) (lf 8855392013067104190508) (lf 1417387) (lf 1417387)) (node (lf 614427) (lf 936836692953399310) (lf 614427) (lf 614427)) (lf 141303419248833) (lf 774698304234946576)) (node (node (lf 17181450400) (lf 8855446067257749012544) (lf 17181450400) (lf 17181450400)) (node (lf 7047258181) (lf 1044949473497514064) (lf 7047258181) (lf 7047258181)) (lf 3359055) (lf 123151745089564)))) (node (node (node (node (lf 2483101701) (lf 131948911951900) (lf 2483101701) (lf 2483101701)) (node (lf 117111747289221) (lf 9371954905720602493000) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129453998121) (lf 134151425392676) (lf 62129453998121) (lf 62129453998121)) (lf 3490145)) (node (node (lf 918828891648401540) (lf 954849988058710046) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130306155323589) (lf 17181696160) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718415) (lf 129754989428792) (lf 17114718415) (lf 17114718415)) (lf 86865915314206)) (node (node (lf 10551960965571011592206) (lf 1008922871206674472) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 132506252353741) (lf 140746615668744) (lf 132506252353741) (lf 132506252353741)) (lf 141304224719069) (lf 1080977173353726030)) (node (node (lf 1062952877763674276) (lf 1144024264971190324) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6510321741) (lf 12617678868) (lf 6510321741) (lf 6510321741)) (lf 3473693) (lf 8265006115321614434320))) (node (node (node (lf 7231862348606289805445) (lf 1135017065582231580) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57729796874249) (lf 9372026965513663807564) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 12617859114) (lf 16040943819) (lf 16040943819)) (lf 3252619)) (node (node (lf 44531361898505) (lf 8265042151815214858270) (lf 44531361898505) (lf 44531361898505)) (node (lf 61028331806735) (lf 1827004) (lf 61028331806735) (lf 61028331806735)) (node (lf 141303419314385) (lf 1044942878306795588) (lf 141303419314385) (lf 141303419314385)) (lf 131954482479144)) (node (node (lf 15100813457) (lf 1080958476085526572) (lf 15100813457) (lf 15100813457)) (node (lf 64327135043605) (lf 846770197829599244) (lf 64327135043605) (lf 64327135043605)) (lf 14093884496544902529118) (lf 774698303697944592)) (node (node (lf 35737953542185) (lf 1080987063388209204) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826911) (lf 103365100175396) (lf 1826911) (lf 1826911)) (lf 3457325) (lf 9371873810140984098832))) (node (node (node (lf 10403029131) (lf 1144030862041055260) (lf 10403029131) (lf 10403029131)) (node (lf 936859236700815496) (lf 9372081013107238862932) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104127639725) (lf 13153894456) (lf 139104127639725) (lf 139104127639725)) (lf 3506559)) (node (node (lf 936836693155233928) (lf 9298167906335885885470) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 62127843434573) (lf 17181597752) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980549845) (lf 9003074071839315427408) (lf 16980549845) (lf 16980549845)) (lf 116561319460916)) (node (node (lf 125355869642884) (lf 7600977387255553949740) (lf 125355869642884) (lf 125355869642884)) (node (lf 974919) (lf 1044938477039058956) (lf 974919) (lf 974919)) (lf 141304358904033) (lf 7600770206279531741200)) (node (node (lf 174830805057599) (lf 8855355995265201438784) (lf 174830805057599) (lf 174830805057599)) (node (lf 141302345474209) (lf 134151156957240) (lf 141302345474209) (lf 141302345474209)) (lf 3227973) (lf 927828389891653660))) (node (node (node (lf 81000834017446539126980612) (lf 1134993975837786142) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1679437) (lf 140752454795278) (lf 1679437) (lf 1679437)) (node (lf 9298226494919463764140) (lf 129755526299716) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 1135014318145765392)) (node (node (lf 10738630792) (lf 116553870114856) (lf 10738630792) (lf 10738630792)) (node (lf 62127843385361) (lf 140753864646772) (lf 62127843385361) (lf 62127843385361)) (lf 16980599019) (lf 1144021520621748288)) (node (node (lf 1925291) (lf 9298167914032467279916) (lf 1925291) (lf 1925291)) (node (lf 1810643) (lf 17181032462) (lf 1810643) (lf 1810643)) (lf 3293443) (lf 7822194185559232315408)) (node (node (lf 614467) (lf 9372026958916594040896) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 140753058922600) (lf 7315693605) (lf 7315693605)) (lf 3539279) (lf 94561490010140)))) (node (node (node (node (lf 4630683653) (lf 918839882200645660) (lf 4630683653) (lf 4630683653)) (node (lf 8412670170696942895236) (lf 8265069198701746569292) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789388489) (lf 936838887815708708) (lf 132506789388489) (lf 132506789388489)) (lf 3228003)) (node (node (lf 87420906365067) (lf 1144001175226843166) (lf 87420906365067) (lf 87420906365067)) (node (lf 130306155323533) (lf 1004417077119418404) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856946257) (lf 114354578505784) (lf 62129856946257) (lf 62129856946257)) (lf 918841536971112478)) (node (node (lf 88521357615247) (lf 1080987063388209192) (lf 88521357615247) (lf 88521357615247)) (node (lf 123709085524113) (lf 81373255860236) (lf 123709085524113) (lf 123709085524113)) (lf 141304224522429) (lf 1080980471888609364)) (node (node (lf 1400975) (lf 1080976068271767604) (lf 1400975) (lf 1400975)) (node (lf 8389369941) (lf 81368021663764) (lf 8389369941) (lf 8389369941)) (lf 3408159) (lf 7600959357463881646096))) (node (node (node (lf 40134926016521) (lf 1008918473160097820) (lf 40134926016521) (lf 40134926016521)) (node (lf 99135754527527676485877768) (lf 9298113889528636407886) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1941613) (lf 134151828045866) (lf 1941613) (lf 1941613)) (lf 3375485)) (node (node (lf 1225023080250851336) (lf 7822338308443889827870) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 100949364644900102929432590) (lf 14966980688) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153054011731837136) (lf 1098992670905106512) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 878307491996762156)) (node (node (lf 303139) (lf 7527136367765052981292) (lf 303139) (lf 303139)) (node (lf 102762974726246480931749908) (lf 12617613324) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 115457101795695841518534718) (lf 918813493921284112)) (node (node (lf 2056381) (lf 1144046255204073524) (lf 2056381) (lf 2056381)) (node (lf 778271) (lf 11409817642) (lf 778271) (lf 778271)) (lf 3522869) (lf 9371900831738748370960))) (node (node (node (lf 11476787339) (lf 1135039055815114780) (lf 11476787339) (lf 11476787339)) (node (lf 1663051) (lf 9372081028500401651824) (lf 1663051) (lf 1663051)) (node (lf 132507057823917) (lf 16375513144) (lf 132507057823917) (lf 132507057823917)) (lf 878288798419763216)) (node (node (lf 29139004465157) (lf 9372080983420424912926) (lf 29139004465157) (lf 29139004465157)) (node (lf 44535523123217) (lf 17181597884) (lf 44535523123217) (lf 44535523123217)) (node (lf 8523800691) (lf 1153055660998295662) (lf 8523800691) (lf 8523800691)) (lf 139646432993332)) (node (node (lf 57728185999369) (lf 9298077842039919706156) (lf 57728185999369) (lf 57728185999369)) (node (lf 14899888326) (lf 140746884104204) (lf 14899888326) (lf 14899888326)) (lf 17249050849) (lf 9297870661063897497616)) (node (node (lf 175926223028280) (lf 8265069192104676802624) (lf 175926223028280) (lf 175926223028280)) (node (lf 1153045214564941984) (lf 114361827065936) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3408201) (lf 1144001175226662940))) (node (node (node (lf 95117487743115) (lf 7379472335485979164702) (lf 95117487743115) (lf 95117487743115)) (node (lf 59928551661581) (lf 1826976) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826572574799) (lf 130855843250256) (lf 69826572574799) (lf 69826572574799)) (lf 107213926793244)) (node (node (lf 1946378251) (lf 954868679756480552) (lf 1946378251) (lf 1946378251)) (node (lf 123709085573325) (lf 7674485120582419595272) (lf 123709085573325) (lf 123709085573325)) (lf 2056427) (lf 1008916280780783688)) (node (node (lf 59926403964965) (lf 9372080991117006307372) (lf 59926403964965) (lf 59926403964965)) (node (lf 1827019) (lf 1153035863346249742) (lf 1827019) (lf 1827019)) (lf 3293449) (lf 9371720687753653223440)) (node (node (lf 1613893) (lf 8265060189303468556360) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 140753461575790) (lf 16443580645) (lf 16443580645)) (lf 3424597) (lf 927836086473162780)))) (node (node (node (node (lf 11074084997) (lf 1080969471201902620) (lf 11074084997) (lf 11074084997)) (node (lf 5302181895) (lf 8265096220299510841420) (lf 5302181895) (lf 5302181895)) (node (lf 1925227) (lf 1044938478649671716) (lf 1925227) (lf 1925227)) (lf 3309929)) (node (node (lf 13892722831) (lf 7822284265248361283614) (lf 13892722831) (lf 13892722831)) (node (lf 130306960629901) (lf 14161362986) (lf 130306960629901) (lf 130306960629901)) (node (lf 1657386792662171728) (lf 1062963868517138488) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 1080971123556745246)) (node (node (lf 122056462254222) (lf 1144046255204073512) (lf 122056462254222) (lf 122056462254222)) (node (lf 8265082710607389065360) (lf 1062937482385784844) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 9445872513900345131196) (lf 1144037459110920227)) (node (node (lf 15973302414) (lf 1008919572671742004) (lf 15973302414) (lf 15973302414)) (node (lf 8389369885) (lf 1098981673104474132) (lf 8389369885) (lf 8389369885)) (lf 3309861) (lf 7600977371862391160848))) (node (node (node (lf 9731907717) (lf 954876376337989660) (lf 9731907717) (lf 9731907717)) (node (lf 128107132035271) (lf 9371954909019137376334) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129722466349) (lf 140748897321002) (lf 62129722466349) (lf 62129722466349)) (lf 3473789)) (node (node (lf 88520417992841) (lf 9371864810638310735902) (lf 88520417992841) (lf 88520417992841)) (node (lf 8781650092566125297862) (lf 2097363) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727329415253) (lf 140753327587436) (lf 68727329415253) (lf 68727329415253)) (lf 954857684640038947)) (node (node (lf 29139809902597) (lf 8855301941074556616748) (lf 29139809902597) (lf 29139809902597)) (node (lf 990909030104334484) (lf 134149814779916) (lf 990909030104334484) (lf 990909030104334484)) (lf 140754603065566) (lf 1080943082922541072)) (node (node (lf 2056363) (lf 7822320312737077985344) (lf 2056363) (lf 2056363)) (node (lf 1826975) (lf 13154648132) (lf 1826975) (lf 1826975)) (lf 3350935) (lf 9372026932528314974224))) (node (node (node (lf 15944059559947) (lf 86864908582942) (lf 15944059559947) (lf 15944059559947)) (node (lf 99740291179273090748661770) (lf 1004417075240370184) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104127590605) (lf 13960183888) (lf 139104127590605) (lf 139104127590605)) (lf 79169333919760)) (node (node (lf 14228299908) (lf 918828887084204072) (lf 14228299908) (lf 14228299908)) (node (lf 53331750395977) (lf 17181696062) (lf 53331750395977) (lf 53331750395977)) (lf 17181868264) (lf 918839882200670272)) (node (node (lf 1333122668064743432) (lf 8855364991469339918380) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 761931) (lf 1153035863212032012) (lf 761931) (lf 761931)) (lf 141304224555201) (lf 1008885487810969616)) (node (node (lf 141300197728417) (lf 8265096213702441074752) (lf 141300197728417) (lf 141300197728417)) (node (lf 1876163) (lf 134151156957246) (lf 1876163) (lf 1876163)) (lf 3391821) (lf 109955994943516))) (node (node (node (lf 112709673787525) (lf 8264916051025648255006) (lf 112709673787525) (lf 112709673787525)) (node (lf 100344827939109294114947084) (lf 14966816928) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192090831) (lf 17181769832) (lf 132507192090831) (lf 132507192090831)) (lf 113262784528412)) (node (node (lf 1279038238836817932) (lf 1144019866924613672) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 132505178595529) (lf 114358336749576) (lf 132505178595529) (lf 132505178595529)) (lf 1711436586065756252) (lf 954875276826345507)) (node (node (lf 95119232770189) (lf 954868679756480564) (lf 95119232770189) (lf 95119232770189)) (node (lf 2056403) (lf 1098966279941685268) (lf 2056403) (lf 2056403)) (lf 3408145) (lf 1008885487811067920)) (node (node (lf 97926681115943859833552900) (lf 8265069196502723313736) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 846770199440212004) (lf 15906676933) (lf 15906676933)) (lf 3359063) (lf 1135001672419213340))))))
set_option maxRecDepth 524288 in
private def p29679 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xebe1da84bd099e23a427483af06da0e2c1d383a10fb2237c47284ff0c7218ec2cb86090c92237442e8d89024235141e448dd89d213fc31c863b0c9218242cb83b51afa236c46e8d88875f133c47484e9076a12f46aa80f101f621743ec839f075e351c46d84b911ba23926aacd81075f133c4748d5511ca0e4427483af097a1f6427f86390c76165c304864914fe36226c0cd81099e23a46aa88e509d20ed425e88dc9b0f05bc1f148dd87220ca427f86390c8218ec30886090b220f241e3835d11ba04b409187d90eb6217417380f311be040c0698d309b03133c4748d5511ca134419483af097a1a9446d8d7d10ba0efc68283e3071210cc0e04d55899e23a425e83b90fb212e446d8d551b02338442e4d55873e049442e80f31a8f07346aa44b9877204c46b143af9a8e238c26783af0972239409881ca89730ebc6a388e3099e23a425e83b10722072c0ef8d5111d613a427f86390c76182432483c9078e0b241a4835d0a5e237409684730eb60bc4473841b09710ebe6a388e3099e23a425e8d8d077e0ee41de885d11ca23ac1c884e91afa13fc46d86390c8218ec30886090b221f641dc88e5077e21741d7836d1b0e2a3c2b188e69b1b351c47184cf11d212f43ec81cb073e354447584e91ac6239427f86391b1718ec2cb86090c9236261da83c9078e0b241a5834906ba14bc46e847319c22174079810f01220abc68488e09b0f0ca407981030792034c17582e5067e237410088de9ac70e846b14d858a6219143238d838b82075a6c0c8db1aff07345de4d7d839a0edc1c88d351ab618e41a4863b0c120f1a6bdc3b91a7535e611082529aef18ec31c4d698c7a35ac19a4d638aca0f5a6a3c4bd1ac635a46a388e50aca353442e812b07ae0dd408d4d758bf6184432084fe9a9b1f646ba856507320c9c0798d4d066a0d6c46e813119ce34ec1ec88df11d20c5c18a875b0116239c236806708762c7a6bac56507320c9c069813107ae03bc1ec83a300660b2446f84e50816092c46e835b03f20cc46b9c2391ae317d46b7c63b0bad351e3ec8399064e12f41ac8d471acf359c19a4d6d89fe33dc66f4d4786b2351c47587d9073217d431d8609076a0f1a6b4c7d907320c9c25e83bf0772217447280f306b235a46a74d6b8c6217da6b4c7d91acf036c46c4d639a8e23ac3ec88db1aae21741df87d91a8e23ac46d8d5710ba33843ec8d4711d6355c42e84bd1ac623626abc1cd1aad35961cc8d5e9ac7036c1cc8d5f1ac304944724d5f864e35761ac83351a06337a6adc3b509d234d429886391ab318ec3244d57876a0e6419384bd01e6236406d81030b16163431d86310b2e17dc088834b066935561da84e91a6a18e431d85970c92354e08883530a61351e27a83bd0a7a35442888d4711d1354627a83bd0a9a14f26a7c3351a9b17dc318858d0205352e27f83c719ef33dc31c4d49877a0f8c279847d0a75351e27c81ca885b0ca4268842d07c53516173875a9a8712f427f4d41899a0f8a5d8c7d901e60e4c07480d30206162c31d860919be2ec44714d3f99f2040a69ec63b0b1534ee1d2855707ad34e60eb85951a6f191c2e04d3589d213fa5efc5950c8e16225d8c8db01ba051c5d88bdf14ea2ebc0e58bb519c2150c42e81cd11d52f7e06e81470fb2236c5d8839306520ec40698bdf179229f40e583a909e206d41c4825719c2217407981cd020623ac2c58d2f0a8a1504247863b11ce0d5c23988e10bd2086c16c82b097bf236406e83290d4a068c076800d17be29fc5ed84d106720f8c68280fd04d60e225efc329039606d41d484cf09e20cf454684e307120d5c124826904452ec646c8bcb17a62ec40d181cb099e2f7a238c3b908e134ce07c811a828300640a04d31874e080419f4d2f89ea14f2047c0510109022e0458007011d34b61d083409a570e24029828b0119174630285d09a530a3414f83889a4f0fdc20e433b80560cea692c42508d1348e07e800c9a3312341f1421983e20a7410c46218052053a293c3a906810a2614c82890711147e28f83730a4d186e0f88218830b00940c281468847108c09c804904ee34640b245ad805a101c0a644458c4211122b9cd1f084616b41ed85730c3534860f982bd0445347e21181629a3b119c31ac42708520e222d4c6350b51346e0f8802d080e08522d3c1f1005a101c10b42ab8c66169a152c2ab06e20a922e7c57b0c5e173a30bc02d080e052a2b6c56d0c2e0f6a68cc4450b4e18cc310447187420f52236c46d07ba11c268bc0b7022634562be8d138c8e16525cecc1f034e2e72688c3b9062e0f52687c3b91a1b0ca41ab4d0b877215841eb4d09877633aa683c23b06ad341627b83e2885f047c07c800c867707c419d8403043110b6217842d0711340e3048d018c7617d267fc3990666040467ec5f70c62163267dc39302020f1467cc58b19ef18ec3044cf584b209ea679c269058d17b61de83568aeb15d42f6434d86a60d342984cf18776088413082f5058133be2788167038e0702676c3b905fa33ae11082c499d308841dc82fd0581339e1dc830907460f4a672c4f10a49338e13082a08b370ef427a854103360702230c5310b361844327445f889a117c1f1444f889e11841f14ce181f6046a66fc3b106b20e341e34cdd871e0b9c13d4053809e014c1c44cdb826e050266cc023010d) (q (ReplayFast.packedGroup 6 0xd526ebc4cf1bae0c9c49d4e138726155427284e1083612f4267893512760d74708c0db1a9d15be00286050add383e0d781d69c1b07340eb4e0b8eee019c4ac43418752040c06983409c131824703c63b0b160412067c04301a2033c026808d1c03008c073423b875e08ec35a88750aae21cc6fec1af18b137e669e857e9be7027c6744ded873a37f2670c6110bf531460338b40981b17342c345e78c8e179a604c01b01091ad61dc81251a75146e2ad8d9287e30ee40928ce0847713c46f6823b10fe21cc1d78875035e0e4c1d8868d036a0fc44408df303b90fc62aa8ad109c2139456783570a36350420d838904ce088a11dcded1bf2314449684f1072614f449983b10d6a03ec1df83af19c2047c09080910ece08ec0d980a501420674494800d05b638041e489270c26117c2e68587016e02d4019815101d6034c06e802b005224ac6048c0d18162fec6b283f108ee108a628cc51075e37e40d780fb077e13c429e811f12e206740528c5918aa25742aa847712d938161b483610205380e06980db0a4e2592628c3af1bf206bc11dc8df1b9e0efc09080a503ba316455385c90a22145c1ab861109c607cc111823b047e183c19e8c5119be1dbc16d895a8a4f0ca42934e0185b60e4c1d882591bfe15f42c186470c56179c30682b3068e0f126dcc3291b7137fe03382d1016934c61948d309bf313c429e893d1286237c6e783930762248c0908769014a24e416d8df909c2138c2aa840b079224fc3068477094218a631586289bfb019c0844dfb8756116428e4df987260ec4267893b064e0d646eb8d030789375e25e84cf1bae24ea6fbc4f10a7937be103833c8a7b0ef42a1853c9bdb37bc6f683af10e637d60d78c4a9be71724308860f0792337c1e182e510fa21dc43c8df18652133c1d48db88a4f133c29344b78aaa12da6f7c8751bdb03ec27881c1032e373a6f5c5551ac137a61d585229bcf183c30885c903b937962e581da9a730edc69c4de39aee170a6f0c0fb0b36373a230c3b508c136161da8d849b9f0efc6e74ddf80ce04026eec2610711376e1c282a89a5f0ee42a98d2e9bb31644308864088c311840884dd781b60cd26eac0d30205046e1ba836d0235374e02180ec9ba300fc0064dc9864e07e41984d9387720c541e945cb8b9a172a6c5c64d0bd718ac2f54d6788b20c4c1534cdd99ba23ae1b3810491d3022c473c0671641236e0338b1e8abf157c46d48e58a8e236e1d283d690bb341442e43c386ba0bac1e148d9813a33c242ecd8703810b1618382c48fb30e8c18783d28eb707146e446a58aca13821d7c8db0fb2364c47583b5075e359c2b285630ab2239447388e9072613a435281df024604b442e875b01e60bc41e486090c76162c31c84e311b2040c27f81a5034e304c546c3fb02911a9646d8d670ab223a42b288e50fb21a9442e80f3075e03b4074801d01a6362c5468a7d11b2051c0d18a749b17364c47584e90726040c6c5858a8d4b1a946a9c0e901da0074699c3bf1a6600325d8c35d05da0f12470c09f19e1236e6b388db0fb2364c47588e110ba07340798bb111d213a41cf8d471aa6191c2e0858903ae040c0d288d89763364c47583b5039a03cc2ab88e507260764471c5c10b92191c30885950c1e238c08848e1875e138c5d88d670fb2364c3528125024223941c988e10ad210541df80fb1a0a047c0e58197038123863ad83bf075e138c2058d9311d60ed42aa88e705e20f2430786110c5a128423b88e1014a373e07d811e9763236c3ec8d9311d62ec447484e9073e237c42e81cd01e6354c32385891a5b36340814bdb865234b25d8cd670aae239446f8bb110b916762e6859c97932f245ed81a3175d37361d1831107a9372e021841c9b9313c42904dc78b82172432386110b2a183c0888363078d34e669c81109a6f34dc3224dc58a9a13826e1c4f307c50d0e19483429b7b0ca46de4dc181f6026c08f4dbf84360d5a6dec3a7068136ee19483409b27364c6db4db984020cf26dbc3bd09ea15026dac2fb04c20a8a6d6c3f508d1364e6b384730a9623942a488e70a8623a46c9839107620ebc16c83c90c1e18443168dac9b67102c2504db186520cf26d7c6110c1d36b62508dab8816138a6d4c3bd090a14fa6d3c4f51b3936962ca86471b4717040ec4d9f8a8613826b3c3af09c1352620a8d4891c70d2c1e343af875e23ac27a87d91b3e359c47184d1075e23ac3528da1877a365c2a04d67875e23ac2a188e90a9623941c884bd064e337c1ac8d669b3f0ebc4758d9d877a14f26cdc40b09c936662688d9789160f8a6cac4850a7511f62a483bd099a13b423e4d93891e23826a7c3271a9d364627283f709a9363e2e181d888fb14ec23e83e29ac7363419a4d55876a35526a9c3b51aa5355e1df811a9aab0f1c30386471aa716543228d529a8f0e7c6a34d4d8772358a07cc6110b22040a04bc0f9012e04621d7cd5510ba353446d83af11c6355c3ec4d818c1e18442e44d4d9a9a1f626aec41b09c935366aa885d075e238c25e8d4d1b0235746c6c0d301d1362632386449abb0ebc6ae88e29b030ebc47184bd026223941ac8399064e337c6b3c6090c7617d46b34d4d91ca0ee46a64d5d87320c9c25e8d5c9ac30eac22c85229aab237c6b083af11c612f446c87d91a8b036c6b248df877e338246ec60719bd) (ReplayFast.packedGroup 6 0x18b4304863b0bea162c1938335097a389c271840b17c621d446f81211b6e1da423982f109412f8e1cf8e288bf724f4086894112761694711841b06b20e7c1d883c70c1218ec2fa8327066a17de25e84e28b4b24ec70e893506b604344a085a5024a21d407989230bc3132470145a592760ebc49a810d128238742f0893f081e0ee41ad86b71ade17dc70d854b12861694137843b03f211b45f68e0b17c517de49a89411276178449f8d6f081e0d6c193839f0bee152c4a184e90bf6358a2d2c937074637341ea876905ee00dc49c821d08ee08dc25085a50bb1389632085e58c2217926b7c3b905920b841ea83a3126d17ee20783b90bea17ec31d86110bae190427d843b126e0e8c6e683d50ed20bdc01b8a97127135a6193839f1ad12fce67086408bef24fc1dc89351276250435b83d7074624dc236843b03f22fb45f98be307ee08422f0c39f0ac235bc0978769006e1f6449b808b03f20b8c03385f70c62178467a8b5f060624e22fbc35b064e17642fb82390662102c25e84de8fb30ee43ec4d6f8ac20ee41ad8d0b07b20e8c164831b060624dc3b4893903f200dc033821d19ea08cc6b785de9c3b04344a08e1d1c4938a607981029c4f15a470d4e25821a250449a893d073e0d6c6ef86090c7617d419383351c47036c4914d15824234543b44e218a92369a70fc4e9073e13fa70ec4c91245352e1d88d4a9ad313fc06d8d689c3712f42704e199ae208c270bcdf3059e24e270ac769127e250449b846d011610ec0338b3c9c27153c6d34e0b87f20842701c39f1c21377e1d883c69baf0ee41ea831b061e1da449b808b00ce2c6a6dfc63b0c7213fa6cac2d3152d36160698dba9b0713bc1f14d5586ea0e1c2924d398c621762229c4531a71353e20d855509c934ee0338b368b2717342c9451b874a146a69cc44707c514b6243852c8c8b191c1da86450a61345e2aa84ed077a365268ac2f106ba00dc2078237016e128410d821d012211cc1ab893906fa0b1a675cd5506960d242304c5180ce2c7229dc4ed1b39120e1de84830a75313e09081d3877e074a53dc05d04fd14b61df852c8b2b01fc006452d814a33aa199c327066508ee1df83a5024a0f5a0e9c09b0239043653d810d075e074c29683af077208ec1d2855707a62a9c27284e106ae133411f841c8a7b00dc05c423b877234ec09783a50aae0f4c187823b0a5b06bc296423b811613c429e8e0b1669074e08683b91a7604bc1d2855707a629ec11d83af039a313c0e98ce705fa022c2ca81af18a2249a0e9c3af14f604342ab823b03a6139427084cd0839313e6fe876683a707341d283b90aae0f4c1648d3b025e03cc1db8d9306060c3c04581d30b2a06bc4928929006e024c68b459581e60edc6c186470b2a044c049894f00ce2d120e9c7670eda06bc68a839d189e074a68ac0d301b6149c3b74c4f82062f3669e85c296cb11cc68445818bb218c42c04aa59a2a37fa54bc21d046d29ee086823b09e20ebc4918a7b0a7a250a53dc3b91a7604bc3b483a50aae0f4c53d893f152e24d401b8b0101ca149c5c980db12752a5e16483b719ce0bf449b893908ee024c12c8dff14be0ad253dc2c9076e364c181830f126a24e449b80370126087412c806701660acc52fc5e70af9189e1ce8dde8b4b18c4313433d825e3442086c23b021a0ebc19e892d1c0606bc0798df712e207347078d390b860d4c31d8d850b1638121a0c3991a9d0cf6086823b075e16941ac835d068229e4495892509c2138c19483a90a4e36e406e833d0aaa249c0a382450492341c49782e5152e297c0a88ac894f3133c4954341835e0d046fb894d12d60ca426783a91b720cf42718959048a341c20d8ac905ca25d22d2c393047604341db83af1bee16941e3860f0c22172449981cd03b116961c983b7035e379c1e3452d89e214f449943558aaa13821a0c393044f03cc1db81cd11c6383a086c23b01e624f41db82270c8e16541d78923021a384c49f834106960d641ae810f127624d40488329099e0ea429380dd06aa138c19e8147048a341c1248a9702a2297a1a0c23b01e624f44918e13127e169411d893d076e0e4c49183c70c1218ec2fa8dd709c6182c31885d90b1614b41a045ff8066010c05b87688a5b08ec079893d09c60e4c085852d1c2a04d2296c0ed04962f021a0c23b01e624d4296821b043a24e41dd8357065224ec15dc0db0205089e1c985890c0e337c49d8329099e0d02086c923047624f40798e13127e089c0868df71285089e1ac835d127624d419484cf07520cf46dc84e31a0e091449b82e51591043611d80f3127a248c709893f189a089c1a8810d0576169616c82f106aa24e404f8768857724f41c9892304760edc1e386090c7617d46eb84e30c1618c42ec858b01e61adc08582bb026a3854296c40b047603cc49a8237006636fa15dc0ed14fa29ec5e68b6506ae092c15d8222844f24f41c9823b076e0f1c304863b0bea375c271840b189a183c308862d0c0e191c2ca80f31c2624fc087809106aa089c29684a0844f24f411d80f31c260e4c1db83c70c0e191c304863b0bea375c30786110b4a162c2ff810b14f2089c09a435585ca0bac16c8937126a33c449c422784760edc271840b01e60ebc70a8935083a0fe4627815f154a089c1aa4e15808636fe6ea80ea94f329e453e8a7b1b7e))) (q (q (ReplayFast.packedGroup 6 0xdaa74bc54909c90b1624382c49d2b10dc25143c7878e1fc25acc06716b1101e203861a9d2717ac3064e9186a20aca747c2cd1c213a360fb82508b4b16943f84e8b88ee0adc15a83511d130d9c0874e878816128a742cd890bce13a423b852f069e0ada741c1f71b613a0622c84ba9cff17ac32685349ae707e41ca8d73066539f6239852e846734e41194e7b899e36c273cc4d1040e36c273bc27f1ceb177c2c74e73926e11b4045843b00ce2d82738c5eb0b3139be274852e9cdb102c1284e6b8042006c1524e6980460212733c26307c539961b2852e9cc70da41da4e6182da070272fcd0106612d7649f8769126e0ba43f8893f12821da449b808b08da019c21d8b5c9ae335c41984d85897a361272ec091023d396e11082c09cb3360c2904e5784ca0a8a72ac21d0565394e01082129ca30ff42344e4f84c60e22726c04d0119392e2b083d89c8f0e947234e498ac20f4a723c55707a5391604f82c29c87121c1614e4189d213ea681cd03066138fe1c98ddf01e638f63038d13021d38ee0fc833304f217e62ef85f89c73024415a4e378666340471ac609078938661ca81f91c320cca2bac5750c5938ce27483b49c63381427f4e2f8876127a716c403042938ae12c82b29c470d9c15945db878a340c19a456f8ade176a70ec5471b4d385e1fc82149c2b10ec24e4e1184b20ac26f7c4e303ee102c1184dcd84f20d942804dc79b6236e601582149adb16240814d5f886e0a9a68fc54b1b4d33fe142838899f711dc1584bb187f20842471c26500191ade110824c8c8f0074010833e8c7708346d8463381a60d0a318c3a107a518be26d82491b6118ae1d382011ac60a9415183fd04c611a230cc2cf087609e415885e70bb915ce27c86b6827304e42b9461587323842308c3911ad918161d88dc68c070ec4471442f877e10ba300c32719fd178e1d88cfa8b9b0e346af442382f2108a162c3bb058914c61d88bb082830fcc0a043cb8272347a089c3b7022507ee1d883ca82cb04e40b241638272058a0f6c1ed03f507f60f681fc83ff07b40ff42b387660aca19ac32706690cc61938330866f0c9c19b43c987620f221dac3b50a61043e1db810e822b0edc08a4533876a14ca297c3b50a5d14de1da853685730ecc15c42b787660ada158c3b305610ad61d982b4828704dc0a145b78b9a16da2c2c6110b09164630885908ad718bc2b545df8c56178a2d7c62b0b5d160e31585828b4718c42d145b38c6216ca2b8c63b0ae1174e31d85de8b6318ec2d8436b8c8e0daa2dfc5bf0ba515de302857687b718cc1ed425f8c66097a1edc61507b5176e30c83da86d718041b545718c060daa12fc5db04bd00162b880048ad715ac00243c387620f0a088c3b702210f161d883c49ac70e9c6dc4535876a14d2269c3a909a535261dc8dcc8a5b0bfc29648e5877a23922afc3b90abd33ce1dd8cf2842307c4108421783e2085a1ebc3b907ad0f561dc83d487a70ee41e9433f86520cfa136c1f504d9084e0f88212842b07c410a42c187760b021ecc3b907b1088e0f9822285870eec16142bf87760afa163c3bb058d15061de8540823b0efc08e4119877e046229fc3bd0a7d345620d84e2823f0efc08f4d1185ca10ec6684a7f88da24f621d8bf48c73096413c45d984c20a9a2c3c0970019134e19484d31bdd0f1e1e385a50652162c2c389388b170eec11083568b0f1694194893d078e04344a081cb0bb2161c1d8839f0c7221d409a80f3008603ac06981030b16164431d86110c1219041e486b705b234444a146398b4a0ca449e83c7021a25040e585d90b0e0ec41cf81210ed20b6c1e486090c7618e435b8de112851ade29484e90ad213fc20d85f68bb329fc076835700860904110876917ae0b6c49c45878652072c56c84e506ae106c11f8221127e32e416c8938878f248c08681cb128224f449a835d073e0ec46a483c70c1618c42ec86090c7618e42c585a506520ebc35b858710ea04d4079810301a603ac019803f028e183c27f84e912860ef42a48357127e086c175840f046d183e0d281a71825161e1ae83b1078e184c2e685870c1618c42ec860f0c2218b4304863b0c720efc0908d1506ae1da449f821b05da00dc2a482371286102c2ffc4e90bfd1ade08689410b4a0e7c35b80e901da034c06e8103001a0114079809710e9352649a835d076204344a0839f078e182431d86390b4a04344a0839f0d6e139427084bd09a2107427f8d4909d2250a688c549127d2af66e880ec812f0efc04b493b84860d5a2ffcd4309c517d61978abc8b4b04342fa8d110b4a382c0978d6319ce152c4a18309127e24ec70a84e3097a25040e589230bfe318424c8c5e9c2b16942fa810d1c1634440978d6319ce24ec4a084db0396248c2648c669ad313246b44d11821a16942fa8e0b127e25046ac893708da358c21d8d11062e0dc470b8be89c1715846ae4d63821a38526acc3b907460c241ea45ff89d20ed41cf8d6909fe0d2431c8d590a5d17ee1dc8561062a0f622fac5a5127a0ec4086894112760d641cf83c70bf617d406980e91ac624fc30985cd0b0e17fc701c1351adf010c07545ff877a034c35b812101d61da402082f10bfe02442174d63927a0d644a0839f07620f1c304863b0c72250c2b48bed89d2386c27f45f5927e24f41ac8941073e0ec41e3860f0c22) (ReplayFast.packedGroup 6 0x7d47684f8f8bbe18327c6c1f103e6010c1274f8b83e207d41d5845905513b1e0f881f31d8d38261c68e091b893e2619581f306ad3e1e38486fb03f21c62717c2e91c5d3e1617f86b69b3b0e8419f4b9380ca019c43c45058a963aec5c98d9c89fb13f41b085049f0710f424f4219804e0ffc10c4f8189020f8a7bfc40507f6138a7bec029003e03aa536c09314d93dee21a83e29ef30fec4a14f77818a04d27bac3fb003e052a7b9c37b06f23b62554c25909d23d3a52dcaa91522054452d437786f20ddc2408434884704d406280ea87db0fb42114f71803a011233ac6751ba21cb27b7c3f509c53db61ae89be9ed715a454744138812104a7b4c0a9010d15c62b886089ecf11441f14f6581e60e4c080490b85b60bc44854f63879207ec1af8347056537161ac8dc49ec338241e44f5f99b62aa2611c1a11845336e55c8153152101b600981ed0b9e01b2008c01119b53d760978d489eb7087416982b29eb302946e74f57825a0782790c01b01763c82500ca0113f20b4c50c49f385ca27ca4fbc2cf05aa27da4f9c2d905d627ca500c2cd05be280264fc42508cd2e065c08bb503422f42613cba3184e068464f4e7b875239ea106c3a704c20be422a820d05413d5612483f90042085a49ac2d1126917e61ad85f89ea70d7416983c480ab01540064f1b86ba3c6a7a8c35d03f53d3e16c84770c9e14bc1a4834f078a3a4c158464f8c9a193c2f58daf05620d1c1e24f4d807e03740734f4b966e301c0bd8c629e9300841fc824904293d1e2158401030211aa7a2c17f004a02327a1c0c501960a8a621c6290c192ffe1ff84030a3d2cbe6218bff165e05dc5934bff82f22ffa621cb51184205d46214f418016002404645db86b2176a79fcc0d0c253cf60918d569e77019c05c4f3985ee0f4a2afc1310abd3cde202814897ff05ec5ff4f35804a051a799c0531cd116d60d580f90b693cc60298f0f01093cbe20081489e5b008c06f4f2b873a01ac083410987420f5a07fc0ff06c60422794c2b506be0f12793c38f07893c961c782e507893c8e0458b209e4301340434cdd8c12174c69e839319b907f60288086800b00140fe4f1f805200b419f4e8186163a0278ecc7901922d0276ecedd0c113c6e1c883c49e3307dc11c4f17889e148a78ac37306ea0702789c3191a353c461618385023d3c3e0118027067d3c3604c800c831300940c44127824e074a71ac5d31c6935861ba8cee8abb15746b04f0b899217322d0c5a103d93c260b381929e0f0eac23285229e0b006c0434f03859a3c0612c82b491d723ac13f4eff88b6148a67dc2e104b2087467d4efd862e0f6277dc1c31db13be6033839d02093bde18a83d88bf30e540fc85f89aeb35d419a44f389e6150277ac4430a013bce18c82549de3116c0ca4eef980e30bc776c175166d3bae0bb8c629dd300a4773c405029d3b961b08dde9dc708fc1ab4ee1871a0cd276fc2e11ae53b762e9827e831310040c4814e9db707e4199446186c60d842304ed982ce070276bc16703193b5617883c89c530e4c7144ed383f22d6a768c3ab08b20a822dbc3350bfa16dc0d54ecf85ce019c2f14ec78836093271dc3991d8e337a2dfc35b1c7500162df80049d9b00940424ecb814a0b1a764c4e91ad13b1e3048d3d1c513b161b883d29d8715746b64ebf85ce0bb44a24e8983ea0e22741c037016d38662b181e29baf158c6ae4dc5871a0f126b6c1c503c530766ce8dc51727139427983f707c5250e012814e928310941f1493f833a047a49cc0931d120ad249bc16f038124d604980b290eb024c08747f188761fd22d0c5bf0b411da6638832f1725122624483e28c5707e406d86008b4b036c70c43c7878e18ac6bd85a50fe218ac1e383a103961da46eb893e8ed325040e58769126e18ac249843b08da2f623b4c62b078e35ec4a085a5183a1fc41cf83c70c5611c417b8939061e24fc6a487691ab224d406983a107ae0b242a5894309d235b443a80ed1d7e175431b8ec31a863a0a761c033043a08d420783ae9d7f3a14048811c9adb0e7c07980931d0a35b2748c0f3022139ce11183569c0f07e46644cb781b62e82645c0931ca917e619885f90505307631580e896bb162468985e712473a44087462b8fe204341e3862b0ac218ac1e385a507421fc44a0839f024a21d4079812f0ed218c43ec8d9305920c0c49b89351272019c12c8093043a0acc70385e88c5716944a083c70fe2049443a80f3025e1da449f8ebf128613a431586311ce60b2417b8ce7127224d423b8093043a0adc2f785eb0b3a193408783530a5d18ae1e3812510ea1fc407989411d7e250c274893f0b4a0e841cf812f07a22d744918d430c821644082810300ba034c315833f01d6083c0224923878e0e8409787691b7636c46b180dd041a24d449181cb029e0bbc60e8cb70346322a75fcebf1ce60f1c2d2863105ee339c760c2231a1d3afe2a583c69d7b100c1084e73927e25041e387f1025e39cc3b44ebb8a96138275cce291d6f33e46ef4eb59b5e377a759c09316cd3ac626783549d5f01340424ead84420afa718cd3d1aee38c2755c36504fd3aa622c831309753a9e01382129d4b0e141534ea3843a3842750c38d06b20b7c0fc8e369d3f085c1ff82a69d3b047c74dc0a10019390e17c82611c853a6617c8ce2888b0f6c22244218842)) (q (ReplayFast.packedGroup 6 0x64c7f8818ca187132482550c1815a0f2285fc607079142f61fe84d4a17707d40f882a8a17310f485bc4e90a0137ae2788dea8abb13c42ae50b5897a34d2859c48f05f5421625e85cc938705b402d4483a10a120c4e1508585d64212858c5731ab942be20c84e29c47179c6898093022a044c1a88e228adf12fc262856ea15b02447ad50ab85b21eaa744c32b1d1142a61c88500a14f390c52149bd8f0e0b6c4de50a585da0b4c3c550a3872234d217dc09f05f6428613082c28a4b1194292509f99ee140284ec38d0661426e21e8500a13300cc0755097861612d2106c329077609841064ddd87763772491c5e71a260da41b289229d33083c19f44559d32112622a844907c542560498e8aa11f034c2ed4d199a32067a49cd08f1271424e2478a3492730b6c49c5091812624e4847c351056d4236247901984c20bd4756420d841a4062845c2592113024c4914f298b32344c2f586071e510b1611082c4a10f2a5c4be4d678756359a119c2d304663d4a241c2eb09053ade1c98eb71ec9421616c89bc9cff11dc73f8e10a10700ac1274eb987263ae2840ce3b13c13f561728fd4a0ff102c24e4e619a463984006507d88ee20625b2c05d01fd15161808b6489db0bac17289ba89070b4c4ec43ef8a8a13b4241400f801e0fbc0a1507b8052037a83cc17b178541de17581fa9c5b0cfc7168dbaa0eb08747a886070bce3a3a839c4731fb53ad675a85c8a08f03748234dd59baa36ea838c0f3020941be62184a0a0db03642b7506b8a8a13b46fd42c5813e0b126afc2611abd41a622e81949cb7396c4eb506787fe0ff46d8506581a638a2831c5ef0b3a043a73ad06120aa39d47555061873e110c82a905f9bb2140282ec4bd06852cd659a81791859416e18980d0a0b307645e68104a0af019c0fc86008f4f213441781f910751e6e3da879b03f21e9a74fce9f054541561ce806b0209414e18982a49f57095c7d54feb88763faa828c3a3061e0f52827c065020941361b284fea09710f427e504984f23ffc27d50478412191c7878f1f005d36966d28110a08b10ec1cf806705d204147e7c58f0b26177c3218fce9d470b2c751504384020952820c0931f6540fe17b83d4a07b16b40c8503b81da3dc407442338466182a81cc3e3089240de131816f086940d61c88ddea067123c2a05031835616cc2c64dcd87363732817cdd9020940b624e902b8c5218fa25dc31909752d76049825916ba0412746c21b1d1940a60b381909cef019c73b8ef8a04f10ec4284e2b859a38aa808c25920212dbe5a08b0101562dba80ec09304b24072812c64701d5408e1ff82109f8708841808fc2a0430e6c77a501f85fa0f4a53dc18f031a10dc53d501d822a39c48084433838209b6219826ca0370b4467a50199a0a0e2280bc4731b6d405631284a2a0273894140501185a20aca807cfff0501322e17182591915403621d843f0ee9402e11082fd049d40260f9800c9dff156c77f50078afa02da802cf0f0505028e11080a2a007121c25a4be785d201a45f0c43f04fd2ec65f08bb117cd400621d84fa9fff07dc25e8fa29ffb0c142384d09860234227fdc0251fb9101e01684069ff300a40a64ff7887e128a7fac0291fc90a0e5ed8e2d1b3909f613e835f05053fce77183249c2f091470b4ff1880205327f7c48f1b6d3fb621584669fd7110c4ba4fe981260aca7f3c4bd0bb53c9e1668f269fcb10040a74fe380a202227f0c16903813f7e21b81929fbb10140a64fdb82ce067a7dcc3bb04423432051c0a300190bfe17f8fb89fb3112c1f14da98a4610dc75545518aa236a27ebc44300d209fa679c2ff19e53f5616689d89a070b7c0fc8d0307893f4e1fe84f3993e13cc2334fd1888613f2073c64701cd35e617e8d7899532f4c1e88ca8999f2f2c1e88c96998b2f0c1e88c749747333c5d1832f19893f3e2808eab86c23aaa7e6c43b09f93f2e5dd8fc998d20f4462f4cb5997e0f4465a4fc78bca18b203ec43f093d01de03b807d0019303e6078c8302ee30da637cb3f065e2c5a618cc6f02f230c228ecf2f0292101428e4fc598ba319c1978b8e9f87094c127861b87f2186a7e0c01b008935c6340800c8aeb3c0401ec575094100ee6b88230800300ec000803c99e7121c75640a3814633ca7dfc6a100193ef606380ee9f77027c72dc3011cb53ee62438d089f6f0bf41ea4fb58876110c4404f45860a0f5276dc3951db53b7e1ad8ede9ae70d6c6b9461189921842500c9f3140127de16c89f68bb70e342ed4c23834a308a12fc1ef04bd351e0798d469e730e8c79c414180a23d1209bc137028138de1ac838d1c6d38ee06d8e3a99d713a40e68cea9f6736940894fb187860bac306862909453ebe09881089f5b048c46f4fab85a60874158461984b20e6c30c4f8f85ce0a0c7c78dc49f5317841b48d68997b03ec1df84f107560e2204bc12101da025c6e84c8f84b23d6a610cc8f197a068c6104fa59f4a1b1c383843f0e4935d62648d749f4f2fcc19a4fa59f4a10ec22186c49f4b1c1421e86ba9f470e846d84fa18d7a1b2423b86c49f3f15941d183d69f1b0c347c64f9d86323e327cdc1f103e609427ccc3b51f2f0d4c0884f9582ee314a7c9c35b0c293e4627885229da30ef47c442f985f23b42367c1f11cf61b3a37ec6fd059a0b7c37946fd8dfa0b4c3784ed183e2) (ReplayFast.packedGroup 6 0x1ce2e78072992332445d54bfb82f22fea648cbb702ea2c625cac56517e923ae6038eeb185d1ede04583ab00a5183e3078b948f6b308c307c60f19211ece0068d231fc11ec607580431ce50aee1cc82ba8f1b0b74848477d824a0f623b7c39f00ce42dc32085910bca23aa3a8c47705ba13a471786230e77179c6c48e11069e14ba35bc3a3207d19a61cf909a83cb07943be457385ca0f220f2c5730f1a07943d88d510f6e1cec1c991350f6a13a46c885630f6619a427184bd09aa13fc20186411b5e1ada334c5730f1a44d46c8913703be158c3d98fad0ea207943d8873b072603cc334876f083a21741c08d230b16010407590ab01a634fa89bc0e901da1e6600e80de8edf15cc3c691351b22158c3d9873b0f6a35443db84e903ca1ec41c98fad0ea210641fd87990786182469e8d771c52428c84d860f03861dba6c8cd9109c144d62b9878d0f5715646b647a18aca078a0f2c5730f1a04c42b9878d0e7615941eb83a30f4235ec3da8d510f6e13a40f281c30f561dba0f2c57303ca1e3287cc5671ded1eae045844300d62c7c3b7873b07ae0e8c3d0806b08860f64164839f09f211b418184ab0f56137c12c84bd04fe389428150658ab2078a6a9c1231aa53ad607d8cee9bcf04d4531d06501d115ce2b986130b9644dc3be45739bce15cc53187b10792377c1ae87991a9e1ecc85582e521d21e826f3ca630f620e4c39d475d9d6a07622b9ca631bce1edc3da87b10ae61d4487c8cea8ae7373c05287b5077e298c6f387b70f620e443be875d035e07440ee8c59154e170c7398d770ae5298e53187b51a3e1edc1f887510c8a1cea531ca631c3a1eda531c55714c61ecc1f88751039a44d43d58f390f4207642e18d3d1956071c39d876f227303cc82a513588ee44ca87cc0f30e75298e1f88a630ea1393e72783e29cc70bdc8504055824a015487c453f8a9214fa02ac0551aad379e3be8e630f1a1cec3da839f0cd244d475d84e10f6215243d98de722720f2485583c305ca1e643d08489203144e630985cb226f434c3ae4de789c610643ae8799035e379c1e151359cc61cec3da839f097a13541fb84031d2e13943d9854b0f621adc3048d3d1aee13fc7028db701a603a409a819d1b9d1ade1e490ab07860b2435b87989cc719a48824da9a20e181a302c5c10c0a180c6c483491cc518b61ae82eb094618b46d7907696af13c40e3852294c71cec2ad83a50cd20edc07987d907a61e8416483030f5609645ab8a630ede116c77f851f09de35025abcb57038e1dba5abc7a10e76156c0b9806b011638743db81cd16ad298e0b9808b00d6298c035839d20aa16242c7836b0bbe139c6d45133839a14d46d1423386ba087411951318c8e38b2141c3a10c8e0a0a897c07b010600327bdc32b06fa0dfc7bd421787f2085a1e5c24504210aae15583ca950705cc2354a8195062a041ab512d88ba0a92895c0070089050e1f48142a25315041c3811ea24f04c41eb508b8bce344c079908aa013010c1d38201061a411c127900900f2395a892cb0d045a32c2044c00b0012022273fc2cf1cfd448e23b9106a2430e341c78393106938f60798e3d0791447e0968dd2a23b16b40c7511b873a0e7c5144f6587263d9488ccd3d0c120f2276ec39b04b20b3421d8edd0791445e17380691856445679f80b4a227350c5ed4ff19fe2064c0a3405581da03a400e8054a223007c887c3fb0299443619480de98ff31fc24c8c7881cf0374073510b85b6439a884c59301fd2a1e5438a890711191627481cd01e636940ec83530c89441e2f38d891cc944162a68c1ca2070cfc26a5101808e01ba87fc1c71e1142260e181e0994f179c689908898570e3c17383c886bf188c31685e71b5e0f240fd835f068e0ac252fca5f1bfd2ea65d48ca7034230aa87ec32909a943ee7dc84d49ccb0adc15a834f1cc93d1604e8f45025243761ba8118a0c7121c17d453785b6424430390dd20c50ae608a811306a20d4c1b383690572362c29b4aa5812603cc552810ea1f3049408e4e4b8636392a87bcde71da943d61ad8d68a1e713246ba90f18692356a877c12301da010469950ed8726377a46dc08b11b50d360e6834ca1d7436407550e999e241ae0ce901888fb11f4835434d9b12344c1a644b18616106c22c84b0a123179c68990909e53166479485eb068e0ada831c3c903f60d7c83150e787220f22872c1cd05b639c671186071ce118ee268863a9e8b04a47a2455d838a1572770c3591dc142761ac909c9db70d6c76d4fc181763f02871c2dd09413cc61948f3099d70e4467545a586b61692315c35b0c5510b62168d62a1c3098c21a4e7d881e02dc11b809104360d3c73e82c6a1bf1564868c4cf09c1427e1c8909e9fd3073423b853488c30bc476a846103f539c604982db21a207ec1b1835f068e044c7388fe8a0c70d2c83150dd86c60f22831c09320c60ad2855c3c919be42aa49cc09305b60f2430385411a26179c2398938a1b7105427150d99eaa008410b840309c511861a5834908c1435e16d8e22869b044c08a8369069943561768f50a1a706bc0ee50d185b60f247118606a19f138c866c4af09520a92865c04501d5432616d8a409dcb0b647c14dbf9b7e170a322c6450b8114d66898d890a6614d41b48f968c0b07342e085c90c0a36246d78ee50699431e2078fb0a18b)))) (q (q (q (ReplayFast.packedGroup 6 0x49c1e3459d8a6a23722bbc12d079a0f1a1f4c41b1cb10f360e8801103a7072c62541298252074a15cc2dd232104a6098812905721ffa094c7ff000235244ab822502520f1c2b28e531a9a0f32094c0011c9625cc6a4895705c211b411283e90a9625dc094857712c23d14182888308e22fa44b481f9176212548994577843a33ec73f85ef06a61674748916c87d335244ab8001044a04244b483cd83f2084c5f241d38252074a1a8cf3b0c4e00cc06980ee85730d4409482b886a31dd41eb83a311d2255a15cc56503a70f1c0088c4c8253347c4bb81290ac215944b983c7039a220c62788df1eb21dd41e8896103960b7462f41298252347c4bb81d30572220c0e68131078d0ae60e9812b078e00440e58c9283a71dd41eb83a312ae022c47387fe8253347c4bb812903a6220c0e69187078d04a6094813311060f1c0e68d1f12ed00461d781af126100063b58d590002157c87c846d00221fd43ff87fd08762e52008cd591ba6022c2af90f908da004415c83510d7644144ac435180ce2c8458f85531fd625da15cc46d0eda1ddc3b98553230500466ac8dd30abe43e423680110eda1dcc8068b94802335646e9808b0abe00448c091890d7643ba008cd5921f2157c0768033057200447db836f0b150ae615c8955062f0b4484542b9812611dc16e9006802311b44a7893d12bd00063b583c700020d4415c8dd3021a19146ac808b0eea462c0088fb707aa25841648315232225ca008c7751ab2255c0338371079a004458e82d119e6258215cc3511ab21fd42fd87fd05720cf418b8371074a1ffc236843b1be50ae63978d590fea0f1c0e687fd05d20ae43fb82fd17810d468a88dd306a20fa407d874687d30d446e98d5901162c6407d8b9286a335646e983e901160d421f4cd570e8d0d468c68d5710f100464b9877518a2255a000c76b1ba60004472810d100100063b58d5901160d445528fb502123bdc1ec8b2108da2fd413b8be5080e09141238bb517de2be40aa83e90022167c2bb800100ce1ff421d87fe9f6b0d447da88df0e8d3ed66ac8351154a022c7da88df11093ed66ac854f08da45440338b1f1f6a45b646f88829f6b237c7da4aa591be21e21a8cd5906a2463c4ac43519ab22a941d285fb08da0d446e987770ee640342a58bf486a32a941d285fb1ab20d4417e83d917820ba42a5897486a302a4236916d06a21fdc49ed18512c10d46168849306a211b440087ff0a9624f2552c3d71f6e0cf41ea82c90a9620043bb896306a3024c552835114bd46460e682b8a2a3237c3e25051859e10ec27490b708ee1cec31b4a7f8bba09fa15cc4770b32024c15c476b9af6252c82883c722a215941d189450ed629fc4a450518fe635ec4a59051231f152c5e35051929a191446f88768edf10ec174876e8ed7158472590510ed6251447487f2a31b019c58c4c5185d231428c5cd5912ae3bf404588e70ee937ce5f482cf1be61fda8c4c0670aca2c828c3c56503cd461621d88daa30740345fa51818152022c4418b9310f22c842b3846d1f6a2c7a729cd4d12d1084e1098e5301dd45fe1d19126a2fb0c148b74e179e3e3b9a01dc35b03f20b2c10e803a91b702a446d430f8c622f6c7d183f90056385c122830f08393afe75f876d05be1daa5efc0f31c522f7c088421780fe085a8bdccf91df145de1cb9176a2f30eec1ab4d879b0e067a7f3c2ed1fcd33660268cd8a2ef0d6c19a5175821e181c1a583c4842700ac1095173825e392a72ccf8512c108361d3820c97ff39ec26783a917fe39628b8c0f30bc1147e7978f370a3d401e8489006a2df04bc1ec516d8ffa1dcc4aa895f1ef30e745ae461f87ce08a424c861f03d934ae0138d2a995705cc30b4bb782e63de20c2cbbb176e05e46558bab030a2c6230fc5d10c3e10428b4c147003e03b2655c177176d2f166558b188073187c2bb80388f4b1e94035873e977f20d403481e496f745ac8b48173176e2c640ba8bab0c2e05cc0ba8bab080218845bd8f37178a2efc197916d03ca01a44c981a5177145b60ba8bab02e610043108342a2d705cc045516982e632ac0458b1899572f0c0bc8bb6995332a465551679d3610ba7b0c6170685399609488de8a6b073429a465180ca3d822ccc59d0ca216642f5809308ee3992762c2fd1d8a3ab28b2c13103cd458e6e781349a4f139469384e0a2c3087416b82b69faf09647eb4da99b5237126d2cf3f1d050ed60798da503b20d4c2e085c31b1234f470283b4a2bf059c78480bd033d45761cf8ef4a2b70e4c8acc065228138967128500a01f163c2c985df0c86140427e8365201d455e82a83692041422e033908b0afa24d28aac0f31df1454e06980fe9bf337e407f501b85ae39521c3c39d00ce406a08cc387023145462b283d6a29f0ea41c44ceb81e633aa8a6cdd91c3d452e1a58ddea293344c7485147825e35ea8a2c1211aad40be8178d34a287007c0775141a22a0f2289fd099016d2d76079806705a22d7289ec32f09fd44ee25e90a29aeb0e5c1ad8d74a26b0fe426e5129870a0dd4186820500fe0a8a855c26119e2088415180bb049d3fe62028ff91e2a16b4881503f880a3fe2121c357048603b252fc25914be0aca5abc45b0aaa2d5a7f0c3a704020a827d3c0a522513bae02780869c230d6c1cb8fa72095173e44481f9111d08c613c84950461) (ReplayFast.packedGroup 6 0x18246bb86611f120dec0f98af71aa219c4274800907be3bec32c814d0cb6426c09e866d0ac62a720f5c3790c5e3d4c332867517260f2209fc62f05b60de41e081eb0012002c1ef870f014e1b8c38b868b01261b3409a81d114ba194c34480f3178211cc5438e71079238f430380e101c6329c0e7825d1f1216f45ca86b3029a15ac09f8a6a950f158c0cf81b303c529761bc86e307821c3c34581350e2e002c053862f14ba29be2b1809314de3e2252ec3c10d9a18bc04982db03e614dc23b86850792184c6068f8915ee0dec77d80b500ca3e82345c3c106f21c3c37187170c5e0b6c1f086a30d161a7c248847706be297436686730792184c6068a8706462b8c7c44a878942127c20584371f3600cc05c805d00ca42ec346837306ea3bea52ec3c102691c5e6a881348d1719d434a80091f12011438b868b0d2600dc34881af14b91c5e33a869506ba0f040f8855d0d421a443668673206a3ea4304869b1aee0e9c85a8db08dc71c3c31782db06f21b8c049800907be3e24076903b14fa2a24125868b151605340a98a748dc70de4005870f014e1b8a358c0d3213119d61858ec686f30f043178ed10d9a0de47c68f890d621c5c344867b1ea6181c33a8679039a3fa4342831315b919d67c4836d015207c4004800b07be04b407691370cea05346d88f5f09b62fa2358c3791da23e241b681f1001207d41ef814d150e2b547a180eb01be39ec52d86b30d4e33ac3584ad594ee3e22543c12d14ed0de61e08c4f0d9a18bc56a837903e207d47c68f8901da1a541b680330d160d741698f530546182c1898d390d3e103c54b437995aa313c31781f51f1a3e24076869506da0de41bd80c705a62a1a56aced1189e1a8c31781f103ea04b45fa8f8d1f120324040869506da0a841698ad515ca14540e54bf587821b340f8800903ea3e347c4869506da0b4c7a88f430552182407584371aee037c85b8e7b0d412fbe1d3833e97d304b40f34be58102119487f4bc1872603cc16d80931e5242448ba4bb181a61daa259c2d11d65116e22d84b2972b1b4c23b86d897270b6c16c866c96e33c947498ea284630b646e2860b1a7218242e9838d06ba087412c81f9046241d25b4c17715452d1e189808122592c961ac8d0295cf18bc1f0849308ee12441908cd2952b11dc660471785a60b6433d8f9d0d091bd638b8f9d0de929a63038f268e2704b4386471183e20024005869b1cf63efa386c56303cd1b363668683073e0e6435246f983e21bd473d86f88def124c09683df1f12374c356841d0dee103c57346cd87221b32385c12d03e200241ef8e7b0ab2037c07786f39b961392371ca691f111b361c9838d0d311af62b087d88d5307c438c8e7b0e511a960f8871d1cf61c5234cc1f10012002c6b88e7b0d0d19fe27886a48c5f2c9433f862f0dc607c419581f30bda1c3c38986990d9a33ac71d87111cf61c2a352c3bf01f63a22317c7ab0c5e1c2c366871107be1354352870d06b23ea433f462f8c5e1b3400483df1f123dcc354814d0d7a04f454a462f8e1e1a6431781f11cf61c4433f80f3168e1bca317c00907be18bc354814d03e23e241b68a5b01ca0cfa387c3bf1f1118be1ef80091f1203b41b68a8f14fa1aa40a6862f19b51bce1cf870f0de62da46a6870d0786182469e8d2c96d30f7c0ef841d09c92d1e00483df0ac6078c0e186cd0d7a053c354813d153a3e22596c35b0bc12c963868b1d87723e2257ccd3d22a92bde1bf837906ad2a961ae8d9494ff2c945968177168d25de88a83c492e70414059896f81e239724b4c56b0b7925861d48db092bf2dc45b4815115ed255e1d183d2929f0324045494b80d601943d4493d88ae3f62498c3a507a523a631a8dac91cf00a40a348e58a96137230cc21d03f2186246ec40509a90ece1d9825906d629fa441cdaf21cd1ffe5ff81f11cf51dd681a83491c651b1e1d58ddc8d6b11dc39d445585b211dc6d44201825e1cba094c0110402387409488008403080400843e9814a390a100c55f021a157c1e38201039a0ebc2af83c70aae326c0d787ee840304a435a87c48253157c086412783963782008c12912de049c10083c719be184c2e5801103b9080610088830d8e354a1e6c5631b210806093812912de1ffc71d8930824f04a44b781270eea08044ab8c2b0c1234f41e68ef90ffd0f361f4888301e61ffa100c3e9110625a41e6894b0ffe04a44b783931a62037406983a70402049c3ba86c708aa0f247b2860700ba344c2f388dd06160bd44b989610a6e024c74584731b6e25da22ac1270eea04a44b786c705e20b6c4b9845512c10fa64b483cd12961b1c87783e88c4f45ec61543e9825225bc093877512d21ffc1c983cd12960ca436380fb0c4e034c06e876b12ae08041d383e90c0e18242f38d3d01fe040c702805d1cba0d9c46e82c906160bd44b989611e9e0acc4bb821b0bd9237672b800c87d304a44b781270eea0e4c1e6894b07923b5416d83e912e51dae0338c2b19f203fa313c12712d21ffc0e583cd12961dd46988957011634ea2bbcf3f1e750f360938775025225bc86a83af025225bc09387750c1634e4176835d065200dc1e686130b96102c207897309ca24c42b190d3078d0f3611b8a97043645e44b041278aee04a44b783cd12960d74093888301d21ffc0698eb8879b15dc6e94127879a)) (q (ReplayFast.packedGroup 6 0x21e38780868183441c85f4087827e18bc00483e107be05340fe80870e0a0b6476884910e1211dc1af80c10dc208c4303910701223f6c23586bb1e82052c7a581c51f061c1a118c3c9072619f2060c47705b207c47f4859d0c0e1c0c8738e7b0e0d021e09f8087029a3b440fe80c10e4e08c4374812d0e161c9434284e901e6418484486c4846307347c48ac50d5e06bc36940c187c2124431781fd0966030411882cd071e07c40f983c920ea0d7c30382791fd201f437d86c9093a10ec394853f0d5109e6166838f0792181c2f38f01012241d40f881f30db6127421f8fdb078d08c621b82cd06be127a060c3df07c2124431782cd071e09640f881f308ee0f24304860d0ba618a4118843708ce11ac13c8e7b1f0e3a1c126825101823f6a118c62f08ee0f0411887290ad210ec64242318c5e0b341c783c90c12174c23b825909f21aa411886fb0a7e3e8421f827f00d61a2229fc35921fe017434480f30bc614ae0698d6e89670f8424881fd0a5612cc29f83e107be1c2c233453f8d1203cc31782cd071e0f243048d3d07c2124482a8fa10386457c84444b387c2124429583df0c5e0b340f881f3096641d423387290df610ec24ecccd06be2fc424e80cb1cd914ae31782cd071e11dc25983c906be181c88380911fb63e9424f44b3878218bc16681f103e615641af8bf71996334c06580c9063a2d8c13b907f04a107f61f0869f0c5e1a5c0fe8ed1092107f61668db70d460de423b87111b523714048860d0c5201f47ed868c83d711dc5768f88829b021c09f862f1f3a1bf40f581fd029a1a5c34a853f06ba1a8c79386070c12179c6bb8c8f01223f6c34684b30aaa1a842749020896707c46368c710a5607e48108710829b18bc09f80871f3a1bf40f58713029912160198232829b3e7400483df090a1b6c370835d1f123c9c30586a71a72053452d8f5f0066102c54b44858a7e00241ef8f8909661b64359814d035e1212259c1cd1f1200240f983df029a2b7456f8a81155e03242568555039606cc0c8448594fa2b240658a5a83fb3e7429f84850e2612cc37886fb0db60e3c0fe83c8896741d42b5845b0dc112167ce848483d73e7437e862f08e607ac242c69720ea1a520f5cf9d03d61bc423986fd0ad6116c38986e088b73d440fec5350c0d07ae7ce86fd0c5e1c4c23990751f3a07ac19681fd0df21b6c67584850df507f683a867a83d711cc7ce849303d607f42f386071e4e37141ae86f483fb11cc7ce84931d461bd4242859d0df507ae36d86e51d463a4c6e2408986ba3a8c2f38a68810f04fc317800b03d61c3c05381fd010e022471084730c5e0b6c29b86970d421a8c274845a811302243508707071e2d743434089811215ac1c882db21ce18242e984b28ad7388438444b39fae38847ed86c881130e4425982db011239c487381cd0c0e18242f385d30ad63f6c6458fd70d72375c1e3456b85b639c40e68a6f0dc102261f083df0d2e3f6c044868d08de110c0348b1289670b6c04986970d4238841c786a309d2116c2398fdb0d1a3f5c2ef863f2041116e1c782590c9e1cec297860706920f1218bcdaf2215021e0fe800b014e07ac1e0862f03e207cc043831f083609440198317012613e4388869705b619cc2bb8dc4862f13e416d83170d2e1c441c783590ce60f14033837b8c26303405943178aaa07c473d84f905b60c5c6e2837b0c0e184c33e9091181a11cc059806508b61aea18bc699062e1c0a1bdc31705b63714303861321223034239893500d2116c33b408785b63b1c043809316ce15541e08d6d0269021e27c81f10012002c34b87110d2a07e40438b590ce507f631781eb05b60f040f881f3064207f427c837b01261a5c34f87111bee08c46e286a30d2a183423b824d0c5236ca1bdc1fd0ad60f04190800b014e18bc0f582db07c212cc5bb854309222dd423b86a306f61c22259c3c10d3e1c141bdc135096507f62b583c10642002c053862f03d60b6c1f083df08ce07f427a837b16e616f434f8705071e24e22dec5bd202e14da2dec69708761a821bdc2db01261a5c34f86a11b6e11cc1af8e2e83fb0f7c1f0846707820c8400580a70c5e0b6c0fe837b0ad234445bb80930d3d15ae1e083210016029c31781eb07c215ac6a884910b7a024c34b869f0d460de435045bd87be0f8423382db16e63f6c7d2456b8ab20f04190800b014e18bc0f582db1aa215ac049869f15ce1a8a2b5c2db16ed04768b1811c86f71ca42b48ae70e4907f6382856915ce1c220f5c66703d619b41bd8fad0cce07ac336837b0c5e0b341e081fd08e60b346eb90750cc907f600580a70cce00240cf816703fa196c32a806b1bae0c7c5328f8886f718bc331870f0cae0dec337865519d63884338437b859a07c473d81e51b8a182469e865501e6415432d8d6116ad07ae317866703d619bc1bc8ed10ce10de61c78aa883d718bc33382cd078207c473d81e51bee19c457381eb0ab2198a0f5c2cd1b8a11dc306862900fa167432d8eb50cad04fe31781f106f204fc387865703d619bc73d81e5071a0d641bd86630ad62e4c33683c50c0e3fa46fb86708ad70eac004800b1f162d5c042437b86f207ac337862f07c235442ae8559038a19c43368491152907ae1bc870f03d6198c32b832b03e63e242f686590ce219840e681af158907ae1c8837903d6) (ReplayFast.packedGroup 6 0x155c63647018e06141202ac70300a91bfe37f8a1f07e222dc32288348dff1bfc45b8ceb10691bfe1c88c4f1eb2373c0f28a1501220b6c88586070c12441c7428d7708f211ec85190b70dfe456c41a46ff8dfe1c041f584c113252f8e0e68c4f116d2f6e8088bc3068e38d25e1d0111d1a33d239dc1331a99177623b84e9073610ec12c873b0bba18dc8244bb3837201641c4469f9e3e1a7c7ee8dba97530e8c6ee4ba785be331a5cfc025221d2e6e16f8f5086ab35041aa4a7f813a0c1c536c4871e2105d65368c3d14fe05d460c4b6783ea2d9a5cac37106ea016a580cc111602054462c4b9383e607d415f8008972307147c84b89872a1a525b3c1f316ce00225c2c48700123e025bbc1a517652dd6194914e96e7146453e4b67860e0b025b1cd4109c12d76886835695cb2b946024b5b827a3012562c14711ce2b125acc18517852c665d5907916312d5e00f8f751dce137a4b0c3a90c2e385c4b04b17962e05e45c84b359c2e36c2595cf37151a137a591cb35182129f653e8b2302f62fea591cb2302ee2caa59ccc11187205dc5714b35987205d45a04b25990a05ec5a04b1d800e037a58acba9162a068c0d28b88962b2e6c0d38c1a96270fec3104aed803e051a573cb8b02ee2e42572cf95185916fe12c85be95c732140ef8bc295bf0bc42514add920a247c21d89208a4b13c41d5852495ab19042c880fe958b04b401f80ee888b0e9c6d843eb87d61112554c2e9087621ea29ec0650a792a561728e1492df0e4484d44eb8726413c4b7915a884313ac210850086f70dec6e24a8b85ce371406d86091a7a37b2543c60918552a0619784fa94fb302c61a8175167929be1cf82e900ce10ec43d8ef894db29fc0bc817b17f929ae0ce8db694d30e7c7184a659f4636e45ed4a5d99fa3b6a4b1c3a71bb924e620081870c4124d61c9911901fd21ee1b383691c4a09fa3ffc3051c891e662c4834b229101be2bc806e8def40fc37b450388721314281476986b21782394c43b13cd1c9e1cf8ef90876019c7e747258e36134426e470b8e16138238dc3f907ee36c238bc3f905411c461c985308e1f04941eb470b87ee1392383c70709c51c2627180eb0e0f44443074705824a355a37ecdbf03b91be61cf84e706e634f46bb81031b0a13fa37bc5ad080a440a378c18d1dde004232dc18f11d600421a7c40107fa183a100c201163a141409484f903a20ebc0e58df5126508061d781d1025213e40e58201097a0fc462581af0fde351c439420184020d3c0548ebb09c2196c00080e901da08947b8465b8ac204a427c81d107a2072c62f865b12ea0b741778963129a43a417489588cb7073462d434f840202a409484f90772074458e84e10ac20154440834f0cb60f440e58c5f155a0b74177835710f6088443b465b81d203b46ac8f70869f1584440812909f211b443c843b05d23312100c3af04020d3c097800122e63d7473280e901da220443c84e301a600cc20782e11ae63d247d1887c869f1d1c32d805484031bdc069812909c6138475d840b0ac2080400080ed00661be47ae8f491f460d3c3248d3d17c61ff43fc8edf0fe90d3e20580010dfa073409484e9044a38cc299835306920d3c239870505920c1411b86f10baa35cc6898e910fe91c161dc83d506de0dc41ab8e4504451bf64ba896b1dbe256237dcf971c651be63bb86450e5d080610081288def04a40748ebb040304bc10086450eed1bd613489c28de3259c4ad847712d51ba628c8e5087970fe41e546e3884a0ff428684688dc312f46d546db82e6052c366c02901d51b26063819086570cac362c3f512811aee06980ea8d73008c88646978a321a5a359c3290f311abe00d832b009a0032356cc63166e05e461746a7966a314a34fcd1b207e36c234ccc2b21aa27d234bc3fd21f91a561ad8dc88d1b1a345ad8cc704ea3322346c68d19a209cc5b0468d84e209dc5af41db83b634dc299460f8c1e308c5c281a3173d1a2e6378b388d13427c0fd468784223af489a4683935e04f448b4605839a181209bc019026d14fe1cd853e8cff0e7c85b467d8aaa1ffa01dc395007511f617c847c89631554258467b871e2c920ffc3f303fd09b61c9911a80b30164136463b874e18ea17cc2f9001119d66eb90b08cdf0b7484a4575859e15d2336c38f1f1d199e174807c8b7f0e542df4665810241a2331c35d20ed19661d0900483ff00640ff46578a5e362c8b04655873a19541b3836520be3be232ac39d00ce09fc73b85df06d218fc28046539b4a14c2327c0f3209d18be00d8eae8bc73cdc7b0413787e6168409b45bd874e3a622ccc769190d15de082806512a115ae2ac81e68a7f0b447eb44b3854e0c8c10282a8893b123c7d3410185b20d7c77240d986b235a2031c39900c60364080446b874a13c40e38efe87c3019405a423199ae08c46654279875219fa118c32f174d07ae81590b6829b04cc725411382663bf2004cb1d0011021e07981128013021c0048ed10e450026043814d0dce14a431783e10012158c38d849108ee021c387869d0c5e002c37b8f89014e29b43354009810e14a431783e100121c6c24881ea8013021c0a686e70d061c3c34e862f0012002c0f1870d038604b436180a70cd602140498065162907f616e8598829b021c387869d039a3e2456286ad035e1b4209fc39b20a1))) (q (q (ReplayFast.packedGroup 6 0x272e50f8ec31395287e1e689cb8f563eb42ae8055139644da50ac43f0021272e098812d148a231452389cb03c9280e69e8a8693eb3f3c083456b825a15aa4e5c2e901e61c9a4e1c56507b104ae0959186933b159409981e6932701ac49a465588760ba432a496f9aee34f48ab465180d62f822aec55d0ca23e7a383c4e9107d1946098855d8aba44dc137805f10921eac7d688c501e6291409681e5134e291c4b7839f1aa2292432881e3121e165c2f4866f146643a4501840f006e318457e84db01ca1c1a4b7c1c303be259421e883f00ca32142738b41157e2b044b5c1b51a51254616e847712a1256e24c8c6092a319a48158f82907f0e7c3348dd9209d1c0e6bb8bec8d030e4c76a45bb80ca41620e9c05d14f9017e1e0805500be1c0c40d87e5101606bc89b81d3109616ec09a91631eb2067441f8db718aa11dc42745bb83a6206c40587e5035e1a044818dd11ae203ac01485bb1b2215a427a8db71b4206645ad86e50ff116ee5f28b5b0ff1074e89b880b0fca206c340844903a604d48b180fb1d3a06740cb896f133a22da0e9c81b10161f940d782170b76074a381c05f00aa3eb43e8870903ca1a0438191050fca212c3d5884f05e2213427490e70c0e182c3098d130bce362469c8c0d0cde20fc13090e912a220a2384c12d226d1b061e0810b1bcd16a60e6860503b114963048d3d14c5044623d83ea80bf015402f81110b52313c7ac81e50a4a1c2435fcdcf01220f040ce8db70d7e15a46c846bf87263ad48ac810c8a4b01542d489931c42124c7ac8009189e07946e7809101f601540ce81971d3a11244ce81cb0a4a21747bf88ea8a4b004449586bf0d82256c292896a933b020c0c98191036e3dfc81b83e293273d640048dcf12df11642788deb0aaa06cc5b1819d21c116a61e085a911df04d489b45a9913e0e4c44788ef118e16a44b3c6130b96434c434490380f2099407e8099138523be44f888f0b76085c43488b7839637d2384c2f105b628d22d4c3c3079222b416c88e11181149616d90e70c0e441c23d84790c1235dc274839321461404260915907d505760e385248223017c02a815d02160f0489b8135022236442d483bd09ea36dc7688da1216606647bf86e5039639840e09129070239ca372c08108c606422d4c3c10b5215a42dd81cb1bea26b467589aa822303cc1c98df70dca162469e8d130b861824876834b0222073448a90d313591b961d58105020601740698d6f01d6032c01f90d91d3e0a940fa845e842f0be410b415d81e6042c1c983c111ee44dc09a815d1c4242cc4f089d505b20f24304860b1a7a34e408180d31ade03ac4df8033116d05761e0810b226e04d44bf80f3072627940ae89e31b2213a42b4906313aa16ec0e586510b2e182432490ed07920d2c1a4810f055e14ba328cd3d1aee1c222ddc16708ba020481e8b4682bb25fc47b86e507262f941e3813d042e27840ae83c907860b644df90e913a90576304860b1a7a168c08180d31ade03ac4df8033081e057210bc5551a9e0d547548263042d16a64898ceb1229085e22c83ab0626359c10b82a08a7b04d45ee405f80be01520b2c2f10ca1017e7d683931aa244dc09681e50aba017c46388cb111e0bc41e486091aee1eac4648d9109d2077c4b784ff0a02312c43e81a5086e059c5c78f2d0325017e2ae812d03ca35440e88393076203cc29e8a4d05e21eac5278d9121ce077c62d8aab0c0e18240e78d3d1aee16ec3278105084216a44b5805f02ca059c617453d81e6157409681e507261eac6c881df12060bc41e486070c12182c3098d130bce362469e8d771a723034337853d09d21c2417888ef133a0984874898912a30d7432dc0371cf914f61c982f10792184c606860b0b4628dc48990e9140e14f401b840f1f6200440ae843702ce04ec32d490381e60e4c52584e912a2182469e864f12ce059c4814951a1ce435416d8a0521d228d2481cd3d1aee0414280805d1fbd15762ae83cc8e13040c69a80d3097a1c2245bc40f154920d644186408e030b6488346ff8c1243b22cac0790b291a6682783690cd115de148819481df019407f405580aa272c34c870101dd015634c805501df237c45b405581de079402a8a1f106a448434c80f30e06288417883c90c1234f4844857681df015450f91210d321bfc3818a2107860f244fa82c905b2010c50a80ef1f86088484147039d860f3237fc055143e44843048d7717e2289434c870d144242244a881e70ab242e4511469980aa287c89087031396264c34c81af12051a6638088b717e2289402a8a1f0dfe075c2e085c9024236246d781e50eea3b5434c8a231a9e288237fcbf1144a015450f8be303ca1bfc87b8a231442155462c47038e0604b40f287ab106a070c1e68b3c8e0704b40f28bf1144a1eac51184e900aa287c89088350e06386451082f121ce182469e8d770a0225bc21b895102ce064c0c7805d004a041477580f31d3a22da5fbc613181a14f25f8cbf1139615343818c1c97eb29ac6e743d78256046c1eb405597ea01548b289ca967b28840548a2312a211b4045843d00ca2cf25fac0550aca272a380c83500aa287c5f88a25072618143804bf197e237dc5114bf180aa287c7108a211b6e123c50a82d921ce184c2e587019326434c481405580aa1c04512405580aa22dc0e686ff1446) (ReplayFast.packedGroup 6 0x13c40e880fb189e3ad46e78091014a1a3c06d810d032e06740e085810dae337c2e68609097a34f427084e301fe145454681d28daf1eb43af8477035e31522c0c7bd0b021d92347c77f0f0a11543bd45d7875636d22e7c5cf1115160666f84c59b02434a25fc0910b160df4674447587460ee47c48d3d14d203fc25e805d09c20f4415385d902be0df4739443998a6057e15282a70406399a01ac4750bee00d40af8a57136a0fc446980f3039a0aec69e85c31c1e24720afc03508ea2f342fb8439097e0fc4196815f039a0ae41da88f3134644dc6c883d1098a16044cc44c585d2131456d858b13191606874898d05de31aa0afc32d0d42225443780db035e434c89b8d910b8617141e783d11a7a16c42d181ab0352323c07f84bd0276017403384e3117a102c62982a502be0a9c2ec8f55015602c413280a712bd0ed60e680db07691316174835b006e103c0fc8f3b0b0208e225fc9b907e2235c07982bb1a7a170c869892088731f043c180db07e21d5c206c1cd076900d623a85f7006a10341f8864511262d6c436440d936e0fc446a80f3057616342d9891f027306bc5fd403588ea2f3401a86d7077213a41f88f890c8a1dbc19691371b220f3c1e8872702ce04e420684390b86175c869888b18a643a4130888905420d6c177840f006e3c6221ccd770096387c33f888b097a10dc874826109c61c5c20e440d90be219476490e906b6218a09cc64509d20e645378139111a13240d786fc827305cc32282dd08ee12fc2e186250c920774869849f094239bc3478439081610340a984d709c604e437b8c00897f11dc0b986451aee012c70f867f0d1e12f425f84c509c6102c25086231b1239bc26c8139186529be42f88671d92012c23b83490c9239ba393c3b903a2072c1008fcb155a2b5417782dd06ae036c444822111191b5e1f886450e922d6c3a2403588ea2f342fb8cc107320ee41f88f89065a074489b8d91079e0f4466280f315f233342e1862521a61b5c36a8cd119a6034c0758a6f006a269460d822505de103c02287270946006c6af899a94df29bc082899b00ba314c6654cd38daa1b5c07983990206163401a8d6b134a334c60dc98f21d2266c03382e91835334e1cc835b20ae0ccc4cd81f718a6338a668c6d50dae03cc1dc83991266072c3278fcb155a00d41778357134a08844c74ccd873234f4424804b14de040c08282011336034c02e8c5301d6332e1538e6b11c52be61cc88f501b6132415d8b2d0b1a164c2d98d6b0c8606b419b904b15f1331644b8b5b10e133065e685f70f0a012c2e190d30ec9323e0778128990f020c74e4ad580ca2b54334404b81b6012a642c0fb1db131c61ac875c98df386c6a34c51873213248788ec8979b0cb423a8923825e44da2b7c2bb179a434a2aec1cd1b1a0ed2295c55d0cd111d62fb81d10ad210861968d90876f14ac714438799be18246bb85d3073231443b5838706d244f2025c4c914d100d62c483b7064e164c32184210b1e160c68980930f1a21d416e8ca7016e248c23a80e301c202d402580350add31662078ede98a7118c7b34c5185ce019c70448499a7a35dc4244c3d85ee176261ac02b05490a561cc909d066e036c4484287850e0a541c44c2d831e2e7c0c9461f831e3fec0c945f79c4217da204c4090c3d308e7718e728f3303cc3cc45f79a3e17da3ccc2bb0f32185260ec48f0012365a5f0d13f17c2138a60cc2f10d7d17de2fb8c18983710ec7e74c1983a20cb44778bff83a22ff627a8541033a04725fdc0db099206aa5f8c2ef016d1ec620c8e728bef1ec40e884f5077a369c6db8543091e00240cc8d970dca072c73081c1007e0e040758e7301a610642fb85cc8f631ec462788cd01e6369c2a18a51135e036c15d84c90b1a16cc48b8be5835e06aa5f0c0d321092be67e681368f63369c1de839915f20d646ef86091a7a2f840798e29020a034c02e84f50a82123c00487b101d606640ce837d0702016c6e84be186b20e646ef86130b9613d42a0848f001211cc30686290a86313c552819921a6368444688950dca3b944394af9877a3e242a181d1065a13d46db848f033236847bf86e503962ab46178c070f622be40088f2d1dd92be627a83bd1f12150c0e88db70332368437281cb1cc200fc7bf8c0718962f840798af902a22bf2372cf7f00ee1b9257cc54315f223c421e84c905762f8e6ec84fc97c3150c62788cf112221ac5adc0db09922cf68698a690b852be66db848f001213d41d7819900ee36847bf86e58dca0644555cfd31edd2a96435886f10be255e06d8f0a8adf15bc27f43118622255a543c8cf1f522242531c2e5093d1c1638783750e09288e27c846b0251272e079913303b23ecc23985c3012234f473189ca94432f3407f49cb9df2015204dd145013644a421746678cce3f1c5f34849873e1a622aecde303b913ee3d583cd13962134425870903ca157402a82e91396354442784e908760e6c89b813110920f24304860d1aee18a427d86e10945272e4e58ec3079a272e4e58fad0aba015451184f11442231c53181e50d02182469e85d3150e21f477d80f11df12a1e1ce904f06ce2f9a510c55d1396298c510805494c715ac5114a2585ca0b7c5024a2393963eb42ae8055073a1c240f280671856182469e9071118e29bc4644a2183ca287e6158af90c11)) (q (ReplayFast.packedGroup 6 0x44dc09a8217132a1a5401d85f3133e344c183847f04ce0f140434341852a15bc1a045b789c2138c20a84a907c605ac6164341839a03cc1a082bb18a234f42e181d7035e24621a0c64513610a5619681d10bee0a542aa8d4f09c212f489b8135042e3af41a08d6501a6036c07585cf111622240658ba686830e6444888af01b606bc1ad85b6852b0a5419681d1119e225435080db1aca12f427084e3226e10541a08134852b0cb40e888ef09f2185470f86411b5e338466f8295150e07dc1ad88af0836010c7794615897a132427084e30d2210541a0c3e309c612a4253816f06ee0d022fbcaa50aaa138425e886b1a8a217a2ebc13520750d060cf809f0d5d05ee09b80350bee175c278855509f205ec35e91471c8e0e94235808b025213942558a8d0a460a9e0d98a7c82f7175c2aa81d109c2353c25e817b01e60a9c1ac855509c212f430a83410db2034c5b180e901d604d40b8c0bf018a00fc6e88d2302e217f6135805a854f26cc7c98a0e82f723442eb84f10aaa1a8c44b8b6301b6111c33f83ab02f637ec13182c9097a0a9c2fe8ee08cff036c2aa88bf1d42357445945d7865a175c2edc5611b21175e2eb85db14aa38ec4dc45db8bae03cc1cc832d03a244dc09a85db06b240d44ab86090db234f471480d301d635bc01986f51ba21d844d28903046607e43d645db9366246c06d84c9057606bc81845d791ae225c06d895711a21af48b98e0b117e1d642c288b2878b0244161417b86b20e641e285db1c6e182425e81f71a7a175a09bc03502f604da2c2c0670d05120627880a90aaa074475a8f59021a00240328b6307ba111c240816f206e05240458b33165205dc5b041f5970a07d4765800882f7313c0bd438780d61e8a0bdc4f10aaa074475a8f5900122d8c1ee8447090205bc086814921c2022c53e413982f62c6a09bc3f1006a17dc1cc832d1b220e1c09b8cdf0c1235dc09c8c4f065a36442c28dcf01220efc1cc8f59032e067435784bd0b9a036c33f46af9a2a138c739841509523dea33fccdf0c26303447989a305b6194c5f0841b1319161666f86091a0234f41ac8399065a1e0c06d8d65066603fc25e81f700ba345427190cd0f3504e66e783bf214619fc33a84bd086e138c20a8197094e3dec7ac8e72826f0cb41df8f89026e26c406d89b11b9e03ec0e88e9d032e24640d78df5171a072c7968029127a064209bc32d1b22313c09c81371b9e0efc7c480fb1eb2161474e41378732036c7d484c906b6387c320863d0b2233842d980ff066e2fec0d6806500ce06bc09b458581220e6419688f1133e1abc4c5841b0cea3454020864109aa16142018dff04aa0c2c4ca46af933e024411282d7043a00dc7398a5f06de0df452c8ab50d5e265401084ad055104e63bf84c91c3e18f42d981390ebd0e1e1968d91189e0efc7c48399117a0d644318cdf0c1234f468083871372036c3b585cd066603fc51884bd03ee01748674387865a3644627886312ae337c3098c0d1b9e02441df8f8901f60cb47ac8e9d134a0b6c1c3913f17c2266c0158f2d219922f66e7809101f60cb43de8a5513663ea4025834706b617a4507841b1a2a135420183fd1f0a28fc8088a2b06160a9412a8c870c5d044616b821d1caa4584808825b0221218e3e089570f091eb65158a3112ae266a3b0ca13131e255c507475d85c600dc79d46bf81b6132435f472789d243d238bc41b1f091afe8a680fe8d07297407f45d7875611642eb8dfa8bfb17f402e91088baf0e0c5b282a8876b095c161424b807e03146e881692189074e2ab84e1099a0ee47c484e51c8e13e469383e31dc6092c0b7838101d633bc42e8ee91e5a2dcc0944035806a175c0e980350bee1c5c34183b514a6235471d89b68d073ad46e780a5065a07443418cdf0c26172c35f82db121607740d789a08d0726bc4b680db00ca03fc2c689170d0616cc0d781a88e2f074c2fb87170e4e0ed61cc875d06b2337c30985cb076a224c869886c8ebb23344d780f3039a0aec69e85c31c1e245a393cc4f0f721e0466f86130b96434c3b0471794a61efc4db8e3b189e23520e9c0350bae074c05480350bee0cb40e8871711de0cb40e88eb51b9e02440528c1903a20434032868f133e242406d8a2121a51a3e16e868e8e2f02a419681d111de0cb40e88eb51b9e02440528c1912e226cc51f806501b60b746fc80b48daf04d45dd468f87c211dc883857c83a700d40e985d78aae391c1dc84e51a4e2afc771456f86b20e641dac1cd0eb9074e01a85f707320cb40e881d3226e04d42b785d7039a31c41da9133081a1b4423b80d3133e1bd407545d783a204d41cc868f06b2337c30486131a7a34042e586d721a61a4438b888d0dea03ac06981030bae03c467788728deb027c01f80c51ba2348c37a45d7873203fc199805d00d607dc2eb888a8e2f337c306862905b211dc250840b081e138c44484bd211e35ba36bc3590732217c06d82bb1c0a03fc19980f106ce01740fb8cef1e9e0434433806b0bae2192347c86b112206bc06d90d30b8634f42d882bb035203c409e8cef10fd15be0e88135073215bc1ac8cdf0c12182c3098d3d1a72172c2c080f31c7638a408286d911ea034c02e80eb1ade00cc01f80bf1ba2263c691816d00b60bac2078a9704d226922c0c89721a621c22b7c8d11366246c079856e83a7) (ReplayFast.packedGroup 6 0x34c2c68d3d0b66182481a835d0f3a34543b284bd17c91c660e881350e921be43a247158dfe074409a81e500be36343b546ff83a204d437f8e210e2a157452a47158c8a26cc37c891a8dff074409a889110d61be60d78bb88deb001404486f503a204d42b48bc68deb0014044869503a223ba132c26503c91b963c28ceb0f050996313805e80b71b640748d6f01d600fc06280bf1ba2348c0b48b9500b6099471644dd8d5e138c68a84a7095234141f1816b0dc913165ef8609229506ae268841509b9022604481ab0d5e1b642628f4d1e1a1a82372c43521c20dc46e38dba898b131436cc00907763e22262c6af098a1a82357c4d121b51a865c28d86898b02fc13f8f0c896f0b2c72a4227888601ac830915d06ce404a0d5c089000a074435781ab0d4215a41c984e109ca12f426884b7098a295c4da8227123913161948ceb136e247c20e81af1f7240245688a41145e3b8c1668ca2896f12dc1c98dcb083a03ac7dc900901a638a469e860907920b9416c8a1a896f33ac25b8dcb083a03ac80480d3120a2cf44cd41ab83a21a542b48393098a224c46a88d309c212f469a8d2710da18f46b781af0b66034c0d544c5872613942058d270d620b9425b83c9112a131443746b1a0123ee445f888b10ca22d486984770d6112de1c984b68b7b03742de46d1874e43846298e168d63171c2e486291b5e128433182d91156402445a46af800a1a8435781d10ad21ac452a89b1039a24640d78c9a8d6307443508569000a1abc27084bd1a8e26cc6fe891a8d5f07442b48891119e23441cf84e1097a34d432185cb21a621aa350c0890d2b3b446db83bd0652123c6cc8c1d215e39ca2f9cc1d0a8116c6268813b983a36da044c005006a02242f983931c4204ec2d889ab149e073430281d7035e244a0d4ce2917be34f40d445b19c4233ac4d68915035e388438c805f226e16c40698d6f01d6282406586f505be2b1c5648e728b6338a42c68d3d0b6618240d590ed097a0d7468a8a0883530d2c37f413b9c42017c1c988c90d36223c4658869035e1a541e486091aee42dc09d896f1c3e10dc069887d097a03ac0b3807709c644440c8413b87260f2430485b10d36017c4c9893510fa017449e8167027606a234ac2df059a22b416288c08be7291c46286451c422922044c035000a17cc02f83930112292c4d582e50792184c2e590d31225022602f83930ce233ac34a8a4d1b6e44dc04480d301ca037c714802b1a7a18241e482c9059a289451a8221049d02262398d6f140a022484946958726074417283c90c1218346bb86291f9a12f427084e30ad2102c6db8473152919c602f8393118e223c1728967079117ce01a8005118a17cc52381d10ad231bc52445f39b6e13d44d3871503a206646d0890f0dca22da002c3f1000913ae0d585b30b8912061d08e49060615846c98ec0827704ec0c84005800a313c01a85f3043e07440f2848100be0b9c61586091a7a13ac75a810c8903373c0488eb51eb212044b28a330d1e29122f9c005006a313c2f986159eb2002419483bf1b9e03ec7ac8e9d0d4639cc02080ea8be707942f985f7872617dc02f45f3948e17cc6e78d91134e112c25e8e1f0c86172c869890e88970efc27184a7032e3d64357444198561dac31383070c12034c1b481f71aee417427f430780ce3374615427f81ba03aa002cc4f006a0c1c002821f8a4e39ec015801784f2459a002c035189e0c1c002821f0c2a087c1c98bff06520efc00b8dcf0c0e0d5c04885e7043638ac7ac87ae843f2ffc6e7827f043e03ec1df8f8901ee28c47ac832901ee0d5c10d8091143a39cc16d8d1522b61a54268895906e20dcc1f1844b02d6067421a427f81f60efc3d4867101ed087e5ff832901f60efc0e88569043e3e2427280f7145e0bc47f98c78843f0ca407d83bf0f821ea43df86710c760e9c33f8dcf0f5e0d5c04882d90d4100161838bff01f60efc3918a551b9e03dc0028a2a81ef0ca431d83a701eb341472740179bbe0f241ae82cd0f3a3ee43d7400581221ef403387210e3e0e747ac8a3f05a209643588dff14be15fc10f8d3d0ba63be407f827f04f603dc07a8441002e0012358c25905a2019c72a85e90bde34f460680ff0d6202ca235c30b08d51a8e06e8e9a8d43086c34ac3930792181c30485e70d220aca277c2cd09de3c0a348c32906ce095c37c83888cff34146ee463384120d0a216c3a708590c1e0f286331bee0c1a319c1e50be63884183c307149218561ce85f780ce0b9c3b58c2b01a618243098d3d181a42644b945f383a2373c6c88a6b0ad1173e0338aa92089161e1ba80f11ba915be38d84e28a470ca48338d1c8a3b04842c344ef9d260f2225bc2e50792182469e85d31aee3f3425e843b0a02373470281f70c65081e103834288ff10ec531446b8836410a210c4cf1b3d0f166b1841c868318d4234430780be292214ac31b22dd04de0048f0c810f12f433d4035806a021c09b817b9c8e158427284ab074a0c0c0048b6309de148c27c91730d7a11ac0d981290116147453e41378ac21082043c17b006a04dc14a8341010e167466f84730c0e0d340488555065a074427084bd1aca034c89b80eb026a032c5b38453096d021e1a08555052a07340438e1b0f31021e1a08555052a07341cc832d03a21b4427284e116c6353c20584bd1316))))) (q (q (q (ReplayFast.packedGroup 6 0x33bc227861f1aa9193e57e80ab16d519167ac80091b9e0ea43518dba8c5f117484b438780ca0e1a2f1c08b074e3cc22ecc4e90cd116ee23b87008b6b020482d455b8ab60c0c49845a9998e3a9c5af4581887a2f8c1ef457fa1ba1c3a2aec0e71a6514ae06986588a0b13c45aa8b290a322d840bb8bb3166513ae176865289a7029453641f391ce178a01ac1f3006902ee05d862e898b129437144b789f6206a23ac26f11b5114e1cd900e80730e6c7e74015802a00e2051cb930145111e1ae8b70881b0c0485543df873e193a18bcd051f0240e201ec477007a33ea187c39f1a7a35dc8a9911285631164132c30b11c63f820fac4d307c5043644185c88113096425b403587be07d2017cfff1f99001601a800501120ee40178561021a0ca43188303046b308c27241a98ac20c3c26f410da2e615840f284e11c1612f408681a91a8e03cc35e80551df23de42c78583046a391c18189070eba27f211ac9130eba281a0d4c10d0ac2138425e86bd1c1601548b981e510d222b43ae857f1aee387c0bd88c8821b1af4705917303ca015408680f31df2163c2c18e21122a1d74504410d9c26232a017c089021a06a426784bd000a00bc079823504ca351c4da8d0f07723e2448e8249035e092c1048a2d01a60e742da426587723e2428284cf097a00bc0798a57136e0e7c687891f049206bc10480d30b6908d608680891a1e00140178235081a1574069812f04130e846ce820901d509261d0832907720cf40af8e72846b022408683b91f1206a428284cf097a001401780f3049226e468783b91f120e8449081af049628c41ce82350b6909261dc8f890a0a12f401780f31a1e0ee47c483a1049608d4124424b877208f20d4c08903520432124c39f09f2040c53485930b86190c27e8fcd15ba434c4cd402f805e343c1d081a9099e08d444a84bd10de06bc27590d2847b03dc2de8d22805f343c1d081a9005e08d60698d9d01d203ac09782098c8e08f4022402f89a212f41dc8f890a0a0e7c27c83a114d2170c2c08e1f0c82164407f810300ba03c437b832907c634141c4826b04ce003473980dd0c8e082401741a987720e841948fa309c61c6c12441719a4603da0b5c55721a1057e0978ffc82b70bbc10e8e55056202ac24a8234821b02240e98035000a0224086815b02be0ee47c48505149e03cc89b812f03ca41044e58a3682bf00d40448005021a056c1dc8f890a0a057c3228a4c82bf0ee47c48505073e03cc89b812f1b2207941e883cf0b9e41042dd864520b2015451c820100ba314c2ec415b81e60ee47c481cd0a0a29345279137073e24544d68d91025e0f3c86983d103ca170c2e78d3d1092015408181050402314c069805d054a057c875410d918e23241cf8d1f119613a41dc8f89226e21a4447812f035e434c0f2852b0b8617143b786fd0402168c02a84bd18a6138c23a840b034e056a044c089021a15548688089021a1554002803504960e4c02f826f062e03cc2708d4f1d7a05ac0b881cd0c0a09940d481d701a606bc07480eb0d56032c06284530d1905c668b831701e613e40e886a902e224520b5c089021a00d4002855509c2353c18b80f30496017c367898916c6114c1ae90ed0c1234f482a8a79038e05ac30f43178496017c1378555111e1a6c2708b631a9e21a422388ad1d7a06bc65282df193a2f446498ca304ee071c4a78b48849713e40e886a5134e2314079890f02e306bc2aa84e1097a2d8c89b8135042e01541ce85b501a605c4075410d8112001401a824b099e149c06984210ce2138c205810d062e131471481a90b1a07342d186f912ea247c0d7813d02b51316210852701a613144db43178a4e034c1c983171c5206a469e81cd0b86182486983c90cc60b944828df112010c5e1c985a90726149c0698e291a7a18241e4866305ca263c6f8899a821b0ea426784e30e3639ec194810d11261be44b088810dfe21b2124cd070839043629380d303a210841d484cf09c61c6c73d86f9021a0c5c20e840b03a20924358813501d919c6125867108421b9433884210a4e034c37c8961081a1be41d484cf09c61c6c73d832912e2246c37fc41d035e04f45498d068dcb149c06986e48df30ea42678e7b03e2071c2278ce48dcb10344d9467191220ea426784e30e36149c73d802b03e2034c43590d30b8610746918d3d1be233bc07f88b900d621fa125c6710dca0e4c6fb824b135229340e6860503ae06bc488424b8dca19c46fb805f01e60e4c17283c90c1234f482a86130b96181c0e886f921a6099471480d301d203ac08686ab038e092a37cc9ad12560d3429a86f5812241ca338c6710dcb269c6fb8a49118a073448786c1835e3132262c1cd03510c5e17289928113001401a81d1011204d437a86ff0e2a388426283170dca03a406980f30726074431386c10b1234f468986090792377c16d834b17be043c0e68091214e28c2372ce2103a204d467586c11a7a170c304910b03ba40ec7dc89a5035e243218bc0050112074409a8317112a1be44374317800a00d404486f5098a1bfc38a8e210726074409a80e901da0374372871903a204d437c80450cea3ee4320831710cd1c6602286751f72190418b888c8dcb225c37c8870898b1bfc710839303a204d438c86e50e3e1f0407486c1039a034c69e84c48e3f074467580e90d82) (q (ReplayFast.packedGroup 6 0x18ac4e341b1841200144c380f302e627c40e5839f0362279406d84c9020e164c32190c31fa227bc35e89d2836300144f8839f041203cc0b983a1036211c468589ef087a09c43ca8f5d067a274c236845316a214ac0834271873e00142e78bd916360a5c4e94209800a019403587951eba274a0d8c3b901e605cc002812f0f2a01941ef858f0b2616bc32181b113a61af44f7843d209620fc0be81a309ce178c5a141b18886114a0adc00502b6261c7d6889682b7012c002815b11a23eb44f5415b82b6157c0d8839f0aca12e427d80db02623eb48bf89c3117e0b240358443007221ec79541b19f5a235a0adc00507e2229a025c15b009608240d889710d8624b41d7851f00220e7c274827101d244dc38680dd065225b4006816d0aba447c04c8903128e067c4a9840f08e60b8421d902d0a01157607987712076162c0fe895c8a3f13c40e285591d863984649851f1a4e30940208151161909c609687710d8603cc2cb84fb04e238644b6904503fa254c4ae84bf877608f2138c12d0ee20ebc0ef81f309c209c458084bd1c3e19042c88ef912a612062de8d31008906c6104804b02b603cc00281c31c3212fc14187ab02ce3dcc78a8f89090226bc3bf89b1208a312c61789950362314c2dc82ab18c512060e180f30aba1eec2cb848109f51576079855d038615bc27d80db0b2e2e3c79680df00521bc22b7c0f3090208f45148f7905d228f462f8fb9064912061cf84810c821644081810501a601740758647218915760e18a510f72165c27d84810c82164477c823d144d12fe0e18e1901e61c8c52982830f7a1eac52a904502ce18bc5154481873e13a470f8501097a10dc88e8db0850704b484442098096056c00283c704120014373865284cf042c4774209800a27ac4c080f313d20824125c59713bd082600289e913d60e7c373824b09c212f470f86410b2203cc104424b8ad20e7c07984dd097a387c3208591041334b4079810b026a040c069805a8097012c27c8129074a0ee42ab8f890ab9012e0ad804b01f315947d78d90809700141e3804b130a261c07c897f04121de47ae812f22e6374c4bd80e901da260c476897901a61692104c005130a03e41cf80f30bb6260c0fe85cf12fa25ec17b90e912f20bbc4bc80a90d9615bc47640f981f2120410440f9800a1b2c125404b800a0f1c02580f904ce278c06d828313da12fc3c98f5d025e374c4e880ed11fa27142d2c03318b112fe002826713c6036c14189ed07723e2407982bb0b12163c68985e70b0619bc4ed91371b220f441e785a513a2019c1748585016a12fc4e245a5800a09848748c53138a30f4150835b00ba07dc3004283800a1af42b091731aba27443c985851389099e079800504921e4c19d89d11ef23be44ed858f1f72160c4e2875d11f903e6079839f01f21af42b08d5d09c212f470f86410b22040c06980eb0506176a07cc0f304ce169432584e9073e113c2cb805503ca10ec097850101f203a2325c39f01e6113c2cb85cf00a916960798f5d0b4a17762cb81e48b4b3d741dc8f8901e6001422781fd0b2e275417b90e9137e0bbc4df88f70adf00dc6298aff1cd60112227c00513c219642274267867608261248d0f07420ca41dc8f89000a16943c4879103921e2c7dc856f09a234141f1826704120e2406e8d228b4b0e84194839f07723e2407985a50bba3ee42b784bd09a2387c68283e30c82099c2c883890206348c06990248adf0e842b78a648bbb0e7c00289d90b9e27222d2c0f3000a3de40fe89ce86770ee47c4824a81f3190406980f8809700144f8833b0bba012a19dc00513e21584025c9ef0676012c3ca433b800a27bc1dc8f5d025e274c07480ed1ba623fc01f8b5d138e086c170840f0b4a09244f2404b873e001437785cf13a6012c12589e4809703cc002917100962cb41a5833a8bbb03cc00286bd1c1645cc4e989c70f2a3de44ee8b2d060618c44f245978992113e8a682ba83fb07f423b88750cde0d4c2f5864d1cdd0cee2cb89c7021e21d40488cf113b909c61d788e701ca2c020e4c2cf0bb9056e0ad868d0d22192c2ac81c915ae2b647d688910d3a437c27284e10e160d5c4628d8301b6113c7838ba1197e22e419d8cb103f209c4457823f19711a460ad868d000a0f1c75a88a08d1b13e40028129074a155c2af823b0d26157627881c71e2d056e002815b078e1574325cfad10fd15760ad8011000a0f1c2b28faf224e04c41ba80011e7a21cc442872710f9112e25e83478ac6138208dc11b0ab9056e0ad8167068e070c22588cf0d3a0e7c7ab87531c3223342e788b90c5f314c30f8587985a138a225c15b1f5a0d1e00289e9130222844f58c4f1b9e3d643c7809113ae18544ef8d911d92012c2b4819d08960d1c1ad85e909b640444e0862f1399056e0ad81c30f41056e00283f1110e2294453839f09d2161c2ed889f226e228c764812f06920d6c3a5815b0a5e22642e7847308ee226c80c889c8b0f0e7c00286930496343c124889b04121d2c03380d30902228c21d82e9155227d2187c4c91c3d056e274839f000a1924325864d1aee34e42f58d35097a132444f8005073e35dc28081a9114610ec44d8d6311323d743a5863b1f4607dc1d083291a7a1a4c1dc830f0b0e1a4433f815a8ce3132402a4659930613244f0415b82b62272329c1c702ce) (ReplayFast.packedGroup 6 0x1d4c4678065073e13a435f84fb00b222e42219061044e173c43d81f7119a0b8c16888af0e2e230a02cc1230ea6233c274806506520e9c31d80590b7a138425e8e1f0c82164407f80d31a62432a02cc8cf02e6077c2b188cd087a20fc6318aaf01e20d02014c0b90072012c00289810052273402c80971142046400289df01b603cc795858d1ad63b6c4e0858f0b5e033c4f4806b1a9e279c21f88f9027a05f208cc005139a033c4f48005139a03cc29380d31e56163c2ef8e7b005607dc267806b073a1b9c75889e7087e138c14083f904ae09647868e5b1b71025e00286e7012d033e00284e922ba19042c88c4f2272228202cc04b0172001401489cd00d605cc3c7808b00b204d458d8b210396145423a843f0aaa279a02cc04b005202e4002803900b2277c46f80051302036c4e6806b0d0603fc4e085890b1e179c2c185df000a1e3c035839d000a373c7ac811b0122275c4f382d1083602cc0198bc280b302e40258029019e05cc4b084f1077e03ec5ba83a9065205cc0458005139a01ac3228f5900b2141428881c0819f012c0b98029011602e4002878f139a01ac01c89e9039613a42218b5522ba2d442b48641095a17945a6853f05c6275c29689c0805302e401480cf226e001409040cf8172001406788a104ce00a408c85bd01da37c402240298172001406788a101e604641d589810dce012c09a81d313be036c15d858d0b66240c47c813d035a374422f800d0b2a12f40758ce500520a9a0e9c0b9000a033c09a81218b7a1b9c481800c819f046405c80390096033c89b80051302277c06d81210f1e019407f858d1ad607a40e9421396aa3cb45d041d3800a0e6427881d31bf612f4266833506b627045c284b083d300142aa81d393ce046e00281210f1e373c7ac80910d1e275a067c0b9019e0014373811a819f02e40028119009605cc090878f00ca133c2708005024225841df898103a6033c59381e916a5074e2888644823302e40028981007227a408c88a101e6092c05c80050b7a012c0b981cb0dce18ec6828e60823300e405c800513d22604025811913be036c18786410b22313c077878e82330efc6e080b9000a16f4025817303961e3c032821303a62c6c1df85e31d5e0462109c0050b7a05cc0e589810c76053c612813d11f1074e05c856907d206c469880e508d506c619483bf1ce502e605c80f98abe03e205cc039009602e40d8817b82d605ec0e941e983462d0a0d8c1730396084c0d8892302e6072c12481b182e600140d881e884273d7435e80f3000a0cec10987790bba1e4a109c0f3000a084c4c187071309084e0328173039603cc002821313c6036c120cb371e5a2e3a109c4e9107e113a073d14d07bd02e601c804b02e6001407382131af6391c8a38557024a0b243a58887113e01941cc80db01fe16342c78d6b0b0618a412088a3017209940458b4084cb0c2417b8899113a0d6c23b8333045a438a120c0050a361af444c85851135084e0738173000a072c1f88887114a227c1cf84e91d92132418780db06920d6c31b864111323624670852f066e11cc0fb8213114611dc44e900b19da40640208aed1c9a11b47a54213a2e606c20f4c08b020e11b45a881e9087a10fc4e841e993da110c4e741b182e61af42b0808b020e2d52073c16b074205cc00281cb07e2229427481b108e203b412480e71a1e090402241b1800a22941cf8173025e1d2c03281b10116226c5aa85cf0ac2228a0d8c005114a0e8419483b902e61af431d88a3087a2b5441f80d301e234c41a0889905de32d20adc97b03f225e2083c00500ca01ac3c440cf89e2178a01cc04b000a056c0d889eb0072156406781c503d1033e00289eb0ab226cc025812d038a1ef40328b5521a213ec7968cb6807300144f589b300962954109803909f6036c26480cf0f7a1c3452990c30c8233848bb8dd3141d033e264800513d616043868a528073012c0b9800513d629541098265067a1c342368a531456110c03589b301e62c7c0678ac50071033e51582c905c2033c5074039873e00e408380d31f7a309a19ec173201218ec1d385bd029e1c3419e407980f22af219eca53141e26cc19e891b027a103c20e8c1e867b2954529843d065226cc0b9891b027a302c54881b506810996194821314aa00144f587231366012c0b987bd00ca0f7c132858f145616bc31d83a70b7a09c4529843d0b0205f40d18bb884e3158c5908a8f010a3414029421394aa00144f589b301e6012c09687bd07be164c32182651456084c27d90c3165a294c6eb8a0e84cb0f7c2c98643000a27ac07990451fa2112c529421394aa012c00289eb025a1ef41ef858f0b5e019439189b30c76084c529843d02fa04f448d42138ac605cc6828b411582178a104c5bd04c906c607981730362157c09885651a9a3e7c27d820904e21e144dc899b223e0534221898f042611b470342718262270c1648d4d09f63e7c2b2855f02e6036c138846d067a447c8be845314ae28c45098a43087e16fa229c0db08a601ac79584430071114e2648a2f1c2227ea19ec1730f82252c3d4808b08862d82138c9c30592353427d8f9f029a17ec3e0894b0f521e7426484430bf108260b980a900ca3c8a0d8c0f3000a261c10481b102d6391c8a3855713ca0b243ca8399020a163c2c183e10126277479c82fd13a6))) (q (q (ReplayFast.packedGroup 6 0x2de16e80b6846f0cdc6ac86b7077203a400e910d1ce502de04980b70afa160c22985c70a3d05f600288090572204a051c5650782028c27c854700520f3a051c0a3025e3d7419b80430aca14b44108803102a205c2a5882309d20524074863701a6179c6ba8cfb096e057c40c40a38aae159419b83c1046e05f42a580290e66208c40b843b02920ba431f86290fba127c25184730482103c40a804105fa028a0bec565046e0fc40be423787821414410417d874615940e5833700660ee429688030e661f242a5882309d205f41e882370c8e157211bc4b7072e132469a86371a26179c337881904c243a486c818a82fb208c39983a30d6e35641ea8241103205f440a82c9220e087432b85d5069208dc20787dc83170a840c582a28b0b227c00287d08b031d2c002872a8aff226400287ca8adf1e1c0028734889b11cc3ff444b9d0a188a209c59505490cde22584130aca11342968337079f155c4104337889a1594296854b1046200c3e487330ac2207c1dc80ed079e0cdc25b80eb01ba15760da83290cf206dc1c480f7001a205c134875110310cde1cb84c91a6a18dc3208d130bce3384337881901d6034c19b917703ee402c40a452d878214162a580288a03159445144b99b6e373c2398e38889b074422684f9039612e41dc8f8901da03ac0da83d101ee314c06f8f2d186912e622584b8805f35dc01785048973152c226850107e20e7600284b9073a10ec28286410c7e190c67086290b9614ac3eb87c70e561f4409f82e909921f3c2518b89081635e43e54505800a05247e688130992213a1cec005107a1f344038055039a0e5c35d839c8973001428284b90b8614b43e3853fa1a61f0a296c4b90b8614ae0ec851f800a073440990d30fd912e60028d77005e05241748742805f10ec6bb802f09711416002883d0f9a201c39b81cd057220cc7dc87e1049606bc582450183a200142b0880f10720c3c26684e787e21f4a266c54b000a21641dc81cd0fd206bc6678ac305a20b8c1ab8843044220b225cc5d31aee3732258c47705ba3e0a0a4c43b029111ae21d8d77029111362ab844c88a70b74711444d800a1134227c3f10fa911360028811089600142a5885b039a158442b87410572211407687eb036a0f440d781b7192e2b0c1748ba91075112e09780ec88270494076439d89d243ca1cccbf317110d1e0588b1085870b0c1b883d4845f08bc1a343879402282c51382cb14750d1e6598b09045a32b2109c9f304250cf659b8b6b015a317a19dc00513ad055e6308c4b02ae2bf2009c013220101c60388afc866b0314782417f80a205fc766407180e2317a18fc22506490c3e39f80050f210bde00f8fdc810b05cc04242a986ea3a92140c8fb000a1fa2139c9e7000a2142067c135019d08be1398caf045e2c1a139c22904562c2a0aac155183e2bec0ab8c1282ab05540a88153161505566468155160501d63278b3680e302bc5b5402d804a00b4154400380e2000c03a4271824a15fa10ac225042909b63fa82cd0fed099e6218f2483db12542094073802601cc0f6406d845209cc1f3806c84cb01a441c424b8e6e1f8401b88248493089418f4241a0fa208a113d1251975084e4fb89ff05c2285a0f4c7cd0f9607e43e841d3907a07e4418417d8e66024c40c411b823627a20a4c39b216d04e609c87fd1072110c42b4139827204a421f883a827310f43f8404b8096294450a8a288243214c813883682371ca44e6404b809625b421d895282332b9c5c140f5825e374a078c39f205d033e0c28bd881732f6409c8bae809710f42218a26807334a42364029807200a47ab8029007204b402581c50e1a1b640d98abd02e6240c2368b5880b33dfc0a44039805202e4025803900b200e401480b90096437c27d80db0ab207141098065070e19ac1d58b910eb611346a0405982e61dfc03280cf038a13c402c8023003603aa067c1c5166d01660428051009e070201cc029017200e40258059019e0e1c07880f502421eea07ac0f3070e13a409087a322ba03a432080d30b223caa078c0b9005203c47d688ce81e302e4067826d00960e1c02c8029007213a47d680e90ea622e4069915d0c8216447958aa90e1a2332067c0590172012c0b980cf13621c7407680e9003a443457691371a4624641d3863b01ea04f453a40cf805202e401c804b01e2033c08d877e819f03c401c802900b2012c0b9806501ce046425e83290b7a0e9c31d84451ac607c413880ce81e300a405c80f100b200a405c803900963eb407680e9003a44dc34e84e91a4603dc1dd88c30e1a254446640f18cd6354c3a94059805202e401c804b00b203cc078838704da04142c9864302421eec3d184e91de9048613680f3020a163c2d78583024226c45148919027a05f43ae843f141a375c528412181e613a4073883f20c212f41a38a2681e3012c01c80b900520164078877f0f76046e079859709f618ec2de84e9073e19ac08d87b90cd219042c8810301a60034698912b01d5046e335831681e3012c01c80b90052016403280f109f604644d880db1b22077c12041198072012c079802909f602e4274883f0b2e0f344d740f1809602e407889b10e3a05cc1d380970b7a24640b8813d152103c631d804b005200e405c805901ce12f46b18347019f107427140978c2e2cd202cc1231122) (ReplayFast.packedGroup 6 0x12ca138c09107260194178897682cb03cc0b241a9839a06a2125c45d01020c4c15442419ef639ca11dc21d014508d65928c1083d30dd46ed41d9839a07640d4c5c10c0a344c6c4836306c23e620c5c9f1000a216a0bec9e308aa276a0b5c0a50e7105a6627879482bf0d647b641158722352a05bc43d00d60b9473a40a39bde111201dc39f0d02182469e8d770d3100be68f802f0076079c098803b83aa00bc01d8069825e3bf414a8d26807702dc051816b109e00bc01d88591c8e13e4125833709ca138425e8519038e1d0c16483b9011604a4034843f14ce17e47718830816f02dc01d80a31c8e13e41258337005e05ac0e384b7072a207c399808b025201a421f815f16c20bf48118ed3102902de01d80a3005e02dc187823b0b02391c017913308ee1ce417e8d268077028c72383030a36092c01780b70ade1ce408a803b03c904260498e230afa042205bc0a3016e092a08ac4cf0351042603480b4816f13e419b802f038e022c1cb81288147092c01780a3016e1d043998743061e13a40a4813f0c6e1ce46c483f10b0207340848532816f02dc051802f09ca138469383f721f504262398ec51a4d02de05183370212208c42d8859108e0fc43eb839d006602da084c0a3049600bc08483f1022a207c0b488190f9205243c68636822b0fc4017824b014604241cd8337022a0b241cc81cd02fa388c31b8bec822b092c051802f02120fc419b8631079e04540bec18b108504560e6839b05a204fc711880f109618dc0be41099042215c422824108ee09c40488d9b0ae9028e125802f022a1d043a181090e720c0c70586310ade0794051873082130cdc01781e9062a15bc01d81e502120e84226872d0d3e2c0201dc4e509c2102c25e803a83d318c470581e50ade0b2c11a411584960cdc0178115104607a41818e0b0c62205425b82e3046b07e423841e990420e6c017881903d20c5440a83f10f92322c38185e883d300bc0e94115805e045418181d38c62364208ac24b07a60e6c0178115108e0b4412c81d30fae024c63c83151062322c2f78c0d1d061fb20e9c337005e1df4138870f062a02441d088311caa213c40985e903a60d6c2648e5e822b092c1e9839b066e00bc1f88e0b03d2114c11a81cd1b2206a425e8d351ab618dc1a98d130a6a1bd408a423587721f2c3e380a30fa20ca411a40a38736028a229c08b072e08020f4c24b07a60fc47058453066e00bc31881e9039a330a229c2e305a2209a0f4c7cb0f8e16140f482e30992331c75e8cd487a7092c19b802f10b6114c181863107a60dc4679882f0f4e0b8c238c687198d114e42282d107e21f540e68e231b450e5e0348b408497092c19b883d066e391c40b8737005e08ec1cb87cd039a0b240ec85c11c4620cc2ad8d26872f146c17e8396849700bc19b845300aa0e84084863106520ee440b883d024a1f3427281cd1dc611341258b0e88a70cb40178d90889f0874645901d0bd60d4c3268e32889b039489843cf800a14143e94241800a09040ed439988a61f4a1cbc0050f9a20e415c883282bf207c0af8818866f00bc67387d91a4d090642282b9046d08e6422800513b508de4f6800510ad076e45280050fa907561e0802882d3090440f415f84b211dc3334159887a110c45d402f8ac200ba051c4c9073234d2017c02f014600140ac855710ad05660518005005e139c01780a3000a056440784f90aca072c1d083370c8e1a141dc81b5001a05a40af80431eba04bc34f85230d9211c20afc0050d0a0ee418784cd01ee20e20acc3f1005e028c002884b005e028c002854b10b21f4c0e68397101e132469a8643046e1fa2051c02f0aca0f042a580290ac2207a017c557005d00f65c68c57034e3012017c0a3066e00cc0ac80430a963d74002802f1022216c41d844f0fd620bc0e681af05c2103c0ea803d0b8a211469c815f109a1e9c1ad8238805f3d740028e65079e076c3e187cb005e1f321e7c005107a1fb4418802f88760b84207802f2029076e0978f5d09d207340ed830502be0f541b8838b079e052431b8d89089a14ca1e7c005100e1f8402a81af099207546f18d3483b713a400281db027e052440487e30c8608de0d78de483b7001440388330fc211dc0d781da82b31594051833702b2152c11b844f079e0fc42c0444f800a113a1e7c3f1000a1f1c3e683cf0b8614fa282c0050a0a0fc43eb450587e2114e00287cd027e1f3a11bc005046e1cc43a087430e6e07340a486430b96383c3964237800a08dc408885b1076073417487eb035e333a11bc52b0b8635dc2e08d891a2600cc05b800503160f3c403883d09d2073411b86fb01ca0d8c88986711a690f3e174802e846f44dc7dc903a83170014419884705d200bc0e68d8e82b3152c2b280a3000a0ee411b812502b21f5433987d70f8e06d43e190d30b8603dc6bb8585072e05f62648d3482b3028c0028337006605643a0885b016e073489981d9108a11cc2e390191cc6160c417809117e10566051800502b21cc43a181cd036a1cb489981af036e11dc5618ba90e71056619b823701ca028c019815904c205f48358ce882fb0e8c11b83d10aca072c19b8033014603940ac826103160ee40da81b707120ca486c4159816e00140be8847039a07642e085c30b8a344c6c48d770b461f8c37d81af06c62e5c0ac81a71a69)) (q (ReplayFast.packedGroup 6 0x8842c5899915ee0e0455a80671df6253c53040099aa213ec1ac83930026377c3048d3d02d20f7c0548017001224bc36981c302ce0304031c4e3185a0fd4629885d083a327c1c080fd1fb6162c0534009801213ec00980f301c60bc41ac83931bbe182469e83df0c1a18a489b8d9103be058c499892709d2098417883931bbe184c606860b1a72181c6c48927075e025432d8924801313ec00980f301c60bc41ac83931bbe182469e806307be181c00291371b22077c0048ca703fa07bc36a80e080130024494899102ce314c060858682d3005c44980170726004c27d83591bbe00ec43981c305e21834314816382ce0304088c4e308163a5461640ff85e20e4c22984711d061bd400840e385e20d641c98ddf0c12174c07f40e19a26435c653887504ba073c07180e112d103fe033843b1d5603fa04ad01919e211cc04880950a5d03fe1ac83931bbe18246bb8067087619b45408ece812b0d4c71f40138f560f3427d80951c7613ec04a8cdf0c1235dc6a887090f0a1e0c32f865d0cc21e042ec80130ece1dec0e181670182138c61683f510ba10741c0858a818313541fe861e812b13ec00b87090e92036c6a8875906b23b243ab85590181004e1bc80f30726337c30383b1064e13a41b586091aee140c2ec8d011b120d6412e847708aa096c7378095002503560d18b7881834214270401389b2135c2b680d50af63adc0098332806b0bc48a04017802e3eb400280ff0182388401a84f10aaa3ac44c389e501b62a2c4e981631bf63f9c4e340c181f603fc0548fad077e0f04002811101823b446fb811d1b6e343404884730436348415e842d02d227b405989ce82d3001417886810c0e179c15b89db0caa2722060c111065203ec07f80171f5a0efc00289ef02fa0ea4267852709e20e2406982570d02030430489d31a7a05741f241119f5a00140888df7099a044424e80051f5a03fc0888df702d2017c32a89e282d303ec0028fad078203fc054811d01220bc43408613181a0f841e386091a7a181c2f38db708e637dc76883bf02d20e5415a82b706ce095c10d82bb06ae25ec1b78c53052905a600285048223005c7d6800513ca3eb400b800513de0d640be80ff1f5a001475a8dcf04e20f1a07fc0171f5a001407f84ef1cf6149c13c8df7005614743ca40ff802e3eb400280ff1bee05a207fcfad000a313c0f2879312ae1de2060c3a9072630ac17380670c12174c13d81f717620cfa00bc0c1022214a401a83a9208e005a060cf59018217dc0608cdf01fe184c60681111f5a00140d88eb51b9e0f1c04883e081df036c07741b19f5a001416d82f11a9e27620b1c41b0aaa3a02060c529018104467ac8110829f036c7504111822200147d680a9097603fc75a83c707260f243098c0d00ca373c04880b482233d6407f84f101f614a47d683bf072600140608b75189e095c3c3878b1ea6181c2f390ad1b9d03fe294803481833d6401a84f11f5a001462781e50f161de406d8eb51b9e0f1c0488cdf0b9a115430484bd0f2234f42aa80ff1bf6041a01ac17d1f5a0efc1c9800509de00d437789f1130e03ec4ab89e50166274c10689dd05b634341e4821b0c0e18246e785e71aee024435182b31b7a0d946a140b38726110201ac4ef02fa3eb41c98005006a373c7ac809102c61a8c06089db05b60f2430386130bce30340d8841b1a6202cc4e840c1806a373c0b186a301223d642498fad072600141198111044a106c698830713921b7436f82db01820f2423d84790c1235dc85b90a3097a131c2608633040e0f6c1f5861d02e610440e5814f17390c1e6158337060d04460548393000a12ec1e486070c12179c69e8d77216e428c25e84c1068636f40fb830713921b7436f8111137508ce01a8dcf0d4602447ac8fad072600144be82db0792181c30985e7181a06c420d8d3112f602ce03380b300660e720d8cf590361058e6e780911eb23eb41df8393000a08cc4c289e30dd61bb44ed80db19be0b6c2e68609018212f426584c31a7a11ec23c856d01de16ac1e3816302ce2a7c68a8e728467373c0488f591f5a0e4c002823313aa017c16d8c2b00ce181c30486130bce34f42e98c0d011225cc4df803308360e6a119ccdf0c1235dc4ab8dcf01223d642498fad077e0e4c00288ed032e0e644be82db19be18246bb8e7312f22a7c01b823306f60fb485b433783ee18241a18d77227504467ad811106ce0cda282c97d12ae276a277cfad000a313c3bc879312ae139e30a81e4870f0b7c78d417d9f5a0e4c00283871b9e3d64048800902fa27bc4f8898713ba1a044ab86070c1219544f285e71aee274c3518d311b7a271c25e904d203505f67ac8dcf01223eb430a8005099a001434082f102fa181c89184e912fa03644ea44cd93c2260c4ab89ec870f3eb4002839301f6373c7ac914501221e2c3ca83870f21035606a906c897742944de44b385ca0b6480489c888e30f0c175840f20dd114e1c982ed17ee14c2226c49518ed0f9607783c687a70ca44b143cf906a05221cfc41b09750e1e23b82d901810be616786b482130b4408442b185f20ac2109c213070d07b61f281ec873b0e3c5ed439b85a22f0a1ccce0b0ce90ac62de82b0872f00bc6544395871e13ba1b1c02f1f950d860178fc8866f0e7c82742cb814a002474d42a989ee24da14ace9d190e) (ReplayFast.packedGroup 6 0x268a037c0170726011c3b1891d02ca21ba023c13d180d00ee03181b70076077c2728a8d1582011a01dc32900c603b45768a7700dd0026004812d007644da030c137033d002627c803b0012018c03080b71aa2200205bc03b09f6337c3048d7709f2002403187ef0992428a030c061007613e41e64061807613ec27c800900c6337c3048d771aa2018426490c304e1018603086e1022102ce6c881df226d023e7a5808f11d502560ef81b316b101be0d981b516b22dec6948c9080c307f44074047836606dc2f18b22807700ec389806300de00ec2b18da7008e200433b84e1097a06ac6eb806080df00ec2b18da7008e158c27084bd00c606ac6eb86d903ce04b418b806112b202cc3bb406180c60c5c75f88352145011e01d856309c2018c79b81ab0db2079c09683e300c60c5c0b7808b164500ee7d684f91aa207ac194839100c6011c01d88d511262204436813d00c212f470d84e3151a0a0c23681591176308454c90b703be090c32080ff116101861c88e1f0c8218f46d785b3035a034c074812d1bbe439c3aa835d012a34c4458403b9aa207ac023839100c600ec44280610c1235dc0a490a310f212f414184e280c3018c34083c30e8e447c43b403b9aa207ac02384f90722018c01d843d00c2138c2058a8d050601bc3a4911f1f622222037c06308da30840d98ae5181e068c60540618076354425e84d1209619046d786d921ce01bc17282d900c222fa037c39107861b6487380fd05b201843a6911f1151018619485bd074e0034691867f12061d3a023cd5100c6011c0308975125e01bc25e8e1b09c62a34141824b12aa38a40598d3d0ee6182488f8387129101be274806301de04543b9835d223e2522030c04701e6018c03084e109c62a34141806f1c524154125899680df03cc1c885891a7a164c6898d890c12190c87690e700de42dc1a5834906ba110c0878e6f13f20abc7dc8a1880c31b6425e84d107c6107c0b7806100de182469e8d7707be13f43df812d030901be87690e706ba284488f8fb921921efa030c0f307220ec427480e701e2428c830811500c218dc320834506920d746c48daf06d639bc87382ad04be17c4179404780c602dc023893300de138c14180fd124d01be25e806e81af0374812406f89d203f40778115124e1d9c1ae90091249011e05b839100c6011c27084e3151a0a0c1258e291a7a164c304864300de052406b424b81a61ed4109c1df01d1035e031868107861db488f8944808f1b641c88063097a13441f1841f008e01bc3048d7714d213f4069843b01d203ac4ac812d090101be031868107861ddc88f894c808f03cc1c883b109d203c407e80ef2146045431b864106960d141a48d131b1236bc2c8810f06d639bc8738e29008e0ab412f80d700dd02de079839109f2018c21e80b70426412c85b84bd09c62a34141846d15c630844cd421381e602dc01d86d907220ec431b86411a2636bc2c890ed0786439c714810506960d141a482c905b2034c08780e9012204b412583bb042608f44a5424b8f2e34c43cf42139b1213a4737836b08e60ed20f5c39100c60f040f584bd0426092c3e287d30fae1f0c395843d2096431c31f87cb0c523ee425887ce84970f040f58213097a1b64031824b04b608f41dd825d10861cfc42c90a305b620d212ed04b0c8236bc0be90e683fb0e4412e8cf703f9096e03186d903d612f41e08213049613441f18f3704b619046d782790e7e30ac41c427980c6022c27c846d087a05bc5718b2e83fb07f4398424b8e5e1ff440082f121ce181c3048d130bce35dc337825b097e1fda109c6d909a20f8c194812d1eae447c0748abd036606d40db8339120602641358d190712084c18e8a8883d70e4403184e308160a0c12587cd0f8a1f4c3eb844305ca07ac7fb424b89c60a0c0318a8d08161b6427c824b04f2044413d843d088620e2141c63b078909ee031846d01160a9c6104111901e1cc421e82f102222b7a13cc6d90e5e1ff440082f121ce181c3068d130bce18a433784a30fee10ec1dd823d0fe9092e2058063025a3d5c88f8abd036610744818099033e0fd42398b590ffa1fd4125902b152909c6851885884bb203c40987ef087a390212dc39104b63f44851883c84b71ff440087f509d24002125c7fd100205243fa4233849608320e1c0291019038604083a701c1018e0e18f5700c504de04f813680c71eac03142079026005c4d941698782154c014412389363182060caef15c20cbc539406383863864844812302ce3dcc0b480c11f12018a0fec2f121cd07c61778e8283df38bc3f041cf89ea348c0e0409585ce02520d8c0170051002e1478576800f002c00387b282fb0b64178873882d30a0c0e18f7302ce3c540b48ff90c3e06341fe8f0f1f12314c775885c82d3059c14181c31b6236ec0f885ad005606340c78c531dd6148a0b1c2e5152a044662190e681ff36bc1c340fd85ca0f3a077c0f3072613a485180f1022a18dc320834b1a2636bc860810e81c7109424840e1861a10e204ac2f11175004e3d58009879a13ec0048e3b09f60e4c00480db06b2004c6ef860912ae34f407780110c1a18a42e684bd002e234c0e182f102ce0442004c3cd1aa200244dc8009002e22541c984fb06b2004c4da8ddf0c0e344c2f3866f13460bc43098c0d226e23cc07f898d21d2)))) (q (q (q (ReplayFast.packedGroup 6 0x3aa01ac03516fd025e03080130396061c0178569217a2c52030c061002600bc04b856909c60ff409d409789ca018636c86c500c101be01787c30fba1fb43f58d7d0fcd018636c80130396314c36c80131b6e01bc017856907ea072c0c384671a0a10a403083ad217a06d404b8acf15a2347204bc09707122bbc0d18a9a812f2a740d18af080c3004c01781cb0306025c09a80dd00c1025e6e786d90d4501be01780130ad2072c0c3801900de025c85e406f97a201bc5da4097805e05a401780130ad22a3c0da852280331b64629401380c603040ef8019002636b42158001151a3242009c0c100c6077c0ae86d9002603040ef8159005e00243f38f5f047a44da009c0c10a9a018c0a9801903be05640008013074e025c64841538182077c03181590856054c234401980c6006423481590182077c0a9c63b226d00660c48159053a0a5c14f80c104de0f74212815309b642f4881817115222adc5598abb1572006420441538db2109c0ac80c103be29dc0a980230d72348c6944153853a2fbc27d896b02872ac42fa8a7081831b6403181590002030434b83fd0dd242f4212842708560e9c3688b23053a440c560842700c62fa479940c182b2018c0d5815302c2050c0608dad085630e20a1cb15036a06dc0d986b9154634a2060c15902c20a7414b8153035609bc031806b18fe050c21580c108d1050e61f8c03188a311c0a18c488183056414e828d053e06e40dd906709f63cb40608231071237741de849082c306ac0318001164610ac6d684de82a705640d5806300020584591829d053e054c2228f2c82a736ec0a941ab80c6056430b893917de054e2cc84fa82870fcc00c8153045216840a141718db2008c0b841938db224f209cc193186e04e41978b8a832705e4345418583662f120acc15915c60714031802f0309063e031800102f206cc61c41858012012a0b4c339075905960d28c0e82bb24e48a18fe482b3018c0e2846c829b1e940328264827330c45984129831e23ac000406b80d6224c09989af101e001409c83d7130501ae094880f01e604e40318001024e26dc09989af0abe04c489383d91f5e45fc4da846d07160b244d48997088613a4193806b08ea0ecc3c0917d1341049e0938983026634bc4d7414782ba000209cc005130604cc0b489ae8267049c00489828253260c093c005101d044e7978147004a026a087c981000a2032086c26708fd03fe7a5800081371ab40c98000802306a47064001802200040028d51078d004e00980288023000400880290001004600281648003049c00083c7001226743fd4001802220040008127039a0782008cdf70022026c1e38e211b4e1ff47f787ef075e1fdc0d780e70a961fea073c2d9021a077204dc0091a5e1fea000c09b025204cc08787fd0136049c39d8565000235ec7cf89c301ce044c3fa846d02720c140fc8cc90fee3af41e580ff11ca2002099c09b024e04cc094410f8136043c094c0090ff5043e0a6812681ff04a40e484770c32039a04dc09b03561fea04dc0ff078e061400881eb1002043c3fb826d01360d640ac80e681370b4c3f984e9024e19dc81a86071b1214cc157809b069a1f12087c3c701fe061400881f303ea40d430985cb021e1fba0fac12706ba0b143f941f3824e1ff417282eb0fea23843f941eb81fe07ac7f787f683d70b4c16c87f30ffa106c74b4185830a1ff40f583ef08fa09b20f5c1850ffa3ac40738555024e07ac3fb826d05a611641cf87f283d7337c3038801024e07ac53f87c483d70b24093859d069a11cc0488d0921421fcc16f87f4830b0b24093867705b20b9417581850fee1fd43f987c5075609847568df1081a11cc07382030b3a12244004185824e0b6417282eb0fee1fd446c87f281ff061440080ff1bee004207fc3c70fde03fc87341e1989e1f1207fc6130b9603fa0c2c3c70fde049c62787c50352043a093c1850ff605940f0818503a204d409388011afe1f12093cfef024d07867ac8126830b080407c83c6824f061409381ab84020f1a0c2c0f9024f1fec093816580120f1a093c7f7024e200439787fb02ca1f140d587fd05b606143098c0d1b9e02440f087f31d060eba0f0c7fb0fde18546a780e7002206b6274861083571cbc3fd82db030a181c0b287c503a216ec048811c830b371487390d51856039c00887f31be21fd2093c7f70e5e1fec0b287c503a237dc09341658a6e43942398db7100105663fb82db05a609b439790090fe504462e085c90bce36bc7b1410f878e03fe0eb81af075d039e27d83c7000a1fe206ace0301d102ce05980b7059e0cec42040b7939a001441b40b385b212cc1728095800a20ca049c861000a1f0a023c04718e631ec24b8c7c808f011c24d84991901011e2268c7480770374293403989e20ca47c481b506ae2dd4006826904d607d4111403581aa2df2004c7ab006a2fa42b18035025a07845f4806322d2002400880b3036e0ca40f081b3036a018c04a8a770072324201ac7ab00c6002401d80350fd6204402c8063008e004201dc0350012018c00888110fd604f401d81df1656304201dd169175500d601a800900c600ec7618010807700ec70c8034807700ec009406f83462fe201ac01321be004c0318009002200ec00b8011072607cc0378783136a2254479806508a600d44c680931f72) (ReplayFast.packedGroup 6 0x20440e583911c4203046db8fef00d611cc40482d90a6e439c1af87310c1634e411d880b06b20aac4028003021a201a001c00504de0204186849f167630cc0bc80028557001423887da8477388403582d908e6073c271840b152a201c070880506ba08ea120cdf7102107ae66f880a8353065400b880b032a373c00b83bf005e0e3466f86091aee07ac03181c7102206a41038d35216e12f421b8d9109c606cc2b48415094e106c05282408353065400b8dcf012203ec7108db700d611cc0d48cdf0c1a18a43098c0d05e212842058be083d7065400b81eb04b7002440141fb838a200a0f5c1951b9e024400b802f03a207ec0d981b704b6072c6fb8207014a06740b3880921c211540f5806a84b7373c0489117002e201a0fdc195002e313c39841a9a28a1cc20cac195005e00244484195910e00143e340ab96da02ac59d4173880205ca0bcc2ab0af1053607d8519038104ce402840f0fb504c6098884105aa20aa098c2eb05b2209a078c4a3188607ea04ccc37190605e459f408b800a005c4f4406980d20024045406980d2207c01480691306207c09989ed02620f0400b89570ad2228c4f080f31a4e13842728419097a03540b080ef01e20374006819502de1e4402e80990bf904ce0348983103e053425e84cf13c2036c099414d83ba1382099c06913c217340a640698262096c1878069000a073462787d280d304c412d8069026600140eb81a90fa6096c627830e826704cc002839c84b700141cf825b073a04ca12dc39f0262001412d81cd0fa63d641df884303ba349c16d84e5159e3b8c651425b83ae00142e085c91b1236bc12d877510ad0e7e093802f073e0774649439f800a01ac1cec1af0fd105ce0b98d24822705cc089423382e63cd2000c233000103860708000811f05cc047423d847a0002005c00b0001001e003800080c7018c000439b82e630221c5c1730c410dee0b9896086f305cc734436f82e6178a1b3c5b50001016e02d800086cb40a400043578df20002100c2010001006600c8000868305cc1a04355990a00020fec1fd00010d4e30f8000869705cc3db434982e63cca1a2c17316250cfe0b98ecc817705cc05d433b82e62d5a19bc1731b590cce0b984c4866305cc474419383260002197c17315190cae5a38000863b05cc695431794f60002183c1731e6d0bce0b98942857b199400042bb82e63b9a15bc1731ca10ad6784800085673b5c00042af9fb60002156c1731fc90a9e0b98ff4852b05cc7f1407780ee0002146c1731ee90a0e0b98eae84f705cc79742799de20002139c4510001071e0e380008107020c00041818302000203dc07b0001052e0b9814a84e31174000426d82e611b2134c17308dd02360b9808c83230644000426788c60002132c457000105160a28000831b0634000425f82e611a20e5c173039509762328000829b022c0a6406981160c3c09381dd00d102060408000829b00a440f413193de001442c408b80c60004093899d026204ac7cf814d00c600bc5aa917f0115049e1398d51024d0776095806b00b207741e0854b0052207c42c81cd005e0a040d78c8883bb04ac02c81dd0a860484035800504e608dc07987690d2a2782090c23702421a54425412184e60e44035810b1e160d6466f84c901a618246808d7701d2035419884fd01d604d441681f7086e032c33d812110710776095805903ba15a2106c20d00010776139806b04ba149c0ee800521010976139806b01a6097440f8859039a06a470787e884bb01ac00283931c5238ec69e89e10c120ea426783c909c61c6c141841d139e3ee47ea41dd903e076442c412b8aca153400481278052214202cc059024e04ac0ee88cd0012228a0eec0171f5a09ca095c05907e21402093c059103e1f4c004812b10a10166002805910b21f4c00287e90a86049c0e88c4f061e08dc0d780050a9621440ee85c91b5e442c86a8cdf108620b47dc884a80b3016400288df0fa50166294800503a21f4c092856900b23ad40004059800a01643e9425b800a337c61590d5109620e46f8882c80b30744002812510a20a0409981af027a05cc02c8c048497077c5ac42438db22172119c6d90465038636c80e0847b1b6489742318db210b2111c6d91a65083636c865284131b6410442038db21a82100c6d909b907f636c85b681ef1b6407b41f58db216520f9c6d9089107ae36c835483c31b6474e41cf8db236620ddc6d91cc106e636c820c83571b6468c40778db201da0cac6d91a45062636c8488830f1b646e841838db2370a0b8c6d91a0905a636c842e82cf1b6422f41618db20f8a006c6d9001905764038017111504b63e987cd05c21f2a03cc56b0e26058436c871302ba04b4031800100f23d5c0098b1882c305647ab415d825a018c8b441538db2073a090c6d90825046e01785150ad103fe0ca80fe8183059c000404b8096048403180050235025e112841c80c3120c4e089d705aa279a01ac6d9012e0ff44a08db7005e004c2b48035012e0ff403081cb030e030430a81351701030601785690de603aa04bc03500c2004c0e58187005e36f41a183ff09e615a458a403580c2004c0178097077a00d462790bd023a03ac2718db7065624ec6908356806b018400981cb030e00bc85e84e3018204d401a815303422dda0a9cbcf034e2eb2060c3f51b96)) (q (ReplayFast.packedGroup 6 0x654627873105b603ec6e780910aaa20448738613048630347bf8197016a017409e4195800231a20c8c5610e0905e61c7857282eb3fc409e4163817a33620aeca7d032104f6777818c827345cc002873122e61584002802f192606bc3964137a046101c75380fe8263026c19f812882430cac2d382bc820b16b4119827b054902b60978730815702ac57f80ad15e902ae055810482370c0c2b08e4703a5045600b87dc821b1e3c00b8732813b018c01780d5013a138206ac0d5021e018c017810d0269043e81f82f701d504360d9803500ee064206ac1b7036a06cc031803501aa03b40749137003a0ce435984d1001a04340e38035005e018c0b083771ed504361c4826b02c102be02a81e505ce0b4451940ad815a2bca055c0af015504161a38b6c80bf001402f89de82070a4c67f40fd81fa2e1c61481a5182d03f607e8ba503462e6207ec1a1034e328201ac1930002071c01a40f781ee1e3c174812681ef0b9c172879081df027c15740e781ce275c16e878e81cf0bc416c878a81c301840028130816700bc45c806f1399028e254811a80df0044085800503a2000401787e7035e01bc1de84f51bee38840e5803501aa138c2f98fef154e1ec2037c001000a004401787e7035e042c0e88855039a01bc09a8bca80df00bc00280010fce06bc0d981d1193630ec03781c700ee15a45a28493032632641b283ed0b5a3252037c001039604f42888c15065e138a02dc01f1efe052a008c10b000a0744000802f00b6004427a8df71b6e38840e58473024200d43f580d521a6138c2e3840b0be63fbc31484a1083204c2008c011000a07643f64011836606d402d800503a200040d7801110b6071c278813d010e17246d78cdf109e0ca475883a906f639ec868811b15260c740ba405b80b6074427c81cb02160014000802f006a028c03780b301aa1fb42b481af09ca039c1fb884721f6107206acdb709ea06cc01785f3039e101406a40b3800213e401a81b3039600bc27084e30ad2102c27a8db708e6058c2f980b31efe0cb406ac191226e01dc09a40b389ea0ef42f98fef1efe10640c88e73047a0ca402a40a389f2074401785291c4e35f2037c00503a200bc090885880b7042c03781cd03a213e40e58005000200bc71087ed036606bc0c980a30166035403b8365207e016c46e40d583a204d45dc40b3959a138c68a8bcf159639cc20a8135013e06aa051ce21000212f426484e10402213a037c1d109f2072c08580050002028c0d78e210fda01bc0d684bd0fca080427040a38722001400881d70b8617243018d771b5e0da481a84ff06ba12f47108d15106102761008568810f434c000406585ba112c2584001800200bc0878001005e2034001cd51005100060048003013a00240018803021600240018065130a0e44059898700021de401780ef01e604d425e862701c225ec4bf8d631b7a25e40698d3f0e210196001800900021de401781fb038e005c1c98065032a04d407980e10c4e04144bf897b1a7a37c4304871112f10006004800100d6021c75881cb00b61abc06e81370405021e004800100d6000c05989870146005c0ca80f307260ec44bf832706b2021c4c281cb09d240d408a8607018212f46c8836b09c606dc12b84150952129c21a8160810f000c00480398aaa25fc6a7821709c225e4043897a8003000c00480b3005e028c00b8001032a03cc1c98493007225fc66f86091a7a38a408281b301a6017406a80eb12f2349c06590d905d615a42888515041a04e45d140398926000c00480b3000223b407b81c70a4e0dec01d80e514b600e2059c009005e028c00b81950006388434a806b12fe337c1ac86090c1634f469c8e2901a6035407588ed12f200cc20782eb1fde421a000d1370d2a028c00b819501e60e4c0048003005e000407e8eb10a4e01ac06981031a7a182433183c912f237c47dc80b281fb000c004897f0146038600b81950a4a337a000d137000600244c2898709d2072c07b80030012028c00b819501e60e4c1d8800112f603844bc82c5063225f4166825921ce2a142b840e181e60e4c112835d070e0b7c08a86090d1212f469e84371c520414069805d0686346c1b2400180020cac070836712fa07dc242897881ef00240e58003130e2614017806b0ad203f44bd80e11a4d028e001825a813b0654044c0171005000e002802f0006042c086881103520224035809d040e028c07e8806814703ec1df80f6813b001404e88050006042c0d480fb077e36dc051823102b9028e0028003093a20246db84731b9e02441ca409d811201ac00280030216043440881a9072203ec1df83c30c0e179c04e881309ea36dc23980a3100e111c24e880881470ca41d383d307123eac404409d811201ac002810d10220e441e186091aee074401785291c4e428a044c0050006043440883910146201c0bc88051736181c2f38dcf0122022440487db013a13ac39841799a2a00140518807021a204401780031c42081c274810b03520e441df84bd09a213fc31b85e71b9e43ec68680911012086c71540a3821a00bc00181d11c42081c08581a901f6072c13881b90412001440480030216043440881a9072220141ae8f53043a0b4c304860b1aee34e485184bd01450436001810b043e06a2001c0050006204c0ec8194800707440ca80051bee) (ReplayFast.packedGroup 6 0x401780050316077407480eb026a00cc06580c501fa0a9402a84ed0166036c76f89c083172fd40d8406b807201aa0bec17d047208dc41089e9002e076c5e08477202e062a0bec0a902fa20844f480170bad073e2b48d2682fb27a411b82f11042005c0ed80f3015204d40be85690d022fac304861305ea34f4606835113a105f684689d113d2280c84689d1104227a400b915503b5039e0be800501cd063e03c837882ff072c0c7817f03be06cc59c40998132069458b8b8a831f08cc0e7817f0396077c0c78ae2839f072c0ef8b4082ff004c0e5405780ae01340ae416b91f200143f3410d88660e22069c81f102e0b3c40c40118ef205ac3c7873307261e54086874b026a05fc0f2801101d203b406980dd039e1e4c7148bdd008a164c2b486430731073e73d84cf06ae32ac5e4417f82d60cb408688ee82d70754399410d87e20432067c17f019d021e3a080870e8502e609a80b8822b01441bc81ce822304d406cc11511f10046008879480ab015417089be813b10c42128128810f07441e08011010e04d42c081cd17a5021e294811100f900460fa8011010e027400b8001005e00242c081350f2638ec0f281c721a206cc28a8b58813b07d40438017000214a427c84e901b2079400481cb0139021e00881f500121cca008c1f50002074400280110b02021c3a08111835a139a043c1f5002207442c080051b9e05ac0fa801103a216046e7809101f60014043873f08aa079401d81e0810f07d400881d10b02373c04880050222021c3964111800a07442e481111b5e0b341698cdf0e6e15bc15881e483eb00bc29480290e79074e1c0837f038106ae17282f10e6d06a63d581ab0352018c136856304f62c8a0d5c1ab03ea077c0e941f59c32018c832826c83d706e462f41d3836631a20d5c1ab03662eea0d5c06300f22dea0d4c06300f245aa0cec563033a069c0ca813d0a1a018c136829718be0ccc2a684db18c206e40344195833a018c0d38aad00f22abc0e9813d03523dbc0ca41a980c604f40d580230351075e0d5863506822a0c2838d2883a7067403c81a7027a018c8b5829d22d600e43078445163a0de20e7c60f007106e624c8c648357144c14f826c835336ec09e84fb04323f120d3c559033a158c009419d80c6092c094417d833a05f416e8840833b05f439e4195a2d6021414f804f00a6141c1a0415b815a200a09bc29722d503c600d8e00811301441cd4039807202242b3800103c5022601c80090aa2070a033c4ab01fd00e601c855500cd00e60568e21130e02244bd86bd1302200c00b88870072261427480f107be34f42c986090c861c4466f90a912f225fc21b820881e302b4044897b000209c4060823d013502260568067011226042a780f0820b02b4078c0291005022605680f10112221a078c0ad1006287c01c4067815a200c0338981002e00e4054813500022f72033c0ad100600e435e897b00ce03c418184870c623b144bf897902b60b8c2d440f1815a25f407880ad0d7a25ec01c8803062a3de43be888681e302b44be86bd12f6200c00080f1110e1c3c09283a112fe04dc0ad8bd481e33de401cc039018200040fe819306a502d61668638807303c405a80ad000204140ca89810cfa00e20cac105016a0c6c7234105815a03c44018105078204ce7108028820b388405680f11006260400b888701e6261405a8001130e13a4830897b062604140f981f501fd03c605a8551133a00240e140b5815a1de43988551001200a2056c005015a203468f807c815b0014056873100fa02d43e384f50a823fbc2398537101102b603e80ad1c4201aa056c00500fa02b468f880c815b01f40028241000a01f405680f1100e11cc247813302022022099c0810002006415a40f1800a01f405680f10c1a18a4239847f0481042631d813a81e3337c33181791016065440240ad9b6e01f600280b50f8e204c084806b00fa02b4402835d05d6198c22d860708e611dc1a688090122067417d8807055e10fc09980f0833b001405a81d100fa1f1c40983c1039a04d45de40ad816a01f4084806b000a204c3e38001015a1cc48728809044206743038609069a14d42e9809108e633c4163880704ae0e0c1c281c1071e2f9c060419d839a1182056c07d000a02b430381eb000a0424035807d015a181c0bc8194815b02d4084806b000a204c3e3834d1fd214d40488545101101f6002880d021201ac40980b50f8e01f405682b910120bf42c5837d1d5a067467440ad800a01f44068731015a374a03ec07d000a04240358731100a0bbc002880d102602d43e38191839a0e5a03ec005101a04240358813015201f423984771012027c18280ad058501f6002881300fa2044274880d021201ac05a87c7039a14cc3248d771eba0524403407d800a2034084806b102602d43e3819110120ae423b87311fd2188c2ab8e4706220b24403807d04190646002880d02120e942ab901f1a4d042600280b50f8e204c0e68191101a1af409c8807034e156c51181091011069e09c80051c16201435e880705c602d43e38561039a0004408844f10120c0c65c4191800a06444094195a012201a0c8c005016a07643e340b5800a06444098dcf012202d403583f1101a3d6430a880908aa202a0c8cdcf01f600042cd40b5800a02d40c8880c816b00147ac88090002))) (q (q (ReplayFast.packedGroup 6 0x64611981ef032108ce00182810fba1cb43f687e305720fc43e141ef80061f743f680a50127024c0e1c1cd0385064600187ed05021fac0c88cf103de08ac3f0419180060a0439687ed0fbe0bbc00187dd1b9e0644049422b8fd611ac31241ef8e5a33b4678847303dd079e0b281ad0456077a0c6c22d03cd061600d801f01b5022e001808b1041028e00180a282c7061406a80c1031a063c25281631e420aba118c0031eed058e060818f01aa12940c68185055e03b40b180ea830b09c4060818e8253065c08f41278332063a004c0d5095e067406d83191a36077c0048129000a049c41241298006002406a84af033a036c18c8d1b03be26ec093c22d035a03e606580fc8013036c137827500123c4c0b240e1800613b417282eb03090186001806101c20014416884305a6049a03cc307005f035409e80db0a1a00ba009c0030229002613b81de8007000c0098128800703e43d58003001100060008078807b000401e41d38002074a067c001019d06e600081b8821b0004086409d8002027205cc0010171019e0008066824300040904071800201c2098c0010261089e0008226837700040dd422f80020d5210fc00104f1054e000815282270004089421d8002090a047c001011d002e000800a800f0004003421980020aa210bc0010679055e000815682ab00040aa4075800201d2109c0011f8907f600081fc841300041a9420780022f220bac00102e9080e000834e840300046fa409b8002026a0fdc0011ff107d6000831683e7000467241f180020aca0f5c0011e2904f6000813c83cf00045a741e5800214820f1c0011695077e0008c5c83a3000465641cb800231920e3c001171d07160008aae8387000462d418d800206320e0c001038106de0008c06836b00045a641b380022c6a0d8c001166d06b60008afc8353000462041a3800230ba031c0011975002600084fb00c632ac46e907b1f89000e0008c6903521eac00481a30006214a0d1c06302fe002421e81a28353018c65581a9054e2fba0d3c0011895068e2b18126833b0004630414d887a05fa094c00103c504160008cb28147270400b881480ff00040d3407d8002035409e800102520004082807f00fa143414e80a30c1d0416000817b020a13c41d585211bd206740a6853c828700045eb41058002063c283850d00fa068c1d5860f0002050c09e40bd800204f414b812880fb000403e810500d6067409e8129052e317c056898105e21de203ec001020a01ac0ce8df7027a04a414b8c5f00fa260417582d901fa25e44be80bd19e104160ce8df7078204120cec001033a31a20d3c0fb0381068e000825d0251065607c8d1f0021021e043873c831f00040944185800a20920bfc00118c505de0008c6682cb000462f415d800208ba0acc00101ca2eea0a1c001155e2ab41a4413f80022ab2096c001095a31a2095c00115a5048e0008cb8823300045b5411580021b5a07fc00117b9037e00080df01b503f60008bba81bf045409440db800203fa06ac00118d102ce17482e7024d028e22280de81430f0468f802880f3317c4ad8c6480d30a44013829480ab1f843f187eb027e1fb2017c3fd004710ac12f4001800200bc6c88055021e13941fb802301aa06dc0d981cb00f2079c0b0817f00d205741bb836e805f01540878023005e133c28c81c50366057489b8f2d0845008e01180010c2a3642011cc4f00aa043c2678519038a071c050802301d502860d98f2d02b901be71d88f680d307cc0d440238002072c19d85190a1608d40118abf06960e6a02ac00109c100f60918c5e8027018c000801300aa04f407f842b0a1a158c15b4013802606a40318001007a144c14f8299027a10ac27190cd066d00f60008055027a06fc0008013035200f402a8aaf155a040c6ee8001027a10ac0318aaf155a15342ac856302560cc4630849103d501560ce805100f2018c1cd837901d500f60de819c8027000409480ff00a2018c0c785650002183c004854d03850006000806f00aa0004031803d00d2004c0ef81850002018c1838cab00d205640c78445163901a62b1800080ab084c0004035803e0ab2000c03d0002072c01a805480af1fac3f281ad0fd900d601e81cb006a000427188df1b9e185446e80a106ca3cb411e833501d5015606a84e2807b144400084e280472bac54e81b316d1000602a8001083612a405981b302ba00f46e78fc100ae03ac011800c807b15540e58077005e04d407680f10089000602a802f007a15a428485170146136c05980db038e03f40d981b502ba000403486b91e5a0c7473d40fd800206cc07e8a9903462ba207eca91034605dc55040db80aa02cc01e80a3005e15a40e381b315c900f601e813a8167444404cc6cd221d015601e800100c601540d9806f068a0bcc18380990d4d01be0d981a680d3059408c40558ab212a4009403d87f60fdc01e81b3032900f61fd83f507ee0fe420a8419081600f401781b3036e057479686b91cf636c42b4836d206639ca01ec02f00aa01bc5fa856900d214241df8343000200bc059803d0fca05ac3ef8c4f05d603f40d98143064a06d4143815c807b06bc01e40b3805e207440f8815096e0e341e18613181a20543ee8c4f0e6607c40488dce80df000401781dd01d203ac09a80cb018a03f4152812d00de13b440e40558686) (ReplayFast.packedGroup 6 0x22007c0150012003c01280d10505005600a8009001e2edc116805701e203440188309067e033c027811e806303448b58008802b03c40688009052245aa007c18f001206640e580f101a201a40db8051035a05fc1bc8197038e0464018800f045a06740aa801503d9003e0a880f1001203448b581ad031e01441bc81c704de05fc0db806903be069c0d0800f0b3e17440ff821309b60352078c0d100220024038804d032e04c2068c157001102c600480c901d90236064805101e2023203cc4f509e20402004c0b100f205fc0d680d10226015c0de80d50222414c00484af031a078a0dec11300ae03440f3411380f2036c0688113015a0fec36d411381620c64088c1dd00f2036c04d817f065e06640e140d1822201e603c81130279030e28980d480f30344061807909c5060e0aa805481a3035405884ad0205030e21580b10186015c0688103832e0332068c3f509560c3454140c38162030c06680d5085612ac19b850707ea2a0c0e2813f037a040a061c2250162027c06180d102ca04bc06a84a900c1030e05880c301f902c606a801101620974130813f00ea09dc0e280fd0306141c13581028307004409f825d04c202c4142822704ee01d413a813d080205cc08081830a8109d60cd827484ef0b241b142759b6e040465e801284c3026c008819700e90976008807504ba065c04d425d802201d412e819702790976008813f04ba0984136425d802202c420082c900ea09740e2826115060354289863516f60d8c135c1170025098609680b084bb0044058812d1e8d089e14784ab095a089a12dc30b00ad0956054916a844f0c2c11380568387070c0e5422d835a08b40ce40b1835a059405881b0849712b40804157849603f40628055173e055a125c0fd00aa03140a8c1a7035a05440db422d845a077a11ac1650467067411481de838712540ce419581b63fb409e406f8442015a008c011032a0014008806f00220fc40e1824a80df347c3a1401180de004400980fb09e2373c0cb81c0845f162c02b406f80de004a07bc0f7046608bc178823483bb077406a424384860b8c41c8005046905f60cd809a8007000c0be405f8006017a067c003019d034e00180d281cf000c07340b9800602e20adc00302b503de00180f6816f000c05b4237800608da11cc0030471076e00181da8497000c2c0424380060c3a083c003020d0476001811c826b000c09a42418006272211dc00312f508d600189ce8467000c4e6422f80061e22115c0031031076600189d4839f000c4eb41cd800627920dfc00313bd064600189e882d7000c4f1415f800627420aec003103904e600188168257000c41041258006208a091c0031309045600189808203000c2b440878006227a008c0030022001404340dd81ba040414e8cab037a04f2088ccab01b5040665580dd037a063a06ec0dd195604040e280db027e0a22080c0dd195606fc09e40f58952035206ec0dd19560a740df818e81bb04fc145829b038a0e2206cc04300ad02b60ae80a384aa015a049cf1d178d02461308ead00ad01be0018bfc80cb026c09e840108cd015e0328093000a20b4710805700de024a032c057012600144188091105e347c03284931fde018405690e70c26172c86980548123015c04980051bee20c202bc0fd0006024403b80a301b204d47ac805681b3000c04980a300ca313c0ec857e8147000c04981250afe07346368557012302440498003000a0154360815a8123000c049809100ca07341f8857e8123000c0498529078202440e740938006024c68f83c100522052049c0d500060364051857f00ca2054049856912f200ec71d89be8127000c0328815014615542a489c5012625e40778957137d0366001881500ca37dc4e280d9137e057c7d4897881b30ef41948fef1ce5024e00185d68123000c00280d50a9220c40ad8077105e01942748611105203bc30a85d680ef155406a406f800a20c2032c00313820014415405780c20efc62783f1064604ac7394055800601bc00280770fda024c037800500aa1fac27880770fda373c7ac807f0fc6066c0e580d508ee15543f440558006015c037800500ee1fb402a816b072203643e18c4f1b9e3d6439680910fc6019416d910b02ca03543f48609095e35dc2ff40d9800601bc00280770fda01540ec816a80af000c037800500ee01540b5820d0fb6015c30a80ef022901de00180551c420a04037800502d63fbc3f182d91bee1fac6db847301b21cb41af8101093e030421b80770135036600184f500aa3884140806f000a05ac29b8101045e1f0a037c06f1bee000c47e805502d61f7406c886101e6037447b83590bc223b206ec69500df000c02a80d910c205ac3ee80dd11da01bc077c03b01d206ec01f827e81d3000c1b981710d5e15a4392403b89e200ec0dd40dd8006015408880e9226e037481d81bb06e639e40b8405580aa03bc29481d481df000c02a80051a3e23fa02ac17b0006347c091828101ea347c091819100aa1fb43ef80ef1eba1f82077c00305021fac137843b05c203bc136817e81df1fac21d822b093e11cc077412380061f7468f87ed046607343f586bd0272158470587e10fbe113c17187e30606048a119c7c31a3e39940c8856101a903d624980f5032107be0608fbb07060e140e0405583223d7400180550501)) (q (ReplayFast.packedGroup 6 0x66c10b4077806e06b2012c2f105ba0092002c00501a501ce002815a80db00140394065800a01b202fc00504550176002815c8097001409c403f800a049201cc08f028500b616b811a802f00b40178016805b00b4066840504c60582016c0cd0756059c0168fdc805301dc0ee4017818201f2009c07902c100160508004801b0104006400583160014009832d226e023c06c80ba800b00a400b803903ba0bac002804b01f90016002801306b600740018fa9005200e40ee82eb002e337c30485d300ba00fc075800500260074001835b1f5200a466f86090ba6005c01c81dd05d6017419680c120f604f201fc03f018205d202ec05d010208ec0fc81068097002406581648073004c1ad801d00063ea401c40178052005c0674029800a004c1ad801d00063ea408a4013800a004c0df805f005210840148109009605fc27a8aab0be5017e09980138026007400140138026001403281cd002e021c079805f09f213a483080c11b2204040c9820903f90196009805f04de00147108df703ba36dc0018fef02f2122c0ec86091dba25bc02e80c100c904766fb800282370bb40124119851e085208bc18f053a04f2089c0511ed1011e02384b503b9019e06d806707ea025a059c06f011a02ca088c189057d043635e81dc821712a488880da820f10ec13e410384e2077202bc0570c3602ca054c06f05810116054804481f302a412440f781520c7a042c0a90109029e05480a6811f02a409a4011811e0042046c08d0021036606c80108103020400840f186260042077c3050021032606480108197032c00840c7818e004204fc09f002103160628010807f00fc00840b5871e02d2009c0170025008e017802281d300bc0b940e7805e087a070c02f066d037e01782b681af00bc13440d1805e097a066c02f028d030e017826c808b089402240bf844a084202bc25300ad02de12680568167093c02b40ab848a015a04ac24700ad024e1028056811f0c3402b408d8602015a045c20b00ad022620b805680f3106402b4069847e015a020c04100ad0076017820c802700ec1e080690012007403c8e21002501e604484e100f206ea044c5b1002500763238021003a0dd41d3834304321344134818480d300ec1e080c100c307ac06b81bb02a603a2009c0ef002501661848056807b00f40bf404381560334008402f801200bc0c28043011e002414684e3001200bc0c282ba805f002401a806100d2016401784e280d301840348165027a022c0b681c5027e13c402184590112023407d84d30219022628d809500ad01a60968043011201a4190808d014a0472046c043002501a6278808b00c204f4215808915060ff403481e4811304fc021808880b30184004804307ea0a3409f813d085601642558a8301130a1465e817b0025016607a806100120a3401784f100c20024146813d08560fd45418165011604fc02181e51c8e004c08580fb0d8e039c02c40618012010c044800900c200d403e406987a203f2030d16b008702cc0218061065e04f2030c0b700860fd42158160808703f404980fd00d2030c09e810301fa02fc061816502f60354021813d033215540ee806121420232021c0c30086060a061c27b016f02cc05b830701b502e619780da816f022c0f940b3812603f2058c11702d102be2078054812b004416b82e305de090c08d80950481022e1d483ab0162101c04580b3015e08cc02b40af8012010c05740b3865e02c2057c3a9075602c4203808b05920e9400880b300ae035428784e3051a0fec1278221015e0e2c10940b385da0b8c05b40b18186035404583a50756143c058801122d602e406f80f70166042c02c8005035602da058c0fd01b6024e0628008811b015c07082e1016d022e045805d0186036c1d483ab080e022c0b280d50012143c07c8107177e0564109408b8756022c8b581b08117022c04983ab01620594046818e81630eac0a0816501922d62049c5130125022e0d9816500d3032c058400380d20014045801101a2057c0018043201202ee075800920f63cb40f840038176000c0458011120603bc6c881870202002409040d180d2001405d80030322034411c808b00220b3412c811101e2015a088c069000a02ec0c88393079218242e980030116004402180ef01d6002483d80c103e9034603480050116004405d81910726027c068815f0222015c17f8fbb046e095c0bc82e50c12174c32881ee822301a400280bb0006022c00880d102be03c6002819101de05ac0a7812281a3022c00880bb0006418c47081011a4d022e03480050176022c067c0a9002502ee05d800389ea01a40028d1f032238842a082370006015c02a8473072611c2001cd1f00d200140c8839309ea40cc11c8e21046e0b641e486091a7a000c008808b076e076a05dc1d500d1027617e805680e304bc008406982560154100815a809b027409e818f009a067c79080bb04e501360a880548067036c0c78033035a0144026839a806700cc004404d818a03f200ac1c302fd003e08080d4801300240078015053a055c8b5403184a2015a012c1cf000a210200ac0d1001e005405680f50012004400a8071015a003c1fa802501aa071409f80fd04d6075a012c009002a02b48b5800f07ea0044038804d0772079c09f80fd00ae339c80581d7022e029a00ac00f026e) (ReplayFast.packedGroup 6 0x1380fd0022000401f800300360472001c003000a0174003801300a9001600080288007000401f8d1f00220014001801b000200fc02e80230c0e18242f385d30016023c06c800900be02d40fb800d0436405c747400d95ee00c403c85f280130ef40378d0d0011002e02e8001007e12740088017000200fc02f825909710016000803f0a860012004c0d900de023405985ed004a022c1be8110800b000429d803e80030004001800b007644da000c011001613e400680050286000400480ee8003002c0068529000244da006c4f9001614a4015400b801a05ec008800d00e2000c004c01f0022000c274801b002a18dc31f80210c52017c02a80090182002c0e98013045d0036294800f0182007400680611b21003e017800e800b004400a8019000a027c04e83d506e202a2008c027002100ae00680fe8053347c01f4027834e01540d78072800f18b400340018002028400340258002015a007c00f000d001600380010009008e0bc800680430be4003401f8292001a00dc43b000d00661708006802f0b94003401585d2001a009c40f000d0046000804a801b0054003400b8946001a004c001000e013c0a640078002001c035800b00b20954004813d01fa036c0b780e50406035a005c00b005203040fd80488017016c004400781fa001c005800900b2043c271400b800e002404c8058800f031406580d500ca001c023800b027a007c0ba400b8856138c1fe8160800f00d40cc809a8003002c000800d000e16b400c82a4800f001c0058011001a0252008c00d0002002c015400d800e002c006810d00220a7401e4011801a347c009800d001604340008083000e00440568017008a02dc0378068802f00340868007001600f2006c001002e004c0038103001a066c0c78ffb09c50036000801b001a020c0b4401b8026006c2d68199022d006e00d8001002e040c003800b0022028c031802c8037002c00880010072020c11180b10016004401c893f0025005e036801701aa00540098011091e0092009c0070016009c000c01100020434009800b01ba001c051804101fa023c058811f000e002c00080dd0026028c07e8011021a023c02082ca80270374003800b046900060058007007a00040058011000e0a74056801b053e035411a81c5027e05940ce81b9004201bc034853900250086003800b016d004e02980848003001c005803d00160044000805100fa04f2000c00700160002003c011000e043406780070086001c009810d0016004401681648027001c03380fb0439001e0038021091a004403682ef0025008603680230066001c01b8011001601a40108263004a0e8c15085ad024d00de00882ef001613d40f581c1070a054c11e80930545001e019819f004600cc003826707f6063a003c01100da0bbc019800b012200dc008802302e2001c053403780fe13dc00940338182008e01b802300120a340194037806e0cbc0c74037806e0024146804c80470fd4011406d82ca002e005805480d3124c071402b80560772033c08903b9019608581dc80c7400c0ee400f8926003a02cc16303b9008e2498022800b124c0024051892603a2027c493018501260fe81dc80870fa40ee40378926038201ac4a503b900862498490802b124c080400b802e0044005801500ee096a00ac0150042021c0c1402189c600560088015035a00dc03480d5020204fc2f64015802201dc02c400d846203f2005c0210016020c00880450042002c03d800c80170084008803504ce002c12d8055006e036c0a280450359002e0058021006a099c0ee817d04ce036c1fd80148017008401a826701b603f40108035028a0044005825b008a01d2005c03500aa0fec0ee800b00b20f44021400b8042002c01a826703d2004408f808e806b03f40088021001609dc01a82710136023c0f48128806b00d406a4043881e018a01ac2770276005c08040218042002401a80bd01aa029421584ad01be138a010c02101b600240c2807302960aec0bb81a7034a18ec83d81c6804303540048011052e06140108085009e0f440f08230804300440428051052e2d62008c0fd0092008400580cb008608b400840498042032c004404380860204010801100ce0084078801107f6025a021c32f0042029406d80c7001100ae138802a8043010c004804301ba00840ce816503be08a406c4043804209bc040804304e2077404a85ad030201940e88105035206d41f38049015e01b2032c19d03be06c40d1804900c902560008199027900860558081017202541fa82710042025c06c40b99efa02ac04a8081030205d2055c095065e02961fa80f501a2008c02640958086025400480c501f9025605c8043810200ae07982a4804f011c138800103b9008609e81970085002e02a85ad001602540558154801716b405d80210192002c06d812d0192036c076802b019900862d6800b0042034c07b80bf04ca03aa010c02101a602ec04785ad020e009c10780f701f2029424e80db01ce092c5b740218042041a066c0db07fe033429380be820f03b4075c5ad001603aa079c5ad01b503b61ff811881d7036c0c780270225034e1648361017716b405d80ed00420854201820700e5033610a8027032902ee2d6800a814300fc02581c900bd021e81f80ea80fb))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29679 : (runProg 6 (evenMask 217) (s29679,get4 s29679 0) p29679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h30 h64 h76 h78 h87 h88 h91 h92 h93 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u29 := (R u93 Z1466 93)
  have u95 := (R u93 (R u91 (R u87 Z1609 87) 91) 93)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u76 Z2278 76) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have u75 := (R u107 (R u91 (R u76 Z548 76) 91) 107)
  have u89 := (R (R (R (R u91 (R Z1409 u75 75) 91) u92 92) u95 95) u123 123)
  have u83 := (R (R (R (R u91 (R Z1411 u75 75) 91) u92 92) u95 95) u123 123)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u19 := (R u83 Z936 83)
  have u84 := (R u91 (R u87 (R u83 Z967 83) 87) 91)
  have u67 := (R u91 (R u87 (R u83 Z979 83) 87) 91)
  have u115 := (R u91 (R u87 (R u83 Z980 83) 87) 91)
  have u25 := (R u89 Z1254 89)
  have u90 := (R u93 (R u91 (R u89 Z1281 89) 91) 93)
  have u73 := (R u93 (R u91 (R u89 Z1292 89) 91) 93)
  have u121 := (R u93 (R u91 (R u89 Z1293 89) 91) 93)
  have good : Claims4 f s29679 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5101 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1768,Z5798,Z1768,Z1768⟩,⟨(R u113 Z2555 113),Z7417,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3733⟩,⟨⟨Z289,Z5218,Z289,Z289⟩,⟨Z1968,(R (R Z6262 u16 16) u95 95),Z1968,Z1968⟩,⟨(R u87 Z2817 87),(R (R Z7682 u24 24) u88 88),(R u87 Z2817 87),(R u87 Z2817 87)⟩,(R Z4168 u78 78)⟩,⟨⟨(R Z693 u16 16),(R Z5389 u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z2082,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2082,Z2082⟩,(R (R Z3182 u30 30) u64 64),Z4627⟩,⟨⟨Z1128,(R Z5612 u90 90),Z1128,Z1128⟩,⟨(R u109 Z2324 109),(R (R Z7187 u16 16) u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3394,(R Z4834 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5155 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u107 Z1815 107),Z5824,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2687 49),(R Z7457 u30 30),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3810⟩,⟨⟨(R u87 Z340 87),Z5272,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1990,Z6444,Z1990,Z1990⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7757 u92 92),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z4248⟩,⟨⟨(R u76 Z808 76),(R Z5417 u84 84),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z2099,(R (R Z6931 u16 16) u64 64),Z2099,Z2099⟩,Z3207,Z4707⟩,⟨⟨Z1321,(R Z5634 u90 90),Z1321,Z1321⟩,⟨(R u109 Z2356 109),(R (R Z7264 u30 30) u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3496,Z4877⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5173 u78 78),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1870,Z5849,Z1870,Z1870⟩,⟨Z2751,(R Z7599 u30 30),Z2751,Z2751⟩,Z3878⟩,⟨⟨Z386,Z5292,Z386,Z386⟩,⟨Z2044,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2044,Z2044⟩,⟨Z2953,(R (R Z7795 u30 30) u64 64),Z2953,Z2953⟩,Z4347⟩,⟨⟨Z906,Z5471,Z906,Z906⟩,⟨(R Z2204 u108 108),(R (R (R Z6981 u24 24) u64 64) u88 88),(R Z2204 u108 108),(R Z2204 u108 108)⟩,(R (R Z3263 u95 95) u123 123),(R Z4766 u78 78)⟩,⟨⟨(R (R u93 Z1516 93) u95 95),Z5756,(R (R u93 Z1516 93) u95 95),(R (R u93 Z1516 93) u95 95)⟩,⟨Z2435,(R (R (R Z7337 u16 16) u24 24) u88 88),Z2435,Z2435⟩,Z3614,Z4903⟩⟩,⟨⟨⟨Z255,(R Z5198 u84 84),Z255,Z255⟩,⟨(R u109 Z1918 109),(R (R Z6054 u24 24) u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2778,(R (R (R Z7655 u24 24) u30 30) u88 88),Z2778,Z2778⟩,(R Z4000 u90 90)⟩,⟨⟨(R u43 Z525 43),(R Z5320 u84 84),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z2061,(R Z6650 u64 64),Z2061,Z2061⟩,(R u124 (R (R (R Z3101 u92 92) u108 108) u123 123) 124),Z4560⟩,⟨⟨Z1042,Z5492,Z1042,Z1042⟩,⟨(R u45 Z2300 45),(R Z7033 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u124 Z3307 124),(R Z4795 u84 84)⟩,⟨⟨(R (R (R Z1672 u88 88) u92 92) u95 95),Z5775,(R (R (R Z1672 u88 88) u92 92) u95 95),(R (R (R Z1672 u88 88) u92 92) u95 95)⟩,⟨(R u113 Z2516 113),(R Z7377 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3674,(R (R Z5080 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5120 u78 78) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1772,Z5806,Z1772,Z1772⟩,⟨(R u49 Z2576 49),(R (R Z7427 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3759⟩,⟨⟨Z296,(R Z5238 u90 90),Z296,Z296⟩,⟨Z1975,(R Z6272 u16 16),Z1975,Z1975⟩,⟨Z2827,(R (R (R Z7733 u30 30) u92 92) u95 95),Z2827,Z2827⟩,(R Z4188 u78 78)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5398 u84 84),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z2086,(R Z6850 u30 30),Z2086,Z2086⟩,Z3188,Z4648⟩,⟨⟨Z1140,(R Z5619 u90 90),Z1140,Z1140⟩,⟨(R u109 Z2328 109),(R Z7201 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3451,Z4860⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5159 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1849,Z5830,Z1849,Z1849⟩,⟨(R u113 Z2713 113),Z7477,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3829⟩,⟨⟨Z353,Z5277,Z353,Z353⟩,⟨Z1994,(R (R (R Z6456 u24 24) u88 88) u92 92),Z1994,Z1994⟩,⟨Z2877,(R (R Z7770 u30 30) u95 95),Z2877,Z2877⟩,(R Z4288 u84 84)⟩,⟨⟨Z812,(R Z5436 u90 90),Z812,Z812⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6945 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3211,Z4732⟩,⟨⟨(R (R Z1328 u25 25) u30 30),(R Z5639 u90 90),(R (R Z1328 u25 25) u30 30),(R (R Z1328 u25 25) u30 30)⟩,⟨(R u109 Z2361 109),(R Z7292 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3519,Z4882⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5178 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1879,Z5856,Z1879,Z1879⟩,⟨Z2763,(R Z7626 u64 64),Z2763,Z2763⟩,Z3882⟩,⟨⟨Z394,Z5301,Z394,Z394⟩,⟨Z2049,(R Z6548 u92 92),Z2049,Z2049⟩,⟨Z2965,(R Z7829 u64 64),Z2965,Z2965⟩,Z4368⟩,⟨⟨(R (R (R Z931 u81 81) u84 84) u90 90),Z5477,(R (R (R Z931 u81 81) u84 84) u90 90),(R (R (R Z931 u81 81) u84 84) u90 90)⟩,⟨(R u43 Z2213 43),(R (R Z7000 u64 64) u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u124 Z3295 124),(R Z4771 u90 90)⟩,⟨⟨Z1560,Z5761,Z1560,Z1560⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7353 u16 16) u30 30) u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3618,(R Z5063 u78 78)⟩⟩,⟨⟨⟨Z263,(R Z5202 u84 84),Z263,Z263⟩,⟨(R u109 Z1931 109),(R Z6108 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2782,(R (R (R (R Z7659 u24 24) u30 30) u64 64) u88 88),Z2782,Z2782⟩,Z4028⟩,⟨⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R Z5325 u84 84),(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108)⟩,⟨Z2065,Z6696,Z2065,Z2065⟩,(R u45 Z3108 45),Z4576⟩,⟨⟨(R u93 Z1076 93),Z5497,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z2311 45),Z7076,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3314,Z4803⟩,⟨⟨(R (R Z1677 u88 88) u92 92),Z5781,(R (R Z1677 u88 88) u92 92),(R (R Z1677 u88 88) u92 92)⟩,⟨(R u49 Z2526 49),(R Z7384 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3682,(R (R Z5084 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5125 u78 78) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1778,Z5813,Z1778,Z1778⟩,⟨(R Z2649 u60 60),(R (R (R Z7433 u24 24) u64 64) u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3763⟩,⟨⟨Z300,(R Z5242 u90 90),Z300,Z300⟩,⟨Z1982,(R (R Z6304 u24 24) u88 88),Z1982,Z1982⟩,⟨(R Z2834 u115 115),(R (R Z7739 u30 30) u92 92),(R Z2834 u115 115),(R Z2834 u115 115)⟩,(R Z4204 u90 90)⟩,⟨⟨(R Z747 u16 16),(R Z5404 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2090,(R (R Z6889 u24 24) u88 88),Z2090,Z2090⟩,Z3197,Z4668⟩,⟨⟨(R Z1144 u88 88),(R Z5625 u90 90),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z2332 45),(R (R Z7234 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3456,Z4864⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5164 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1858,Z5837,Z1858,Z1858⟩,⟨(R u113 Z2720 113),(R (R Z7571 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3861⟩,⟨⟨Z366,Z5281,Z366,Z366⟩,⟨Z2017,(R (R Z6466 u24 24) u88 88),Z2017,Z2017⟩,⟨Z2887,(R (R Z7781 u30 30) u64 64),Z2887,Z2887⟩,(R Z4308 u84 84)⟩,⟨⟨(R u76 Z822 76),(R Z5441 u90 90),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z2176,Z6964,Z2176,Z2176⟩,(R Z3234 u64 64),(R (R Z4755 u78 78) u90 90)⟩,⟨⟨(R (R (R Z1436 u12 12) u27 27) u60 60),(R Z5645 u90 90),(R (R (R Z1436 u12 12) u27 27) u60 60),(R (R (R Z1436 u12 12) u27 27) u60 60)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7299 u16 16) u95 95),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3564,Z4889⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5183 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1887 u108 108),Z5864,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2770,(R (R (R Z7646 u24 24) u88 88) u92 92),Z2770,Z2770⟩,Z3886⟩,⟨⟨(R Z405 u88 88),Z5306,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z2053,(R (R Z6568 u64 64) u92 92),Z2053,Z2053⟩,⟨(R u124 Z2986 124),(R Z7839 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩,(R Z4452 u90 90)⟩,⟨⟨Z1003,Z5482,Z1003,Z1003⟩,⟨(R u43 Z2223 43),(R Z7005 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3299,Z4778⟩,⟨⟨Z1625,Z5766,Z1625,Z1625⟩,⟨Z2481,(R (R (R Z7361 u16 16) u64 64) u92 92),Z2481,Z2481⟩,Z3639,(R Z5067 u78 78)⟩⟩,⟨⟨⟨Z271,(R Z5207 u84 84),Z271,Z271⟩,⟨Z1955,(R (R Z6186 u24 24) u88 88),Z1955,Z1955⟩,⟨Z2786,(R (R (R Z7672 u24 24) u64 64) u88 88),Z2786,Z2786⟩,Z4048⟩,⟨⟨Z618,(R (R Z5347 u84 84) u90 90),Z618,Z618⟩,⟨Z2069,(R Z6712 u64 64),Z2069,Z2069⟩,(R u109 (R u93 Z3141 93) 109),Z4592⟩,⟨⟨(R u93 Z1088 93),Z5502,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z2315 109),(R Z7131 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3327,Z4808⟩,⟨⟨(R u113 (R u65 Z1714 65) 113),Z5788,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2530 49),(R Z7392 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3689,(R Z5092 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z5150 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1782,Z5819,Z1782,Z1782⟩,⟨(R u124 Z2668 124),(R Z7449 u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3773⟩,⟨⟨(R u87 Z329 87),Z5268,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1986,Z6336,Z1986,Z1986⟩,⟨Z2846,(R (R Z7744 u92 92) u95 95),Z2846,Z2846⟩,Z4228⟩,⟨⟨(R Z772 u75 75),(R Z5410 u84 84),(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z2094,(R (R (R Z6920 u16 16) u24 24) u88 88),Z2094,Z2094⟩,Z3202,Z4692⟩,⟨⟨(R u87 (R u83 Z1187 83) 87),(R Z5630 u90 90),(R u87 (R u83 Z1187 83) 87),(R u87 (R u83 Z1187 83) 87)⟩,⟨(R u45 Z2336 45),(R Z7251 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3464,Z4870⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5168 u78 78),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1863,Z5842,Z1863,Z1863⟩,⟨Z2745,(R (R (R Z7577 u24 24) u64 64) u88 88),Z2745,Z2745⟩,Z3874⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5287,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z2022,(R (R Z6476 u24 24) u88 88),Z2022,Z2022⟩,⟨(R Z2891 u88 88),(R (R Z7786 u30 30) u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩,Z4336⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5466,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2200,(R (R Z6975 u24 24) u88 88),Z2200,Z2200⟩,Z3239,(R Z4761 u78 78)⟩,⟨⟨(R u93 Z1500 93),(R Z5652 u90 90),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R (R Z7333 u16 16) u24 24) u88 88) u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3581,Z4894⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5189 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u45 Z1892 45),(R (R Z5982 u24 24) u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2774,(R (R (R (R Z7651 u24 24) u64 64) u88 88) u92 92),Z2774,Z2774⟩,(R Z3988 u84 84)⟩,⟨⟨Z477,(R (R Z5314 u84 84) u90 90),Z477,Z477⟩,⟨Z2057,(R (R Z6600 u30 30) u64 64),Z2057,Z2057⟩,(R u43 Z3016 43),(R Z4468 u90 90)⟩,⟨⟨(R (R Z1010 u19 19) u24 24),Z5487,(R (R Z1010 u19 19) u24 24),(R (R Z1010 u19 19) u24 24)⟩,⟨(R u43 Z2243 43),Z7016,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u124 Z3303 124),Z4783⟩,⟨⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z5770,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R Z2486 u108 108),(R (R Z7366 u16 16) u30 30),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3654,(R (R Z5073 u78 78) u84 84)⟩⟩,⟨⟨⟨Z277,Z5214,Z277,Z277⟩,⟨Z1964,(R (R Z6253 u16 16) u92 92),Z1964,Z1964⟩,⟨Z2801,(R (R (R Z7677 u24 24) u64 64) u88 88),Z2801,Z2801⟩,(R Z4152 u78 78)⟩,⟨⟨(R u109 Z659 109),(R Z5377 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z2078,(R (R Z6778 u16 16) u64 64),Z2078,Z2078⟩,Z3158,Z4616⟩,⟨⟨Z1105,(R Z5608 u90 90),Z1105,Z1105⟩,⟨(R u109 Z2320 109),(R Z7173 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3372,(R Z4828 u90 90)⟩,⟨⟨Z1742,Z5792,Z1742,Z1742⟩,⟨(R u113 Z2551 113),(R (R Z7397 u16 16) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3712,(R Z5096 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5117 u78 78) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1769,Z5802,Z1769,Z1769⟩,⟨(R u113 Z2556 113),(R Z7422 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3735⟩,⟨⟨Z292,Z5220,Z292,Z292⟩,⟨Z1969,(R (R Z6264 u16 16) u95 95),Z1969,Z1969⟩,⟨Z2821,(R (R Z7683 u24 24) u88 88),Z2821,Z2821⟩,(R Z4172 u78 78)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5391 u84 84),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z2083,(R (R Z6839 u30 30) u92 92),Z2083,Z2083⟩,(R Z3183 u30 30),Z4628⟩,⟨⟨Z1130,(R Z5613 u90 90),Z1130,Z1130⟩,⟨(R u109 Z2325 109),(R (R Z7190 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3395,(R Z4836 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5156 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1833 u67 67) u115 115),Z5826,(R (R Z1833 u67 67) u115 115),(R (R Z1833 u67 67) u115 115)⟩,⟨(R u49 Z2688 49),(R Z7459 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3826⟩,⟨⟨(R u87 Z342 87),Z5273,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1991,(R Z6448 u64 64),Z1991,Z1991⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7758 u64 64) u92 92),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z4252⟩,⟨⟨(R u76 Z809 76),(R Z5433 u90 90),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z2100,(R (R Z6934 u24 24) u88 88),Z2100,Z2100⟩,Z3208,Z4708⟩,⟨⟨Z1322,(R Z5636 u90 90),Z1322,Z1322⟩,⟨(R u109 Z2357 109),Z7279,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3510,Z4878⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5174 u78 78),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1873,Z5852,Z1873,Z1873⟩,⟨Z2754,(R Z7601 u30 30),Z2754,Z2754⟩,Z3879⟩,⟨⟨Z388,Z5293,Z388,Z388⟩,⟨Z2046,(R (R Z6538 u92 92) u95 95),Z2046,Z2046⟩,⟨Z2956,(R (R Z7807 u64 64) u95 95),Z2956,Z2956⟩,Z4352⟩,⟨⟨Z907,Z5472,Z907,Z907⟩,⟨(R Z2205 u108 108),(R (R Z6992 u30 30) u92 92),(R Z2205 u108 108),(R Z2205 u108 108)⟩,(R u124 Z3291 124),(R Z4767 u78 78)⟩,⟨⟨(R u93 Z1547 93),Z5757,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R Z2456 u64 64),(R (R (R Z7339 u16 16) u24 24) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3615,(R (R Z5057 u78 78) u84 84)⟩⟩,⟨⟨⟨Z258,(R Z5199 u84 84),Z258,Z258⟩,⟨(R u109 Z1924 109),(R Z6065 u30 30),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2779,(R (R (R Z7656 u24 24) u30 30) u88 88),Z2779,Z2779⟩,Z4012⟩,⟨⟨(R u43 Z530 43),(R Z5321 u84 84),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z2062,Z6664,Z2062,Z2062⟩,(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),Z4564⟩,⟨⟨(R (R Z1064 u23 23) u29 29),Z5493,(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨(R u45 Z2301 45),(R Z7035 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u124 Z3308 124),(R Z4797 u84 84)⟩,⟨⟨(R (R (R Z1673 u88 88) u92 92) u95 95),Z5777,(R (R (R Z1673 u88 88) u92 92) u95 95),(R (R (R Z1673 u88 88) u92 92) u95 95)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R Z7379 u16 16),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121)⟩,Z3675,(R (R Z5081 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5121 u78 78) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1773,Z5807,Z1773,Z1773⟩,⟨Z2628,(R (R Z7430 u24 24) u88 88),Z2628,Z2628⟩,Z3760⟩,⟨⟨(R Z297 u78 78),(R Z5239 u90 90),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1976,(R Z6276 u16 16),Z1976,Z1976⟩,⟨(R u87 Z2828 87),(R (R Z7735 u30 30) u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩,(R Z4192 u84 84)⟩,⟨⟨Z724,(R Z5399 u84 84),Z724,Z724⟩,⟨Z2087,(R Z6851 u30 30),Z2087,Z2087⟩,Z3191,Z4652⟩,⟨⟨Z1141,(R Z5620 u90 90),Z1141,Z1141⟩,⟨Z2329,(R (R Z7215 u24 24) u88 88),Z2329,Z2329⟩,Z3452,Z4861⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5160 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1850,Z5831,Z1850,Z1850⟩,⟨(R u113 Z2714 113),(R Z7488 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3830⟩,⟨⟨Z354,Z5278,Z354,Z354⟩,⟨Z1995,(R (R (R Z6457 u24 24) u30 30) u88 88),Z1995,Z1995⟩,⟨Z2878,(R (R (R Z7775 u30 30) u64 64) u95 95),Z2878,Z2878⟩,(R Z4292 u84 84)⟩,⟨⟨Z813,(R Z5437 u90 90),Z813,Z813⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6959 u24 24) u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3226,(R Z4751 u78 78)⟩,⟨⟨(R (R Z1330 u25 25) u30 30),(R Z5641 u90 90),(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,⟨(R u109 Z2363 109),(R (R (R Z7295 u16 16) u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3521,Z4883⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5179 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1882,Z5858,Z1882,Z1882⟩,⟨Z2764,(R (R (R (R Z7643 u24 24) u30 30) u88 88) u92 92),Z2764,Z2764⟩,Z3883⟩,⟨⟨Z397,Z5302,Z397,Z397⟩,⟨Z2050,(R Z6562 u92 92),Z2050,Z2050⟩,⟨Z2966,(R Z7831 u64 64),Z2966,Z2966⟩,(R Z4432 u90 90)⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z5479,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u43 Z2214 43),(R Z7002 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u124 Z3296 124),Z4774⟩,⟨⟨(R (R Z1571 u78 78) u90 90),Z5762,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7354 u16 16) u92 92) u95 95),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3619,(R Z5064 u78 78)⟩⟩,⟨⟨⟨Z267,(R Z5203 u84 84),Z267,Z267⟩,⟨(R u109 Z1936 109),Z6112,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2783,(R (R (R Z7661 u24 24) u88 88) u95 95),Z2783,Z2783⟩,Z4032⟩,⟨⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R Z5326 u84 84),(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108)⟩,⟨Z2066,(R Z6700 u64 64),Z2066,Z2066⟩,(R u45 Z3113 45),Z4581⟩,⟨⟨(R u93 Z1077 93),Z5498,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z2312 45),(R (R (R Z7109 u24 24) u30 30) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3321,Z4804⟩,⟨⟨Z1678,Z5782,Z1678,Z1678⟩,⟨(R u49 Z2527 49),(R (R Z7387 u16 16) u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3684,(R (R Z5086 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5126 u78 78) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1779,Z5816,Z1779,Z1779⟩,⟨Z2651,(R (R Z7444 u30 30) u92 92),Z2651,Z2651⟩,Z3764⟩,⟨⟨Z309,(R Z5243 u90 90),Z309,Z309⟩,⟨Z1983,(R Z6312 u92 92),Z1983,Z1983⟩,⟨Z2840,(R (R (R Z7740 u30 30) u64 64) u92 92),Z2840,Z2840⟩,Z4216⟩,⟨⟨(R Z748 u16 16),(R Z5406 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2091,Z6897,Z2091,Z2091⟩,Z3198,Z4672⟩,⟨⟨(R Z1145 u88 88),(R Z5626 u90 90),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z2333 45),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3458,Z4866⟩⟩,⟨⟨⟨Z141,(R Z5165 u78 78),Z141,Z141⟩,⟨Z1859,Z5838,Z1859,Z1859⟩,⟨(R u113 Z2726 113),(R (R Z7572 u24 24) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3866⟩,⟨⟨(R Z375 u16 16),Z5284,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z2018,(R (R Z6468 u24 24) u88 88),Z2018,Z2018⟩,⟨(R Z2888 u88 88),(R Z7782 u30 30),(R Z2888 u88 88),(R Z2888 u88 88)⟩,(R Z4312 u84 84)⟩,⟨⟨Z823,(R Z5442 u90 90),Z823,Z823⟩,⟨Z2177,(R Z6970 u64 64),Z2177,Z2177⟩,(R Z3235 u64 64),(R Z4758 u78 78)⟩,⟨⟨(R u93 (R u89 Z1497 89) 93),(R Z5646 u90 90),(R u93 (R u89 Z1497 89) 93),(R u93 (R u89 Z1497 89) 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7305 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3566,Z4890⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5185 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1888 u108 108),Z5865,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2771,(R (R (R Z7648 u24 24) u88 88) u92 92),Z2771,Z2771⟩,Z3970⟩,⟨⟨Z459,Z5308,Z459,Z459⟩,⟨Z2054,(R Z6578 u30 30),Z2054,Z2054⟩,⟨Z2989,(R Z7841 u64 64),Z2989,Z2989⟩,(R Z4456 u90 90)⟩,⟨⟨Z1004,Z5483,Z1004,Z1004⟩,⟨(R u43 Z2224 43),(R Z7007 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3300,Z4779⟩,⟨⟨(R (R (R Z1646 u16 16) u24 24) u30 30),Z5767,(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R Z2482 u108 108),(R (R (R Z7362 u16 16) u30 30) u95 95),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3641,(R Z5069 u78 78)⟩⟩,⟨⟨⟨Z272,(R Z5209 u90 90),Z272,Z272⟩,⟨Z1956,(R Z6230 u64 64),Z1956,Z1956⟩,⟨Z2787,(R (R Z7673 u24 24) u88 88),Z2787,Z2787⟩,(R Z4124 u78 78)⟩,⟨⟨(R u45 Z622 45),(R (R Z5350 u84 84) u90 90),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z2072,(R (R Z6719 u24 24) u88 88),Z2072,Z2072⟩,(R u109 Z3145 109),Z4596⟩,⟨⟨Z1095,Z5504,Z1095,Z1095⟩,⟨(R u109 Z2316 109),Z7159,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3328,Z4809⟩,⟨⟨(R u113 (R u65 Z1720 65) 113),Z5789,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2532 49),(R Z7393 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3707,(R Z5093 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z5151 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1784,Z5821,Z1784,Z1784⟩,⟨(R u124 Z2671 124),(R (R Z7452 u64 64) u92 92),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3774⟩,⟨⟨(R u87 Z334 87),Z5269,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1987,(R Z6346 u64 64),Z1987,Z1987⟩,⟨Z2852,(R (R (R Z7747 u64 64) u92 92) u95 95),Z2852,Z2852⟩,Z4232⟩,⟨⟨(R (R Z773 u75 75) u95 95),(R Z5411 u84 84),(R (R Z773 u75 75) u95 95),(R (R Z773 u75 75) u95 95)⟩,⟨Z2095,(R (R Z6923 u16 16) u30 30),Z2095,Z2095⟩,Z3203,Z4696⟩,⟨⟨(R u87 Z1190 87),(R Z5631 u90 90),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u45 Z2337 45),(R (R Z7256 u64 64) u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3465,Z4874⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5170 u78 78),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1866,Z5843,Z1866,Z1866⟩,⟨Z2748,(R (R Z7589 u92 92) u95 95),Z2748,Z2748⟩,Z3875⟩,⟨⟨Z380,Z5288,Z380,Z380⟩,⟨Z2029,(R (R Z6484 u24 24) u88 88),Z2029,Z2029⟩,⟨(R Z2892 u88 88),(R (R Z7790 u30 30) u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩,Z4340⟩,⟨⟨Z883,Z5467,Z883,Z883⟩,⟨Z2201,(R (R Z6976 u24 24) u88 88),Z2201,Z2201⟩,(R Z3258 u123 123),(R Z4762 u78 78)⟩,⟨⟨(R u93 Z1501 93),Z5753,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R (R Z7334 u16 16) u24 24) u30 30) u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3608,Z4896⟩⟩,⟨⟨⟨Z244,(R Z5192 u78 78),Z244,Z244⟩,⟨(R u45 Z1904 45),(R (R Z5984 u24 24) u88 88),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2775,(R (R (R (R Z7652 u24 24) u30 30) u88 88) u95 95),Z2775,Z2775⟩,Z3992⟩,⟨⟨Z478,(R Z5317 u84 84),Z478,Z478⟩,⟨Z2058,(R Z6606 u95 95),Z2058,Z2058⟩,(R u124 Z3089 124),Z4556⟩,⟨⟨(R (R Z1011 u19 19) u24 24),Z5488,(R (R Z1011 u19 19) u24 24),(R (R Z1011 u19 19) u24 24)⟩,⟨(R u43 Z2244 43),(R Z7021 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3304,(R Z4784 u84 84)⟩,⟨⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5772,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z7368 u16 16) u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3661,(R (R (R Z5075 u78 78) u84 84) u90 90)⟩⟩,⟨⟨⟨Z283,Z5215,Z283,Z283⟩,⟨Z1965,(R (R Z6254 u16 16) u92 92),Z1965,Z1965⟩,⟨Z2804,(R (R Z7678 u24 24) u88 88),Z2804,Z2804⟩,(R Z4156 u78 78)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5378 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z2079,(R Z6784 u30 30),Z2079,Z2079⟩,(R Z3179 u64 64),Z4620⟩,⟨⟨Z1114,(R Z5609 u90 90),Z1114,Z1114⟩,⟨(R u109 Z2321 109),(R (R (R Z7176 u16 16) u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3375,(R Z4831 u90 90)⟩,⟨⟨Z1754,Z5795,Z1754,Z1754⟩,⟨(R u113 Z2552 113),(R (R Z7411 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3713,(R Z5097 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5118 u78 78) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1770,Z5803,Z1770,Z1770⟩,⟨(R u113 Z2557 113),(R (R (R Z7424 u24 24) u88 88) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3756⟩,⟨⟨(R Z294 u78 78),Z5221,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1972,(R Z6269 u16 16),Z1972,Z1972⟩,⟨(R u87 Z2822 87),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u87 Z2822 87),(R u87 Z2822 87)⟩,(R Z4176 u78 78)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5396 u84 84),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z2084,(R (R Z6840 u92 92) u95 95),Z2084,Z2084⟩,(R (R Z3184 u30 30) u64 64),Z4636⟩,⟨⟨Z1138,(R Z5615 u90 90),Z1138,Z1138⟩,⟨(R u109 Z2326 109),(R Z7193 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3397,(R Z4837 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5157 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1837,Z5827,Z1837,Z1837⟩,⟨(R u113 Z2708 113),(R (R Z7460 u30 30) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3827⟩,⟨⟨(R u87 Z346 87),Z5275,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1992,(R (R (R Z6453 u24 24) u88 88) u92 92),Z1992,Z1992⟩,⟨Z2868,(R (R Z7765 u64 64) u92 92),Z2868,Z2868⟩,(R Z4256 u84 84)⟩,⟨⟨(R u76 Z810 76),(R Z5434 u90 90),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z2101,(R Z6936 u92 92),Z2101,Z2101⟩,Z3209,Z4716⟩,⟨⟨Z1323,(R Z5637 u90 90),Z1323,Z1323⟩,⟨(R u109 Z2358 109),Z7281,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3514,Z4879⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z5176 u78 78),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1875,Z5853,Z1875,Z1875⟩,⟨Z2757,(R Z7617 u64 64),Z2757,Z2757⟩,Z3880⟩,⟨⟨Z390,Z5298,Z390,Z390⟩,⟨Z2047,(R (R Z6540 u92 92) u95 95),Z2047,Z2047⟩,⟨Z2963,Z7819,Z2963,Z2963⟩,Z4356⟩,⟨⟨Z928,Z5473,Z928,Z928⟩,⟨(R u43 Z2210 43),(R (R Z6993 u92 92) u95 95),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3292,(R Z4768 u84 84)⟩,⟨⟨(R u93 Z1549 93),Z5759,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R Z2457 u16 16),(R (R (R Z7341 u16 16) u24 24) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3616,(R Z5058 u78 78)⟩⟩,⟨⟨⟨Z261,(R Z5200 u84 84),Z261,Z261⟩,⟨(R u109 Z1925 109),Z6080,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2780,(R (R (R Z7657 u24 24) u30 30) u88 88),Z2780,Z2780⟩,Z4016⟩,⟨⟨(R u76 Z602 76),(R Z5322 u84 84),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z2063,(R Z6672 u64 64),Z2063,Z2063⟩,(R u124 (R (R (R Z3103 u92 92) u108 108) u123 123) 124),Z4568⟩,⟨⟨(R Z1067 u29 29),Z5494,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u45 Z2309 45),(R (R Z7058 u16 16) u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u124 Z3309 124),(R Z4798 u84 84)⟩,⟨⟨(R (R Z1674 u92 92) u95 95),Z5778,(R (R Z1674 u92 92) u95 95),(R (R Z1674 u92 92) u95 95)⟩,⟨(R u49 Z2523 49),(R (R Z7382 u16 16) u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3677,(R (R Z5082 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R Z5122 u78 78) u90 90),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨Z1774,Z5809,Z1774,Z1774⟩,⟨Z2635,(R (R Z7431 u24 24) u88 88),Z2635,Z2635⟩,Z3761⟩,⟨⟨(R Z298 u78 78),(R Z5240 u90 90),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1979,(R Z6288 u16 16),Z1979,Z1979⟩,⟨(R u87 Z2829 87),(R (R Z7736 u30 30) u92 92),(R u87 Z2829 87),(R u87 Z2829 87)⟩,Z4196⟩,⟨⟨Z741,(R Z5402 u84 84),Z741,Z741⟩,⟨Z2088,(R (R Z6855 u30 30) u64 64),Z2088,Z2088⟩,Z3195,Z4656⟩,⟨⟨(R Z1142 u88 88),(R Z5623 u90 90),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z2330 45),(R (R (R Z7228 u24 24) u88 88) u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3454,Z4862⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5161 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1853,Z5833,Z1853,Z1853⟩,⟨(R u113 Z2718 113),(R (R (R Z7568 u24 24) u88 88) u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3831⟩,⟨⟨Z357,Z5279,Z357,Z357⟩,⟨Z1999,(R (R (R Z6458 u24 24) u30 30) u88 88),Z1999,Z1999⟩,⟨Z2880,(R Z7776 u30 30),Z2880,Z2880⟩,(R Z4296 u84 84)⟩,⟨⟨(R u76 Z820 76),(R Z5438 u90 90),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z2155,(R Z6961 u92 92),Z2155,Z2155⟩,Z3229,(R (R Z4752 u78 78) u84 84)⟩,⟨⟨(R (R Z1332 u25 25) u30 30),(R Z5642 u90 90),(R (R Z1332 u25 25) u30 30),(R (R Z1332 u25 25) u30 30)⟩,⟨(R Z2381 u78 78),(R (R Z7297 u16 16) u92 92),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3525,Z4884⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5181 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1884 u108 108),Z5859,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2768,(R (R (R (R Z7644 u24 24) u88 88) u92 92) u95 95),Z2768,Z2768⟩,Z3884⟩,⟨⟨(R Z402 u88 88),Z5303,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z2051,(R Z6564 u92 92),Z2051,Z2051⟩,⟨(R u124 Z2983 124),Z7837,(R u124 Z2983 124),(R u124 Z2983 124)⟩,(R Z4444 u90 90)⟩,⟨⟨(R (R (R Z933 u81 81) u84 84) u90 90),Z5480,(R (R (R Z933 u81 81) u84 84) u90 90),(R (R (R Z933 u81 81) u84 84) u90 90)⟩,⟨(R u43 Z2221 43),(R Z7003 u30 30),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u124 Z3297 124),Z4776⟩,⟨⟨Z1582,Z5763,Z1582,Z1582⟩,⟨Z2475,(R (R Z7356 u16 16) u92 92),Z2475,Z2475⟩,Z3620,(R Z5065 u78 78)⟩⟩,⟨⟨⟨Z269,(R Z5204 u84 84),Z269,Z269⟩,⟨Z1939,Z6160,Z1939,Z1939⟩,⟨Z2784,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u95 95),Z2784,Z2784⟩,Z4036⟩,⟨⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R (R Z5342 u84 84) u90 90),(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108)⟩,⟨Z2067,(R Z6708 u64 64),Z2067,Z2067⟩,(R u109 Z3134 109),Z4583⟩,⟨⟨(R u93 (R u87 Z1082 87) 93),Z5499,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u109 Z2313 109),(R (R Z7112 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3322,Z4805⟩,⟨⟨(R u49 (R u1 Z1688 1) 49),Z5784,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2528 49),(R Z7388 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3686,(R (R Z5087 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z5148 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1780,Z5817,Z1780,Z1780⟩,⟨(R u124 Z2665 124),(R (R Z7445 u92 92) u95 95),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3765⟩,⟨⟨Z318,(R Z5245 u90 90),Z318,Z318⟩,⟨Z1984,(R Z6316 u30 30),Z1984,Z1984⟩,⟨Z2841,(R (R Z7741 u92 92) u95 95),Z2841,Z2841⟩,Z4220⟩,⟨⟨(R Z749 u16 16),(R Z5407 u84 84),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2092,(R Z6900 u64 64),Z2092,Z2092⟩,Z3199,Z4676⟩,⟨⟨(R Z1147 u88 88),(R Z5627 u90 90),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z2334 45),(R (R Z7248 u30 30) u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3460,Z4867⟩⟩,⟨⟨⟨Z153,(R Z5166 u78 78),Z153,Z153⟩,⟨Z1860,Z5839,Z1860,Z1860⟩,⟨Z2731,(R (R Z7574 u24 24) u88 88),Z2731,Z2731⟩,Z3868⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z5285,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z2020,(R (R Z6470 u24 24) u88 88),Z2020,Z2020⟩,⟨(R Z2889 u88 88),(R Z7783 u30 30),(R Z2889 u88 88),(R Z2889 u88 88)⟩,(R Z4320 u90 90)⟩,⟨⟨(R Z827 u78 78),Z5464,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z2178,(R (R (R Z6972 u24 24) u88 88) u92 92),Z2178,Z2178⟩,(R Z3236 u64 64),(R Z4759 u78 78)⟩,⟨⟨(R u93 (R u89 Z1498 89) 93),(R Z5648 u90 90),(R u93 (R u89 Z1498 89) 93),(R u93 (R u89 Z1498 89) 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7306 u16 16) u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3569,Z4892⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z5186 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1889 u108 108),Z5868,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2772,(R (R (R Z7649 u24 24) u88 88) u92 92),Z2772,Z2772⟩,(R Z3980 u78 78)⟩,⟨⟨Z466,Z5309,Z466,Z466⟩,⟨Z2055,(R Z6580 u30 30),Z2055,Z2055⟩,⟨(R (R Z2997 u90 90) u121 121),(R Z7842 u64 64),(R (R Z2997 u90 90) u121 121),(R (R Z2997 u90 90) u121 121)⟩,(R Z4465 u90 90)⟩,⟨⟨Z1005,Z5484,Z1005,Z1005⟩,⟨(R u43 Z2225 43),(R (R Z7008 u30 30) u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u124 Z3301 124),Z4780⟩,⟨⟨(R (R (R Z1647 u24 24) u30 30) u64 64),Z5768,(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R Z2483 u108 108),(R (R Z7363 u16 16) u30 30),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3652,(R Z5071 u78 78)⟩⟩,⟨⟨⟨Z273,Z5212,Z273,Z273⟩,⟨Z1959,(R Z6236 u16 16),Z1959,Z1959⟩,⟨Z2793,(R (R Z7674 u24 24) u88 88),Z2793,Z2793⟩,(R (R Z4128 u78 78) u84 84)⟩,⟨⟨(R u45 Z625 45),(R (R Z5351 u84 84) u90 90),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z2076,(R (R Z6736 u24 24) u88 88),Z2076,Z2076⟩,(R u109 (R u93 Z3147 93) 109),Z4600⟩,⟨⟨Z1101,Z5505,Z1101,Z1101⟩,⟨(R u109 Z2317 109),Z7160,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3337,Z4811⟩,⟨⟨(R u113 (R u65 Z1723 65) 113),Z5790,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z7394 u16 16) u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3708,(R Z5094 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z5152 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u43 Z1789 43),Z5822,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2677 u84 84) u115 115),(R Z7455 u30 30),(R (R Z2677 u84 84) u115 115),(R (R Z2677 u84 84) u115 115)⟩,Z3793⟩,⟨⟨Z335,Z5270,Z335,Z335⟩,⟨Z1988,(R Z6348 u64 64),Z1988,Z1988⟩,⟨(R Z2861 u64 64),(R (R Z7753 u64 64) u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z4236⟩,⟨⟨(R (R Z775 u75 75) u95 95),(R Z5413 u84 84),(R (R Z775 u75 75) u95 95),(R (R Z775 u75 75) u95 95)⟩,⟨Z2096,(R Z6926 u16 16),Z2096,Z2096⟩,Z3205,Z4704⟩,⟨⟨(R u87 (R u83 Z1193 83) 87),(R Z5632 u90 90),(R u87 (R u83 Z1193 83) 87),(R u87 (R u83 Z1193 83) 87)⟩,⟨(R u45 Z2338 45),(R Z7260 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3467,Z4875⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z5171 u78 78),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1867,Z5845,Z1867,Z1867⟩,⟨Z2749,(R Z7593 u92 92),Z2749,Z2749⟩,Z3876⟩,⟨⟨Z381,Z5290,Z381,Z381⟩,⟨Z2041,(R (R Z6486 u24 24) u88 88),Z2041,Z2041⟩,⟨Z2946,(R Z7792 u30 30),Z2946,Z2946⟩,Z4344⟩,⟨⟨Z894,Z5468,Z894,Z894⟩,⟨(R Z2202 u108 108),(R (R Z6978 u24 24) u88 88),(R Z2202 u108 108),(R Z2202 u108 108)⟩,(R (R Z3260 u95 95) u123 123),(R Z4763 u78 78)⟩,⟨⟨(R u93 (R u89 Z1509 89) 93),Z5754,(R u93 (R u89 Z1509 89) 93),(R u93 (R u89 Z1509 89) 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R (R Z7335 u16 16) u24 24) u88 88) u95 95),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3609,Z4897⟩⟩,⟨⟨⟨Z247,(R Z5193 u84 84),Z247,Z247⟩,⟨(R u45 Z1905 45),(R Z5992 u92 92),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2776,(R (R (R Z7653 u24 24) u30 30) u88 88),Z2776,Z2776⟩,(R Z3997 u90 90)⟩,⟨⟨(R u76 Z500 76),(R Z5318 u84 84),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z2059,(R Z6608 u95 95),Z2059,Z2059⟩,(R u124 (R (R Z3099 u108 108) u123 123) 124),Z4557⟩,⟨⟨(R (R Z1012 u19 19) u24 24),Z5489,(R (R Z1012 u19 19) u24 24),(R (R Z1012 u19 19) u24 24)⟩,⟨(R u43 Z2247 43),Z7023,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3305,(R Z4793 u84 84)⟩,⟨⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z5773,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2507 113),(R (R (R Z7369 u16 16) u30 30) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3671,(R (R Z5078 u78 78) u84 84)⟩⟩,⟨⟨⟨Z285,Z5216,Z285,Z285⟩,⟨Z1966,(R (R Z6256 u16 16) u92 92),Z1966,Z1966⟩,⟨Z2815,(R (R Z7679 u24 24) u88 88),Z2815,Z2815⟩,(R Z4160 u78 78)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5380 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z2080,(R (R (R Z6820 u24 24) u30 30) u88 88),Z2080,Z2080⟩,(R (R Z3180 u30 30) u64 64),Z4624⟩,⟨⟨(R (R Z1121 u24 24) u30 30),(R Z5610 u90 90),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨(R u109 Z2322 109),(R (R Z7178 u16 16) u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3392,(R Z4832 u90 90)⟩,⟨⟨Z1755,Z5796,Z1755,Z1755⟩,⟨(R u113 Z2553 113),(R Z7413 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3715,(R Z5098 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5119 u78 78) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1771,Z5805,Z1771,Z1771⟩,⟨(R u113 Z2558 113),(R (R (R Z7425 u24 24) u30 30) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3758⟩,⟨⟨(R Z295 u78 78),(R Z5237 u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1973,(R Z6270 u16 16),Z1973,Z1973⟩,⟨(R u87 Z2823 87),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u87 Z2823 87),(R u87 Z2823 87)⟩,(R Z4184 u78 78)⟩,⟨⟨(R Z696 u30 30),(R Z5397 u84 84),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2085,(R Z6849 u30 30),Z2085,Z2085⟩,Z3186,Z4644⟩,⟨⟨Z1139,(R Z5616 u90 90),Z1139,Z1139⟩,⟨(R u109 Z2327 109),Z7196,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3399,Z4859⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5158 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1841,Z5828,Z1841,Z1841⟩,⟨(R u113 Z2712 113),Z7475,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3828⟩,⟨⟨(R Z348 u67 67),Z5276,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1993,(R (R (R Z6454 u24 24) u88 88) u92 92),Z1993,Z1993⟩,⟨Z2871,(R (R Z7768 u64 64) u92 92),Z2871,Z2871⟩,(R Z4276 u84 84)⟩,⟨⟨Z811,(R Z5435 u90 90),Z811,Z811⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6937 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3210,Z4720⟩,⟨⟨Z1327,(R Z5638 u90 90),Z1327,Z1327⟩,⟨(R u109 Z2360 109),(R Z7291 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3517,Z4881⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5177 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1876,Z5855,Z1876,Z1876⟩,⟨Z2762,(R Z7622 u64 64),Z2762,Z2762⟩,Z3881⟩,⟨⟨Z392,Z5299,Z392,Z392⟩,⟨Z2048,(R Z6546 u92 92),Z2048,Z2048⟩,⟨Z2964,(R Z7822 u64 64),Z2964,Z2964⟩,Z4364⟩,⟨⟨(R (R (R Z930 u81 81) u84 84) u90 90),Z5476,(R (R (R Z930 u81 81) u84 84) u90 90),(R (R (R Z930 u81 81) u84 84) u90 90)⟩,⟨(R u43 Z2212 43),(R Z6997 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3293,Z4769⟩,⟨⟨(R u93 Z1554 93),Z5760,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R (R Z7342 u16 16) u24 24) u64 64) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3617,(R (R Z5060 u78 78) u90 90)⟩⟩,⟨⟨⟨Z262,(R Z5201 u84 84),Z262,Z262⟩,⟨(R u109 Z1930 109),Z6086,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2781,(R (R (R Z7658 u24 24) u30 30) u88 88),Z2781,Z2781⟩,Z4020⟩,⟨⟨(R (R u76 (R Z613 u75 75) 76) u108 108),(R Z5323 u84 84),(R (R u76 (R Z613 u75 75) 76) u108 108),(R (R u76 (R Z613 u75 75) 76) u108 108)⟩,⟨Z2064,Z6680,Z2064,Z2064⟩,Z3105,Z4572⟩,⟨⟨(R u93 (R u87 Z1070 87) 93),Z5495,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨(R u45 Z2310 45),(R Z7062 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3310,(R Z4800 u90 90)⟩,⟨⟨(R (R (R Z1676 u88 88) u92 92) u95 95),Z5779,(R (R (R Z1676 u88 88) u92 92) u95 95),(R (R (R Z1676 u88 88) u92 92) u95 95)⟩,⟨(R u49 Z2525 49),(R Z7383 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3680,(R (R Z5083 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5123 u78 78) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1775,Z5810,Z1775,Z1775⟩,⟨Z2647,(R (R Z7432 u24 24) u88 88),Z2647,Z2647⟩,Z3762⟩,⟨⟨(R Z299 u78 78),(R Z5241 u90 90),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1981,(R (R Z6292 u16 16) u64 64),Z1981,Z1981⟩,⟨(R u87 Z2833 87),(R (R Z7737 u30 30) u92 92),(R u87 Z2833 87),(R u87 Z2833 87)⟩,(R Z4203 u90 90)⟩,⟨⟨(R Z746 u16 16),(R Z5403 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2089,(R (R Z6862 u64 64) u95 95),Z2089,Z2089⟩,Z3196,Z4660⟩,⟨⟨(R Z1143 u88 88),(R Z5624 u90 90),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z2331 45),(R (R (R Z7229 u24 24) u30 30) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3455,Z4863⟩⟩,⟨⟨⟨Z87,(R Z5163 u78 78),Z87,Z87⟩,⟨Z1856,Z5834,Z1856,Z1856⟩,⟨(R u113 Z2719 113),(R (R (R Z7569 u24 24) u30 30) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3854⟩,⟨⟨Z360,Z5280,Z360,Z360⟩,⟨Z2006,(R (R (R Z6460 u24 24) u30 30) u88 88),Z2006,Z2006⟩,⟨Z2883,(R Z7777 u30 30),Z2883,Z2883⟩,(R Z4300 u84 84)⟩,⟨⟨(R u76 Z821 76),(R Z5439 u90 90),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z2175,(R Z6962 u30 30),Z2175,Z2175⟩,(R Z3232 u64 64),(R Z4753 u78 78)⟩,⟨⟨Z1424,(R Z5643 u90 90),Z1424,Z1424⟩,⟨Z2382,(R (R Z7298 u16 16) u30 30),Z2382,Z2382⟩,Z3531,Z4888⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5182 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1885 u108 108),Z5862,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2769,(R (R (R Z7645 u24 24) u88 88) u92 92),Z2769,Z2769⟩,Z3885⟩,⟨⟨(R Z404 u88 88),Z5305,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z2052,(R (R Z6566 u64 64) u92 92),Z2052,Z2052⟩,⟨(R u124 Z2984 124),Z7838,(R u124 Z2984 124),(R u124 Z2984 124)⟩,(R Z4448 u90 90)⟩,⟨⟨(R (R Z934 u81 81) u90 90),Z5481,(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R u43 Z2222 43),(R Z7004 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3298,Z4777⟩,⟨⟨(R (R (R Z1594 u23 23) u27 27) u29 29),Z5764,(R (R (R Z1594 u23 23) u27 27) u29 29),(R (R (R Z1594 u23 23) u27 27) u29 29)⟩,⟨Z2477,(R (R Z7360 u16 16) u92 92),Z2477,Z2477⟩,Z3635,(R Z5066 u78 78)⟩⟩,⟨⟨⟨Z270,(R Z5206 u84 84),Z270,Z270⟩,⟨Z1943,(R Z6168 u64 64),Z1943,Z1943⟩,⟨Z2785,(R (R Z7669 u24 24) u88 88),Z2785,Z2785⟩,Z4044⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R (R Z5346 u84 84) u90 90),(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨Z2068,(R Z6710 u64 64),Z2068,Z2068⟩,(R u109 Z3139 109),Z4588⟩,⟨⟨(R u93 (R u87 Z1083 87) 93),Z5501,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R u109 Z2314 109),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3325,Z4807⟩,⟨⟨(R u49 (R u1 Z1697 1) 49),Z5785,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z7391 u16 16) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3688,(R (R Z5089 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z5149 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1781,Z5818,Z1781,Z1781⟩,⟨Z2666,(R Z7447 u92 92),Z2666,Z2666⟩,Z3769⟩,⟨⟨Z328,(R Z5246 u90 90),Z328,Z328⟩,⟨Z1985,Z6328,Z1985,Z1985⟩,⟨Z2843,(R (R Z7742 u92 92) u95 95),Z2843,Z2843⟩,Z4224⟩,⟨⟨Z752,(R Z5408 u84 84),Z752,Z752⟩,⟨Z2093,(R (R Z6905 u24 24) u88 88),Z2093,Z2093⟩,Z3200,Z4680⟩,⟨⟨(R u87 (R u83 Z1186 83) 87),(R Z5628 u90 90),(R u87 (R u83 Z1186 83) 87),(R u87 (R u83 Z1186 83) 87)⟩,⟨(R u45 Z2335 45),(R (R Z7249 u92 92) u95 95),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3462,Z4869⟩⟩,⟨⟨⟨Z160,(R Z5167 u78 78),Z160,Z160⟩,⟨Z1862,Z5841,Z1862,Z1862⟩,⟨Z2734,(R (R Z7576 u24 24) u88 88),Z2734,Z2734⟩,Z3873⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z5286,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z2021,(R (R Z6472 u24 24) u88 88),Z2021,Z2021⟩,⟨(R Z2890 u88 88),(R Z7785 u30 30),(R Z2890 u88 88),(R Z2890 u88 88)⟩,Z4332⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5465,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2180,(R (R (R Z6973 u24 24) u30 30) u88 88),Z2180,Z2180⟩,Z3237,(R Z4760 u78 78)⟩,⟨⟨(R u93 (R u89 Z1499 89) 93),(R Z5649 u90 90),(R u93 (R u89 Z1499 89) 93),(R u93 (R u89 Z1499 89) 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7320 u16 16) u24 24) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3570,Z4893⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5188 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1890,Z5871,Z1890,Z1890⟩,⟨Z2773,(R (R (R Z7650 u24 24) u88 88) u92 92),Z2773,Z2773⟩,Z3984⟩,⟨⟨Z476,Z5312,Z476,Z476⟩,⟨Z2056,(R (R Z6598 u30 30) u64 64),Z2056,Z2056⟩,⟨(R u43 Z3011 43),(R Z7852 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩,(R Z4467 u90 90)⟩,⟨⟨Z1009,Z5486,Z1009,Z1009⟩,⟨(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123),(R (R Z7015 u64 64) u95 95),(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123)⟩,(R u124 Z3302 124),Z4782⟩,⟨⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5769,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2484 u108 108),(R (R Z7364 u16 16) u30 30),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3653,(R Z5072 u78 78)⟩⟩,⟨⟨⟨Z276,Z5213,Z276,Z276⟩,⟨Z1962,(R (R (R Z6248 u16 16) u24 24) u88 88),Z1962,Z1962⟩,⟨Z2795,(R (R Z7675 u24 24) u88 88),Z2795,Z2795⟩,(R Z4132 u78 78)⟩,⟨⟨(R u45 Z627 45),(R Z5376 u84 84),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z2077,Z6742,Z2077,Z2077⟩,(R u109 (R u93 Z3151 93) 109),Z4604⟩,⟨⟨Z1102,Z5508,Z1102,Z1102⟩,⟨(R u109 Z2319 109),(R Z7162 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3357,Z4812⟩,⟨⟨Z1731,Z5791,Z1731,Z1731⟩,⟨(R u113 Z2550 113),(R (R Z7396 u16 16) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3710,(R Z5095 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z5153 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u43 Z1802 43),Z5823,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2681,(R Z7456 u30 30),Z2681,Z2681⟩,Z3799⟩,⟨⟨(R u87 Z336 87),Z5271,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1989,(R (R Z6402 u24 24) u88 88),Z1989,Z1989⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7755 u92 92),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z4240⟩,⟨⟨(R (R Z776 u75 75) u95 95),(R Z5414 u84 84),(R (R Z776 u75 75) u95 95),(R (R Z776 u75 75) u95 95)⟩,⟨Z2097,(R Z6928 u16 16),Z2097,Z2097⟩,Z3206,Z4705⟩,⟨⟨(R (R (R u87 Z1198 87) u88 88) u95 95),(R Z5633 u90 90),(R (R (R u87 Z1198 87) u88 88) u95 95),(R (R (R u87 Z1198 87) u88 88) u95 95)⟩,⟨(R u45 Z2339 45),(R Z7263 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3495,Z4876⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5172 u78 78),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1869,Z5846,Z1869,Z1869⟩,⟨Z2750,(R (R Z7596 u64 64) u92 92),Z2750,Z2750⟩,Z3877⟩,⟨⟨Z384,Z5291,Z384,Z384⟩,⟨Z2043,(R (R (R Z6490 u24 24) u64 64) u88 88),Z2043,Z2043⟩,⟨Z2952,(R (R Z7793 u30 30) u64 64),Z2952,Z2952⟩,Z4345⟩,⟨⟨Z897,Z5469,Z897,Z897⟩,⟨(R Z2203 u108 108),(R (R Z6980 u24 24) u88 88),(R Z2203 u108 108),(R Z2203 u108 108)⟩,(R (R Z3262 u95 95) u123 123),(R Z4764 u78 78)⟩,⟨⟨(R u93 (R u89 Z1510 89) 93),Z5755,(R u93 (R u89 Z1510 89) 93),(R u93 (R u89 Z1510 89) 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7336 u16 16) u24 24) u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3613,Z4900⟩⟩,⟨⟨⟨Z249,(R (R Z5195 u84 84) u90 90),Z249,Z249⟩,⟨Z1913,Z6008,Z1913,Z1913⟩,⟨Z2777,(R (R (R Z7654 u24 24) u30 30) u88 88),Z2777,Z2777⟩,(R Z3999 u90 90)⟩,⟨⟨(R (R (R Z510 u73 73) u78 78) u90 90),(R Z5319 u84 84),(R (R (R Z510 u73 73) u78 78) u90 90),(R (R (R Z510 u73 73) u78 78) u90 90)⟩,⟨Z2060,(R (R Z6628 u64 64) u95 95),Z2060,Z2060⟩,(R u124 (R (R Z3100 u92 92) u123 123) 124),Z4559⟩,⟨⟨(R (R Z1014 u19 19) u24 24),Z5490,(R (R Z1014 u19 19) u24 24),(R (R Z1014 u19 19) u24 24)⟩,⟨(R u45 Z2299 45),(R Z7026 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3306,(R Z4794 u84 84)⟩,⟨⟨Z1667,Z5774,Z1667,Z1667⟩,⟨(R u113 Z2509 113),(R (R Z7375 u16 16) u95 95),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3672,(R (R Z5079 u78 78) u84 84)⟩⟩,⟨⟨⟨Z286,Z5217,Z286,Z286⟩,⟨Z1967,(R (R Z6260 u16 16) u30 30),Z1967,Z1967⟩,⟨Z2816,(R (R (R Z7681 u24 24) u64 64) u88 88),Z2816,Z2816⟩,(R Z4164 u78 78)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5381 u84 84),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z2081,(R (R Z6823 u24 24) u88 88),Z2081,Z2081⟩,(R (R Z3181 u30 30) u64 64),Z4625⟩,⟨⟨Z1127,(R Z5611 u90 90),Z1127,Z1127⟩,⟨(R u109 Z2323 109),(R Z7186 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3393,(R Z4833 u90 90)⟩,⟨⟨Z1756,Z5797,Z1756,Z1756⟩,⟨(R u113 Z2554 113),(R Z7414 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3716,(R Z5100 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29679 ok29679)
