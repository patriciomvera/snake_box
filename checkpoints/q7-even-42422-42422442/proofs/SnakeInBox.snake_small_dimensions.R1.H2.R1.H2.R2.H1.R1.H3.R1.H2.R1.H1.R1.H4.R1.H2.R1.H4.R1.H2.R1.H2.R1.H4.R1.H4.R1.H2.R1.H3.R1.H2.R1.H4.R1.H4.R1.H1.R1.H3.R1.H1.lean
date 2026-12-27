import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s38279 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 115457101795695841518534718) (lf 7674728344649111994430) (lf 57349)) (node (lf 303139) (lf 8265006115321614434320) (lf 303139) (lf 303139)) (node (lf 11732696719620923932702) (lf 139653010145376) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 2056347) (lf 7674674271766769500168) (lf 2056347) (lf 2056347))) (node (node (lf 110510650499207) (lf 3326247) (lf 110510650499207) (lf 110510650499207)) (node (lf 10994736881380117200906) (lf 94568603549726) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5302198343) (lf 1004417076045676564) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 8707628896098669903892) (lf 7315693637) (lf 7315693637))) (node (node (lf 1225023082331250702) (lf 3359067) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 16174686381) (lf 102266795671606) (lf 16174686381) (lf 16174686381)) (node (lf 8707854109071898132676) (lf 1062972118746890278) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016824868412175078228012) (lf 747687702123823140) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10330573011789929414664) (lf 878307492667850806) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653869361651925142) (lf 8265096213702441074752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632852) (lf 129757338239036) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913395) (lf 936842186350624810) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1335431) (lf 3195139) (lf 1335431) (lf 1335431)) (node (lf 1876133) (lf 116557896908816) (lf 1876133) (lf 1876133)) (node (lf 17114325175) (lf 1004399483054063624) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 8707800026287440527368) (lf 16980353229) (lf 16980353229))) (node (node (lf 1171595) (lf 3277107) (lf 1171595) (lf 1171595)) (node (lf 59926672416805) (lf 8265006123018195828766) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259970569) (lf 122608298491966) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 1044916484390223892) (lf 1892455) (lf 1892455))) (node (node (lf 114910844690577) (lf 3228009) (lf 114910844690577) (lf 114910844690577)) (node (lf 63225878437907) (lf 7379562422871689527354) (lf 63225878437907) (lf 63225878437907)) (node (lf 8781650092566125297806) (lf 1044951123436044330) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 130307497500845) (lf 828752495416639524) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3959644171) (lf 1135012670153392192) (lf 3959644171) (lf 3959644171)) (node (lf 1581241) (lf 112163608428616) (lf 1581241) (lf 1581241)) (node (lf 1777875) (lf 1071972723750453328) (lf 1777875) (lf 1777875)) (node (lf 16443662549) (lf 828759092486406192) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 10000343173) (lf 3375377) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298439) (lf 100065759117336) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115691389089) (lf 950349690858405902) (lf 106115691389089) (lf 106115691389089)) (node (lf 8302034753247350751392) (lf 8707601871202370748430) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1679493) (lf 3277119) (lf 1679493) (lf 1679493)) (node (lf 16040468651) (lf 1080987066475216926) (lf 16040468651) (lf 16040468651)) (node (lf 128107132035209) (lf 1004396186398179364) (lf 128107132035209) (lf 128107132035209)) (node (lf 197919140266084) (lf 828755800662409258) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 1243039678253408260) (lf 3424627) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 16443187379) (lf 113262180548666) (lf 16443187379) (lf 16443187379)) (node (lf 123709085573325) (lf 1004410480854859824) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192090831) (lf 8781587017975575740452) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 120957017735316) (lf 131956429316192) (lf 120957017735316) (lf 120957017735316)) (node (lf 105015911211163) (lf 113263388508236) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288981) (lf 7674512142180183867400) (lf 6510288981) (lf 6510288981)) (node (lf 8523849851) (lf 9003074054247129382960) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13355786375) (lf 3408159) (lf 13355786375) (lf 13355786375)) (node (lf 15637717129) (lf 1080976070956122136) (lf 15637717129) (lf 15637717129)) (node (lf 46734412128261) (lf 1044957718626762766) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925351) (lf 765699907515662356) (lf 1925351) (lf 1925351))) (node (node (lf 10671497359) (lf 3440973) (lf 10671497359) (lf 10671497359)) (node (lf 16040583311) (lf 109962706092076) (lf 16040583311) (lf 16040583311)) (node (lf 1679437) (lf 1062972118612672548) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 1098975076840013872) (lf 7449960491) (lf 7449960491))) (node (node (lf 3691192343) (lf 9663963152) (lf 3691192343) (lf 3691192343)) (node (lf 31339772796967) (lf 1080973874617188416) (lf 31339772796967) (lf 31339772796967)) (node (lf 132506252353681) (lf 122607895019576) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192107217) (lf 1071947978161750054) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12953329823) (lf 86871082516496) (lf 12953329823) (lf 12953329823)) (node (lf 1423205656265465914) (lf 1144046260572897358) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 679963) (lf 747672308961034248) (lf 679963) (lf 679963)) (node (lf 8389566525) (lf 1071961172301299772) (lf 8389566525) (lf 8389566525))))) (node (node (node (node (lf 90119) (lf 140204310388927) (lf 8707800059272789360708) (lf 90119)) (node (lf 1351843) (lf 9371810759746200797200) (lf 1351843) (lf 1351843)) (node (lf 140200686117051) (lf 139654889193596) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510321741) (lf 936823494652952584) (lf 6510321741) (lf 6510321741))) (node (node (lf 9731907717) (lf 3260715) (lf 9731907717) (lf 9731907717)) (node (lf 12550758539) (lf 8264961087021922041886) (lf 12550758539) (lf 12550758539)) (node (lf 13893181639) (lf 1098994317488193556) (lf 13893181639) (lf 13893181639)) (node (lf 6778560549) (lf 792714902304587796) (lf 6778560549) (lf 6778560549))) (node (node (lf 10805715087) (lf 3375457) (lf 10805715087) (lf 10805715087)) (node (lf 12953460881) (lf 105565330604086) (lf 12953460881) (lf 12953460881)) (node (lf 61028197556239) (lf 1004399485335765034) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057873069) (lf 7010528450110397169700) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 88520954912905) (lf 13087752250) (lf 88520954912905) (lf 88520954912905)) (node (lf 1515577) (lf 9371900858127027437632) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406084) (lf 134155384815676) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846332147) (lf 1098971775351881770) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 1324114369164140578) (lf 1144046256412147728) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1581121) (lf 950363984107126792) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 8781713103371979554824) (lf 794719) (lf 794719))) (node (node (lf 10403045515) (lf 3211577) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577771) (lf 109961766567966) (lf 130304007577771) (lf 130304007577771)) (node (lf 99135754527527676485877768) (lf 122609506451536) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927719) (lf 792723705108496420) (lf 7449927719) (lf 7449927719))) (node (node (lf 10134659219) (lf 3178861) (lf 10134659219) (lf 10134659219)) (node (lf 11289920815357025861650) (lf 8265006138411358617658) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 44535523156041) (lf 1071972721200316458) (lf 44535523156041) (lf 44535523156041)) (node (lf 8855504637150434525356) (lf 936838887815741476) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1532059) (lf 1008916280780783688) (lf 1532059) (lf 1532059)) (node (lf 1531963) (lf 1080980472223924296) (lf 1531963) (lf 1531963)) (node (lf 1777815) (lf 1071984269629177960) (lf 1777815) (lf 1777815)) (node (lf 16443547861) (lf 936845484885508144) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1351813) (lf 3178773) (lf 1351813) (lf 1351813)) (node (lf 15637733541) (lf 7379562404179991855128) (lf 15637733541) (lf 15637733541)) (node (lf 106115624272048) (lf 1004396184921784334) (lf 106115624272048) (lf 106115624272048)) (node (lf 843877) (lf 8707628892800135020558) (lf 843877) (lf 843877))) (node (node (lf 17043571204107) (lf 3178821) (lf 17043571204107) (lf 17043571204107)) (node (lf 12819243151) (lf 1135039058096914462) (lf 12819243151) (lf 12819243151)) (node (lf 8560226109437932765320) (lf 950360687451242532) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 197919140249672) (lf 1044928582776586282) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 14295408787) (lf 3309941) (lf 14295408787) (lf 14295408787)) (node (lf 12416491669) (lf 1080987068354265146) (lf 12416491669) (lf 12416491669)) (node (lf 114912858284177) (lf 1044957720908464176) (lf 114912858284177) (lf 114912858284177)) (node (lf 16175194343) (lf 765703200144965670) (lf 16175194343) (lf 16175194343))) (node (node (lf 10551960982613777399822) (lf 1966275) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 855786745484361882) (lf 1080987069562224716) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510288921) (lf 87970057519112) (lf 6510288921) (lf 6510288921)) (node (lf 16980599027) (lf 8707718984583891894322) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 7305658333200028598407) (lf 3522847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15637880969) (lf 1080977170467766296) (lf 15637880969) (lf 15637880969)) (node (lf 117111747322053) (lf 950349691261059092) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 6493992585651732906004) (lf 1990891) (lf 1990891))) (node (node (lf 13892706443) (lf 3440975) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176731369614) (lf 8265096202707324796972) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 12249124504285802504266) (lf 950356289538883622) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 15906726059) (lf 1062950677867495480) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268893319) (lf 10939990040) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123407855638) (lf 7600977398250670227520) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8855446076609906966672) (lf 1044951124375568440) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507191877809) (lf 6789194546121779052586) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 123705863954585) (lf 6863008529720864587792) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738356244535) (lf 123159530176596) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810643) (lf 6789167505832317108232) (lf 1810643) (lf 1810643)) (node (lf 139105067245805) (lf 1062957271447273532) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1148553160883421374) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 9371846788543219826704) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 116009215262728) (lf 17114341567) (lf 17114341567)) (node (lf 8389369933) (lf 1098953083654209544) (lf 8389369933) (lf 8389369933))) (node (node (lf 110511187435657) (lf 3211569) (lf 110511187435657) (lf 110511187435657)) (node (lf 1417261) (lf 8264979101420431556638) (lf 1417261) (lf 1417261)) (node (lf 13893165191) (lf 116009886548010) (lf 13893165191) (lf 13893165191)) (node (lf 15638241445) (lf 8560081965106489327636) (lf 15638241445) (lf 15638241445))) (node (node (lf 114908697059465) (lf 3514795) (lf 114908697059465) (lf 114908697059465)) (node (lf 16174686381) (lf 112162400469046) (lf 16174686381) (lf 16174686381)) (node (lf 100949364644900102929432590) (lf 116009885728810) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091621) (lf 792723698397610020) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7969714099905612644488) (lf 954868679756480547) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 171527639580696) (lf 9371954901322555981888) (lf 171527639580696) (lf 171527639580696)) (node (lf 729171) (lf 1044957721847988286) (lf 729171) (lf 729171)) (node (lf 9224480056519836713138) (lf 8707718980185845383210) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 1499303) (lf 7084261376612771282968) (lf 1499303) (lf 1499303)) (node (lf 35738356228145) (lf 1004417075240370184) (lf 35738356228145) (lf 35738356228145)) (node (lf 1843423) (lf 792721504877281294) (lf 1843423) (lf 1843423))) (node (node (lf 13624500363) (lf 3326265) (lf 13624500363) (lf 13624500363)) (node (lf 11879686309) (lf 9298077834343338311710) (lf 11879686309) (lf 11879686309)) (node (lf 114912455614601) (lf 129757338665068) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 1044925284241702948) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013756563) (lf 3309933) (lf 12013756563) (lf 12013756563)) (node (lf 16308953267) (lf 9371810782835944980538) (lf 16308953267) (lf 16308953267)) (node (lf 44535523123217) (lf 950357389721616432) (lf 44535523123217) (lf 44535523123217)) (node (lf 1957999) (lf 1098968476816998436) (lf 1957999) (lf 1957999))) (node (node (lf 12550627475) (lf 13423370312) (lf 12550627475) (lf 12550627475)) (node (lf 67624193466427) (lf 9298167929425630068808) (lf 67624193466427) (lf 67624193466427)) (node (lf 1827015) (lf 1099008066416705644) (lf 1827015) (lf 1827015)) (node (lf 8523800631) (lf 1098975073886765104) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 13221798021) (lf 3293461) (lf 13221798021) (lf 13221798021)) (node (lf 12416508041) (lf 8265006119719660945432) (lf 12416508041) (lf 12416508041)) (node (lf 106115221553312) (lf 1004403881503293454) (lf 106115221553312) (lf 106115221553312)) (node (lf 942183) (lf 855761998687207438) (lf 942183) (lf 942183))) (node (node (lf 9961593089371192508422) (lf 3293509) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11476983951) (lf 1080963977670213676) (lf 11476983951) (lf 11476983951)) (node (lf 1663051) (lf 1004407181514620964) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 828759099197292592) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10268876933) (lf 3187075) (lf 10268876933) (lf 10268876933)) (node (lf 101167016476820) (lf 16107651130) (lf 101167016476820) (lf 101167016476820)) (node (lf 123709085556937) (lf 1071979318672736304) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718443) (lf 7674638259462424887334) (lf 17114718443) (lf 17114718443))) (node (node (lf 105014032031887) (lf 17047249022) (lf 105014032031887) (lf 105014032031887)) (node (lf 1126002723126591642) (lf 16107798604) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14564368537) (lf 1098966279136378888) (lf 14564368537) (lf 14564368537)) (node (lf 17114816747) (lf 1044936275599523896) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 40133852209157) (lf 3260709) (lf 40133852209157) (lf 40133852209157)) (node (lf 1044936279761125512) (lf 9298113859841822457880) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 125908377247941) (lf 950356288330924052) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 6494001592850987663380) (lf 1990819) (lf 1990819))) (node (node (lf 13892837519) (lf 3375445) (lf 13892837519) (lf 13892837519)) (node (lf 35737416605713) (lf 16107536428) (lf 35737416605713) (lf 35737416605713)) (node (lf 15906480331) (lf 122606687060006) (lf 15906480331) (lf 15906480331)) (node (lf 16846250155) (lf 127554087092284) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671546503) (lf 13087522846) (lf 10671546503) (lf 10671546503)) (node (lf 101717107957927) (lf 9298077853035035983936) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745107) (lf 122608700391484) (lf 1745107) (lf 1745107)) (node (lf 132506789224625) (lf 8560081977201117233194) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12953329817) (lf 9371765723749927010320) (lf 12953329817) (lf 12953329817)) (node (lf 69823350956087) (lf 1135039061720793172) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827027) (lf 8560054936911655288840) (lf 1827027) (lf 1827027)) (node (lf 139105000128732) (lf 1062963868517138492) (lf 139105000128732) (lf 139105000128732))))) (node (node (node (node (lf 1335429) (lf 8523620417) (lf 1335429) (lf 1335429)) (node (lf 1315106069256880132) (lf 9371864802941729341456) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12819325087) (lf 1004393985495842824) (lf 12819325087) (lf 12819325087)) (node (lf 1843421) (lf 8707718961494147710984) (lf 1843421) (lf 1843421))) (node (node (lf 1138699) (lf 3326257) (lf 1138699) (lf 1138699)) (node (lf 33538124898341) (lf 7379562407478526738462) (lf 33538124898341) (lf 33538124898341)) (node (lf 40136939708425) (lf 122607493185586) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 828743699323617300) (lf 16443547845) (lf 16443547845))) (node (node (lf 14026940553) (lf 3228003) (lf 14026940553) (lf 14026940553)) (node (lf 16174817457) (lf 9371954895824997842998) (lf 16174817457) (lf 16174817457)) (node (lf 131405532717199) (lf 950367284923760682) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091565) (lf 8560081973902582349860) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7969822190145161560200) (lf 131954281570368) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416639129) (lf 138551351017536) (lf 12416639129) (lf 12416639129)) (node (lf 679959) (lf 950373883738456132) (lf 679959) (lf 679959)) (node (lf 13724936101522781798484) (lf 8707908131370195288106) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 2483200005) (lf 3293449) (lf 2483200005) (lf 2483200005)) (node (lf 15503646887) (lf 7822194189957278826520) (lf 15503646887) (lf 15503646887)) (node (lf 4362575929) (lf 1071979315988381704) (lf 4362575929) (lf 4362575929)) (node (lf 1843297) (lf 936836692953399310) (lf 1843297) (lf 1843297))) (node (node (lf 1187973) (lf 3244349) (lf 1187973) (lf 1187973)) (node (lf 1062946280693907620) (lf 9371873817837565493278) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912455598217) (lf 134155385176180) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 91270203015206) (lf 16040911015) (lf 16040911015))) (node (node (lf 46730922074117) (lf 3244399) (lf 46730922074117) (lf 46730922074117)) (node (lf 133603213598867) (lf 112162668904506) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750395921) (lf 116010288382000) (lf 53331750395921) (lf 53331750395921)) (node (lf 1648378493627318350) (lf 7674728330355460833316) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 1269909) (lf 13826023502) (lf 1269909) (lf 1269909)) (node (lf 94905178124558541550600218) (lf 139651399532616) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1630359) (lf 7674485120582419595272) (lf 1630359) (lf 1630359)) (node (lf 17114783927) (lf 8707746005082144538672) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 2617368583) (lf 3424537) (lf 2617368583) (lf 2617368583)) (node (lf 11879620745) (lf 9371810764144247308312) (lf 11879620745) (lf 11879620745)) (node (lf 1663171) (lf 1004410478573158414) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 1062927584633257998) (lf 1925349) (lf 1925349))) (node (node (lf 113809185431691) (lf 3424585) (lf 113809185431691) (lf 113809185431691)) (node (lf 16040419471) (lf 1080966176693501996) (lf 16040419471) (lf 16040419471)) (node (lf 15772262603) (lf 1004417077119418404) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461640) (lf 936845490254381104) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1745045) (lf 3506559) (lf 1745045) (lf 1745045)) (node (lf 134152365310100) (lf 139650460008506) (lf 134152365310100) (lf 134152365310100)) (node (lf 132505178579089) (lf 1004410480989077554) (lf 132505178579089) (lf 132505178579089)) (node (lf 16040911055) (lf 882796790993616934) (lf 16040911055) (lf 16040911055))) (node (node (lf 8191210140627843072142) (lf 6862900443329807499280) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570860077) (lf 116562057658446) (lf 68723570860077) (lf 68723570860077)) (node (lf 1008925627771322520) (lf 7010501413119470108680) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 9372081034555501134010) (lf 882809985133166652) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 9740205143286557491204) (lf 3211559) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10994520700901422022666) (lf 16107372568) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8412634141899923931268) (lf 122605479100436) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 6789167512429386874900) (lf 7852597349) (lf 7852597349))) (node (node (lf 44531361898505) (lf 3539285) (lf 44531361898505) (lf 44531361898505)) (node (lf 167130062790672) (lf 7084387493895012302902) (lf 167130062790672) (lf 167130062790672)) (node (lf 15906513101) (lf 950373881725190182) (lf 15906513101) (lf 15906513101)) (node (lf 68726792233005) (lf 1062953976402378814) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1253401) (lf 11543085091) (lf 1253401) (lf 1253401)) (node (lf 105015642841239) (lf 1080977173152120896) (lf 105015642841239) (lf 105015642841239)) (node (lf 1744981) (lf 127558314950716) (lf 1744981) (lf 1744981)) (node (lf 1085498367919390896) (lf 828755793951522858) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 15101075617) (lf 9297996761853464100880) (lf 15101075617) (lf 15101075617)) (node (lf 69823216705567) (lf 16107962464) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056403) (lf 8707655911099364409352) (lf 2056403) (lf 2056403)) (node (lf 2089087) (lf 1099005860212703292) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 90117) (lf 140204578889967) (lf 8560172060188781084734) (lf 90117)) (node (lf 319523) (lf 1080969473349386256) (lf 319523) (lf 319523)) (node (lf 106115691405495) (lf 16913399932) (lf 106115691405495) (lf 106115691405495)) (node (lf 9224371956932425629850) (lf 8707691939896383438856) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 10268778631) (lf 3162411) (lf 10268778631) (lf 10268778631)) (node (lf 12550774955) (lf 6863008537417445982238) (lf 12550774955) (lf 12550774955)) (node (lf 6912811079) (lf 1044957719029415956) (lf 6912811079) (lf 6912811079)) (node (lf 7315693605) (lf 8781415872393642328084) (lf 7315693605) (lf 7315693605))) (node (node (lf 10035389090457605750792) (lf 3391835) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1581233) (lf 9371783759039157452854) (lf 1581233) (lf 1581233)) (node (lf 1695823) (lf 1071979318001647654) (lf 1695823) (lf 1695823)) (node (lf 13429788191944442740780) (lf 6494019616045590200356) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10330573028832560988180) (lf 13087719478) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076626847213796245654) (lf 1080980471687053376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771141) (lf 130856044576828) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852679219) (lf 1044928579018129450) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 15369347237) (lf 1080987065535692816) (lf 15369347237) (lf 15369347237)) (node (lf 140200551833759) (lf 950360685572194312) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810637) (lf 8781587002582412951560) (lf 1810637) (lf 1810637))) (node (node (lf 1269899) (lf 3424567) (lf 1269899) (lf 1269899)) (node (lf 59927477755949) (lf 1080969474288910366) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729796874249) (lf 116011631378500) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 1062930883168141332) (lf 7449944167) (lf 7449944167))) (node (node (lf 7674638256168252850312) (lf 3260777) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11289668611578869858322) (lf 7527136375461634375738) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8781650092566125265038) (lf 1044957720505810986) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127393965) (lf 8707691955289546227748) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1302683) (lf 1144021520621748288) (lf 1302683) (lf 1302683)) (node (lf 12953526425) (lf 8265069196502723313736) (lf 12953526425) (lf 12953526425)) (node (lf 1827033) (lf 1098994321514725456) (lf 1827033) (lf 1827033)) (node (lf 139104664461525) (lf 8707691961886615994416) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 11074084997) (lf 3440913) (lf 11074084997) (lf 11074084997)) (node (lf 11879637157) (lf 7084387477402337886232) (lf 11879637157) (lf 11879637157)) (node (lf 106115691323553) (lf 1004392886386851854) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013431976714764448) (lf 747675607495917582) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1679533) (lf 3350935) (lf 1679533) (lf 1679533)) (node (lf 12819243175) (lf 123155906297886) (lf 12819243175) (lf 12819243175)) (node (lf 128107668906121) (lf 950356289404665892) (lf 128107668906121) (lf 128107668906121)) (node (lf 1621353597059760200) (lf 93469226270762) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10268876947) (lf 3178869) (lf 10268876947) (lf 10268876947)) (node (lf 12013838485) (lf 9298086856935755857978) (lf 12013838485) (lf 12013838485)) (node (lf 132505178595533) (lf 950373882396278832) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194347) (lf 8707908128071660404772) (lf 16175194347) (lf 16175194347))) (node (node (lf 1302559) (lf 15033983072) (lf 1302559) (lf 1302559)) (node (lf 138001528610987) (lf 9298086866831360507980) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973385289) (lf 738678308946083848) (lf 5973385289) (lf 5973385289)) (node (lf 8389615675) (lf 882803388063383602) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10134610055) (lf 3440927) (lf 10134610055) (lf 10134610055)) (node (lf 12416589961) (lf 112160387203096) (lf 12416589961) (lf 12416589961)) (node (lf 97926681079912863791333380) (lf 1071979316391034894) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 792721505279934484) (lf 1990887) (lf 1990887))) (node (node (lf 13892722831) (lf 3457357) (lf 13892722831) (lf 13892722831)) (node (lf 855780697633505422) (lf 112161729380396) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 59928820162629) (lf 1071979317867429924) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 97867272781874) (lf 16040960235) (lf 16040960235))) (node (node (lf 3691241495) (lf 10939924496) (lf 3691241495) (lf 3691241495)) (node (lf 34638441930791) (lf 109964048269376) (lf 34638441930791) (lf 34638441930791)) (node (lf 8855446076609906966728) (lf 1004407182856798264) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192107185) (lf 1098969576328626214) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 15100813471) (lf 9371657637358869921808) (lf 15100813471) (lf 15100813471)) (node (lf 1423205656064114732) (lf 138552290541646) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 614427) (lf 7674593206973476683784) (lf 614427) (lf 614427)) (node (lf 8389500989) (lf 1098982770468175932) (lf 8389500989) (lf 8389500989))))) (node (node (node (node (lf 155655) (lf 1148555360443678942) (lf 8707908152260916215888) (lf 155655)) (node (lf 1368227) (lf 8265042144118633463824) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 122607358337072) (lf 12953575607) (lf 12953575607)) (node (lf 8389402717) (lf 1044909887320457224) (lf 8389402717) (lf 8389402717))) (node (node (lf 10268778629) (lf 3309867) (lf 10268778629) (lf 10268778629)) (node (lf 15772115115) (lf 100066161770526) (lf 15772115115) (lf 15772115115)) (node (lf 15503794375) (lf 116009483894820) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 7010555462912068419604) (lf 15906709733) (lf 15906709733))) (node (node (lf 11879456911) (lf 3408225) (lf 11879456911) (lf 11879456911)) (node (lf 16174817457) (lf 9298023804341949300790) (lf 16174817457) (lf 16174817457)) (node (lf 100949364644900102929465414) (lf 950357389318963242) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127639757) (lf 7674611236765148987428) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 101715094446217) (lf 918839888039215168) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558553) (lf 1080987068756918336) (lf 35737953558553) (lf 35737953558553)) (node (lf 8117540287063797563540) (lf 950367286265937982) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662515) (lf 7231979454286396899370) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1335443) (lf 3293443) (lf 1335443) (lf 1335443)) (node (lf 1324114368157466630) (lf 138548129792016) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 35738356260921) (lf 1004407179635572744) (lf 35738356260921) (lf 35738356260921)) (node (lf 778319) (lf 6493920524759159963662) (lf 778319) (lf 778319))) (node (node (lf 11476787339) (lf 3227961) (lf 11476787339) (lf 11476787339)) (node (lf 11611234469) (lf 9371846796239801221150) (lf 11611234469) (lf 11611234469)) (node (lf 99135754527527676485861384) (lf 127557510103144) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6912794663) (lf 90170691387428) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403094675) (lf 3195245) (lf 10403094675) (lf 10403094675)) (node (lf 92487031319406406267060242) (lf 1080969476167958586) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 53331750412365) (lf 1071979318270083114) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368015970476) (lf 1044925280483246116) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10671579283) (lf 13422362659) (lf 10671579283) (lf 10671579283)) (node (lf 34638710399027) (lf 116561655005256) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728711) (lf 1099005867393450088) (lf 1728711) (lf 1728711)) (node (lf 1135041812513980628) (lf 1044931877553012784) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1613957) (lf 3195157) (lf 1613957) (lf 1613957)) (node (lf 12416589991) (lf 7527136356769936703512) (lf 12416589991) (lf 12416589991)) (node (lf 106115624272032) (lf 950356287928270862) (lf 106115624272032) (lf 106115624272032)) (node (lf 876645) (lf 792711603769704462) (lf 876645) (lf 876645))) (node (node (lf 43431850270731) (lf 3195205) (lf 43431850270731) (lf 43431850270731)) (node (lf 16040583345) (lf 1144046257351671838) (lf 16040583345) (lf 16040583345)) (node (lf 8560262138234951729288) (lf 1004403882979688484) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404873) (lf 1062942981286101034) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10268876933) (lf 3342709) (lf 10268876933) (lf 10268876933)) (node (lf 16443187365) (lf 123157785346106) (lf 16443187365) (lf 16443187365)) (node (lf 132506252353743) (lf 1062965522348212272) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735759) (lf 7674611237864660615206) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10551960982613777367054) (lf 16912769148) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1126004372998078634) (lf 123158993305676) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 5973286937) (lf 882793497022201864) (lf 5973286937) (lf 5973286937)) (node (lf 16980599019) (lf 855785088431390776) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1122313) (lf 3178789) (lf 1122313) (lf 1122313)) (node (lf 828759099600830600) (lf 113259898847256) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 125907840344261) (lf 1004392886789505044) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 738671706776043540) (lf 1925315) (lf 1925315))) (node (node (lf 10671480967) (lf 3457359) (lf 10671480967) (lf 10671480967)) (node (lf 1071961176731336846) (lf 1080980470344876076) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 12249124504285802504260) (lf 1004399485067329574) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16846282987) (lf 104464342564924) (lf 16846282987) (lf 16846282987))) (node (node (lf 12282175639) (lf 13087473688) (lf 12282175639) (lf 12282175639)) (node (lf 93696104730989123407757334) (lf 8265060184905422045248) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8855446076609906933904) (lf 1062965522885083192) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507057856721) (lf 792726996932493354) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 123705863954577) (lf 7379517363785671557136) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738356244511) (lf 9298167936022699835476) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810635) (lf 765686707470549000) (lf 1810635) (lf 1810635)) (node (lf 139104664527069) (lf 1071964470836232252) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1106053) (lf 9408965512754617893054) (lf 1106053) (lf 1106053)) (node (lf 1315075282931302404) (lf 8265060158517142978576) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 140200686117023) (lf 122606285029384) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305045) (lf 7231979435594699227144) (lf 15101305045) (lf 15101305045))) (node (node (lf 13490069641) (lf 3244337) (lf 13490069641) (lf 13490069641)) (node (lf 26941055131685) (lf 1080966175753977886) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503777927) (lf 122606956314666) (lf 15503777927) (lf 15503777927)) (node (lf 16443613413) (lf 8707655917696434176020) (lf 16443613413) (lf 16443613413))) (node (node (lf 114909770817679) (lf 3539297) (lf 114909770817679) (lf 114909770817679)) (node (lf 106114751766673) (lf 113261912113206) (lf 106114751766673) (lf 106114751766673)) (node (lf 131405666967755) (lf 122606955495466) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057823949) (lf 7010555471708161441828) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7969822190145161576596) (lf 954868685058244672) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 171528109367320) (lf 16107700288) (lf 171528109367320) (lf 171528109367320)) (node (lf 729159) (lf 1062972120357503038) (lf 729159) (lf 729159)) (node (lf 2007157) (lf 7674728333653995716650) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1409359877) (lf 3178761) (lf 1409359877) (lf 1409359877)) (node (lf 1368199) (lf 86871619387416) (lf 1368199) (lf 1368199)) (node (lf 4362592313) (lf 1044957718224109576) (lf 4362592313) (lf 4362592313)) (node (lf 1827023) (lf 87970460172302) (lf 1827023) (lf 1827023))) (node (node (lf 1187979) (lf 3391803) (lf 1187979) (lf 1187979)) (node (lf 130304007577765) (lf 9371864810638310735902) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147913) (lf 130856044986478) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 1062939682751217700) (lf 15638257831) (lf 15638257831))) (node (node (lf 7748434236364146507923) (lf 3342701) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 1080973874214535226) (lf 12550824083) (lf 12550824083)) (node (lf 53331750412305) (lf 1004400585250062384) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826438324303) (lf 7231979450987862016036) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12550627467) (lf 13691543628) (lf 12550627467) (lf 12550627467)) (node (lf 33539064487979) (lf 9371954905720602493000) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023647) (lf 720654014831771656) (lf 2023647) (lf 2023647)) (node (lf 17114783987) (lf 7231979457584931782704) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1105927) (lf 3326229) (lf 1105927) (lf 1105927)) (node (lf 15637880999) (lf 1080969473886257176) (lf 15637880999) (lf 15637880999)) (node (lf 565315) (lf 116008006680590) (lf 565315) (lf 565315)) (node (lf 942187) (lf 882783596854083598) (lf 942187) (lf 942187))) (node (node (lf 9961593097067841052682) (lf 3342661) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16040419495) (lf 100067101294636) (lf 16040419495) (lf 16040419495)) (node (lf 5302231115) (lf 950367284521107492) (lf 5302231115) (lf 5302231115)) (node (lf 16175145189) (lf 96767761154096) (lf 16175145189) (lf 16175145189))) (node (node (lf 14295441557) (lf 3219847) (lf 14295441557) (lf 14295441557)) (node (lf 134152768077988) (lf 1135039059975962682) (lf 134152768077988) (lf 134152768077988)) (node (lf 132505178579145) (lf 1098994319367241776) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040943823) (lf 801731997163995174) (lf 16040943823) (lf 16040943823))) (node (node (lf 8191075032088930599054) (lf 8264825971336519286800) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9224227823600260169882) (lf 138552156323916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272265) (lf 6272631650169745866760) (lf 15101272265) (lf 15101272265)) (node (lf 17114816699) (lf 1062950674377441336) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 40133852274697) (lf 3309861) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044936280432230536) (lf 9371900836136794882072) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 125907840311429) (lf 1004399483859370004) (lf 125907840311429) (lf 125907840311429)) (node (lf 8929278100447367282850) (lf 747678906030800916) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7600770206283894702214) (lf 3391829) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1369129474381414416) (lf 1144046258291195948) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 130306155323589) (lf 950363986120392742) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 129753110380604) (lf 15772246187) (lf 15772246187))) (node (node (lf 12282224791) (lf 131952939393068) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091751) (lf 9371864829330008408128) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728707) (lf 116012436029500) (lf 1728707) (lf 1728707)) (node (lf 1085498367919587536) (lf 8707655929791062081578) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 15100813465) (lf 7084387473004291375120) (lf 15100813465) (lf 15100813465)) (node (lf 69823350956063) (lf 138552693194836) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056415) (lf 8707628889501600137224) (lf 2056415) (lf 2056415)) (node (lf 139105000063196) (lf 1071971067906097212) (lf 139105000063196) (lf 139105000063196))))) (node (node (node (node (lf 1597573) (lf 8389402689) (lf 1597573) (lf 1597573)) (node (lf 10773348923200854310916) (lf 8265069165716397735952) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17114325179) (lf 950352988990685192) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 7674728314962298044424) (lf 14832804045) (lf 14832804045))) (node (node (lf 2885804043) (lf 3162419) (lf 2885804043) (lf 2885804043)) (node (lf 59926403964965) (lf 7527136360068471586846) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874309) (lf 122607895838776) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 855765297222090772) (lf 16443547813) (lf 16443547813))) (node (node (lf 11879587985) (lf 3342691) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607889) (lf 16107618358) (lf 132504104607889) (lf 132504104607889)) (node (lf 131405532684431) (lf 1004410480452206634) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057627309) (lf 8707655926492527198244) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1269787) (lf 131954483134528) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 139650862661696) (lf 12953526455) (lf 12953526455)) (node (lf 974919) (lf 1062965523690389572) (lf 974919) (lf 974919)) (node (lf 1675407238955302996) (lf 8781713122063677227050) (lf 1675407238955302996) (lf 1675407238955302996)))) (node (node (node (lf 4630683653) (lf 3326217) (lf 4630683653) (lf 4630683653)) (node (lf 12282290311) (lf 8264916047727113371672) (lf 12282290311) (lf 12282290311)) (node (lf 4362575921) (lf 1099000913752653832) (lf 4362575921) (lf 4362575921)) (node (lf 12986944728738600517712) (lf 1098966279539032078) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1417361) (lf 3277117) (lf 1417361) (lf 1417361)) (node (lf 11879669927) (lf 116558836432926) (lf 11879669927) (lf 11879669927)) (node (lf 128106595131529) (lf 950350791846445092) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 936839992696242214) (lf 16577781927) (lf 16577781927))) (node (node (lf 1243006692703223812) (lf 3285391) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 8929061901273685835922) (lf 9371864826031473524794) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750363153) (lf 122607358148656) (lf 53331750363153) (lf 53331750363153)) (node (lf 1648386740300103758) (lf 8707745998485074772004) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 1319061) (lf 1144027568137027662) (lf 1319061) (lf 1319061)) (node (lf 94905178124557991190806554) (lf 9372081006510169096264) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2023575) (lf 6272559592575707807752) (lf 2023575) (lf 2023575)) (node (lf 16577781943) (lf 8560226095687728234544) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9597689991) (lf 3490073) (lf 9597689991) (lf 9597689991)) (node (lf 15637815461) (lf 7822320290746845429784) (lf 15637815461) (lf 15637815461)) (node (lf 1613893) (lf 936826793389326350) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 1071934784022216718) (lf 1990885) (lf 1990885))) (node (node (lf 87420906365063) (lf 3457353) (lf 87420906365063) (lf 87420906365063)) (node (lf 12819161231) (lf 102266124582956) (lf 12819161231) (lf 12819161231)) (node (lf 15772278987) (lf 1044951123033391140) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 1044931881311469616) (lf 1925227) (lf 1925227))) (node (node (lf 14295408773) (lf 3539327) (lf 14295408773) (lf 14295408773)) (node (lf 134152767963284) (lf 7600959383852160712768) (lf 134152767963284) (lf 134152767963284)) (node (lf 132506252353737) (lf 1062965522482430002) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718415) (lf 936839987327369254) (lf 17114718415) (lf 17114718415))) (node (node (lf 8191210140077751713934) (lf 7084261372214724771856) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723839311917) (lf 1080987069696442446) (lf 68723839311917) (lf 68723839311917)) (node (lf 761939) (lf 7674584199774221926408) (lf 761939) (lf 761939)) (node (lf 2072701) (lf 936853181466918972) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9740205143287027277830) (lf 3227943) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10994736881380184383522) (lf 1135039057694261272) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8412670170696942895236) (lf 1004407180440879124) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 765693304540315668) (lf 7047258181) (lf 7047258181))) (node (node (lf 44533509398543) (lf 3359063) (lf 44533509398543) (lf 44533509398543)) (node (lf 1369129474381414416) (lf 7600896327959819272246) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14832738501) (lf 1004417077253636134) (lf 14832738501) (lf 14832738501)) (node (lf 13429788191944845590604) (lf 1062957274937262148) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13745439023113) (lf 11544059948) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322675) (lf 113262583201856) (lf 135802505322675) (lf 135802505322675)) (node (lf 64327135043605) (lf 129749620514876) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367650955440) (lf 8707691958588081111082) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 123705863905425) (lf 9371783738148436525072) (lf 123705863905425) (lf 123705863905425)) (node (lf 69823216672799) (lf 1135039062526099552) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728667) (lf 801715504489578504) (lf 1728667) (lf 1728667)) (node (lf 8523800687) (lf 1071986461069115452) (lf 8523800687) (lf 8523800687)))))) (node (node (node (node (node (lf 155653) (lf 140204578889919) (lf 8560226103384309628990) (lf 155653)) (node (lf 352291) (lf 105562780467216) (lf 352291) (lf 352291)) (node (lf 12953575611) (lf 17047617662) (lf 12953575611) (lf 12953575611)) (node (lf 1810525) (lf 855758700152324104) (lf 1810525) (lf 1810525))) (node (node (lf 110511187370119) (lf 3195179) (lf 110511187370119) (lf 110511187370119)) (node (lf 11611234443) (lf 7084369466302363254814) (lf 11611234443) (lf 11611234443)) (node (lf 4899528711) (lf 1062965520469164052) (lf 4899528711) (lf 4899528711)) (node (lf 7852564549) (lf 6567833605142233874452) (lf 7852564549) (lf 7852564549))) (node (node (lf 1225023082331250696) (lf 3440987) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 1450129) (lf 7379562420672666271798) (lf 1450129) (lf 1450129)) (node (lf 44535523139655) (lf 1098994318696153126) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104396091627) (lf 6789167521225479897124) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10330573028832560988168) (lf 131953878917178) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9076653869361651826838) (lf 116561118134336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206597) (lf 130856849883196) (lf 134705007206597) (lf 134705007206597)) (node (lf 111830139851395719213236274) (lf 1062942977796046890) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 123154966773776) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 116007604027400) (lf 17114325151) (lf 17114325151)) (node (lf 2072797) (lf 9002947931467330224136) (lf 2072797) (lf 2072797))) (node (node (lf 1400971) (lf 3506487) (lf 1400971) (lf 1400971)) (node (lf 59927477723173) (lf 105563719991326) (lf 59927477723173) (lf 59927477723173)) (node (lf 99135754527527676485877828) (lf 122608701145156) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274535) (lf 1071938082557100052) (lf 7047274535) (lf 7047274535))) (node (node (lf 1204243) (lf 3309929) (lf 1204243) (lf 1204243)) (node (lf 11289920815357227327522) (lf 7600923351756606799930) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8781650092016033906830) (lf 1062965521945559082) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007368016167116) (lf 855774093315112996) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1269907) (lf 918844288233209928) (lf 1269907) (lf 1269907)) (node (lf 1515673) (lf 1080977173688991816) (lf 1515673) (lf 1515673)) (node (lf 1777863) (lf 1062977069569114216) (lf 1777863) (lf 1777863)) (node (lf 16980549861) (lf 855780690384879664) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13221568645) (lf 3457297) (lf 13221568645) (lf 13221568645)) (node (lf 12416508069) (lf 7379535382582227583000) (lf 12416508069) (lf 12416508069)) (node (lf 106115288670369) (lf 1004393985898496014) (lf 106115288670369) (lf 106115288670369)) (node (lf 1013431976714698912) (lf 765690006005432334) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 918828891648376964) (lf 3375425) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 11879637135) (lf 9371954882630858309662) (lf 11879637135) (lf 11879637135)) (node (lf 8560262142083443769540) (lf 1004399484933111844) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621353597059760200) (lf 882798996190953514) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10268876947) (lf 3195253) (lf 10268876947) (lf 10268876947)) (node (lf 16443138213) (lf 9371873833230728282170) (lf 16443138213) (lf 16443138213)) (node (lf 123709085573321) (lf 1004417077924724784) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735783) (lf 8781713118765142343716) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10551960965571011592206) (lf 1966243) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 102816351084699) (lf 9371873843126332932172) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385241) (lf 765699906710355976) (lf 5973385241) (lf 5973385241)) (node (lf 8523833403) (lf 1044932977064640562) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11208351879) (lf 3473695) (lf 11208351879) (lf 11208351879)) (node (lf 15637881009) (lf 9298077831044803428376) (lf 15637881009) (lf 15637881009)) (node (lf 97926681115941660810297348) (lf 116009215361044) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 87970862825492) (lf 1892547) (lf 1892547))) (node (node (lf 10671480971) (lf 3359055) (lf 10671480971) (lf 10671480971)) (node (lf 1071961176731369638) (lf 1080977171809943596) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100344827939109294114947140) (lf 950352991003951142) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846266603) (lf 101165807665208) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268893331) (lf 9664225296) (lf 10268893331) (lf 10268893331)) (node (lf 34638307680295) (lf 9298059838636526469184) (lf 34638307680295) (lf 34638307680295)) (node (lf 8265082710607389065360) (lf 950373882933149752) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507192074449) (lf 8707718977986822127654) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 88521357598865) (lf 1080958478232944656) (lf 88521357598865) (lf 88521357598865)) (node (lf 1423205656265465900) (lf 139651802185806) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 104576584825608356753915930) (lf 8707610875103090622472) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8389369917) (lf 936856480001851452) (lf 8389369917) (lf 8389369917))))) (node (node (node (node (lf 155659) (lf 1148555360443547838) (lf 155659) (lf 155659)) (node (lf 1400995) (lf 1080973871395962896) (lf 1400995) (lf 1400995)) (node (lf 140200686117047) (lf 1004380791356112904) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241820749) (lf 1062924286098374664) (lf 6241820749) (lf 6241820749))) (node (node (lf 13490004101) (lf 3326251) (lf 13490004101) (lf 13490004101)) (node (lf 15771984011) (lf 9371765731446508404766) (lf 15771984011) (lf 15771984011)) (node (lf 13490512007) (lf 122606553661476) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 7231916391796985692180) (lf 16443580645) (lf 16443580645))) (node (node (lf 14026940559) (lf 3440993) (lf 14026940559) (lf 14026940559)) (node (lf 16174686353) (lf 9371810780636921724982) (lf 16174686353) (lf 16174686353)) (node (lf 100948774286038799349235726) (lf 950360687853895722) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127639725) (lf 8560054952304818077732) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 101715631349897) (lf 927847087293972544) (lf 101715631349897) (lf 101715631349897)) (node (lf 1405158271937331224) (lf 123158187999296) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 9003002018649834406036) (lf 1004410481794383934) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846348531) (lf 7674701312056231444522) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 10847144912192639614982) (lf 139647641436176) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 35738356260913) (lf 950367282642059272) (lf 35738356260913) (lf 35738356260913)) (node (lf 1040479) (lf 666610814203101198) (lf 1040479) (lf 1040479))) (node (node (lf 13624270987) (lf 3277113) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125925) (lf 1080976071358775326) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614661) (lf 127558315409512) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 882795697656070180) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013707411) (lf 3244397) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 105565599039546) (lf 12550856883) (lf 12550856883)) (node (lf 44535523155985) (lf 1098994318964588586) (lf 44535523155985) (lf 44535523155985)) (node (lf 9298226494919463764140) (lf 1062939679261163556) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671579275) (lf 13423108168) (lf 10671579275) (lf 10671579275)) (node (lf 34638710399019) (lf 1080987069293789256) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023635) (lf 1071986468652433516) (lf 2023635) (lf 2023635)) (node (lf 2023543) (lf 1062946276330930224) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074183301) (lf 3227925) (lf 11074183301) (lf 11074183301)) (node (lf 11879637129) (lf 7600923333064909127704) (lf 11879637129) (lf 11879637129)) (node (lf 106115624206496) (lf 1004399483456716814) (lf 106115624206496) (lf 106115624206496)) (node (lf 942181) (lf 7674638246268285353998) (lf 942181) (lf 942181))) (node (node (lf 17043571204103) (lf 3227973) (lf 17043571204103) (lf 17043571204103)) (node (lf 16040468623) (lf 138549069316126) (lf 16040468623) (lf 16040468623)) (node (lf 8560262142083443769480) (lf 116009483075620) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175145191) (lf 1098971778305130538) (lf 16175145191) (lf 16175145191))) (node (node (lf 1253525) (lf 3252619) (lf 1253525) (lf 1253525)) (node (lf 16443187349) (lf 9298167921729048674362) (lf 16443187349) (lf 16443187349)) (node (lf 123709085573265) (lf 1062972119417978928) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114734831) (lf 8707628905994274553894) (lf 17114734831) (lf 17114734831))) (node (node (lf 86441664369572064459407374) (lf 16913031292) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1126004372998078618) (lf 9298167931624653324364) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101272277) (lf 936836692550746120) (lf 15101272277) (lf 15101272277)) (node (lf 16980598971) (lf 882806686598266936) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 40133315338247) (lf 3195173) (lf 40133315338247) (lf 40133315338247)) (node (lf 1044936280432230564) (lf 9371873814539030609944) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 112713432342661) (lf 950352989795991572) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 8781388850795878055956) (lf 1925283) (lf 1925283))) (node (node (lf 113810124955783) (lf 3539279) (lf 113810124955783) (lf 113810124955783)) (node (lf 1071961176328683662) (lf 116559775957036) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 14027432139) (lf 1004403883113906214) (lf 14027432139) (lf 14027432139)) (node (lf 16040943819) (lf 107762877497404) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671546515) (lf 819741998096760862) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730988573316399126) (lf 1080976073640476736) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8855446076609772716176) (lf 122608297689148) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507057856689) (lf 7010555475006696325162) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 123708011454623) (lf 8264961079325340647440) (lf 123708011454623) (lf 123708011454623)) (node (lf 69823350956091) (lf 9371954912317672259668) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056413) (lf 7010528434717234380808) (lf 2056413) (lf 2056413)) (node (lf 1139548161054703836) (lf 1098986069003108412) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1138821) (lf 8523849825) (lf 1138821) (lf 1138821)) (node (lf 1315106069726666786) (lf 1080976070419251216) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 12819325111) (lf 950349690455752712) (lf 12819325111) (lf 12819325111)) (node (lf 15101305037) (lf 7674701293364533772296) (lf 15101305037) (lf 15101305037))) (node (node (lf 13490135177) (lf 3260721) (lf 13490135177) (lf 13490135177)) (node (lf 33538393350187) (lf 102265185058846) (lf 33538393350187) (lf 33538393350187)) (node (lf 8486430125394151096454) (lf 116010289201200) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676933) (lf 8781442893991406600212) (lf 15906676933) (lf 15906676933))) (node (node (lf 10805715081) (lf 3162467) (lf 10805715081) (lf 10805715081)) (node (lf 132504104607917) (lf 9371873831031705026614) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912858300559) (lf 950363986388828202) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057823917) (lf 7231916400593078714404) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7969822186296669536392) (lf 1008911880586788928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953526455) (lf 1135039060378615872) (lf 12953526455) (lf 12953526455)) (node (lf 729111) (lf 1071972722542493758) (lf 729111) (lf 729111)) (node (lf 1675407238955417700) (lf 8560226092389193351210) (lf 1675407238955417700) (lf 1675407238955417700)))) (node (node (node (lf 2483101701) (lf 3211529) (lf 2483101701) (lf 2483101701)) (node (lf 1892519) (lf 9297870665461944008728) (lf 1892519) (lf 1892519)) (node (lf 4362592305) (lf 1062965519663857672) (lf 4362592305) (lf 4362592305)) (node (lf 2089183) (lf 855771899660582926) (lf 2089183) (lf 2089183))) (node (node (lf 1417355) (lf 3178813) (lf 1417355) (lf 1417355)) (node (lf 15906250925) (lf 113260301500446) (lf 15906250925) (lf 15906250925)) (node (lf 119311039013061) (lf 130856850292846) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577847527) (lf 765703206855852070) (lf 16577847527) (lf 16577847527))) (node (node (lf 1220629) (lf 3162479) (lf 1220629) (lf 1220629)) (node (lf 16308986035) (lf 109963645616186) (lf 16308986035) (lf 16308986035)) (node (lf 53331750395977) (lf 950360688256548912) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438291535) (lf 8560145024297365651492) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10805797013) (lf 13691805772) (lf 10805797013) (lf 10805797013)) (node (lf 34638576115755) (lf 16107765832) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826967) (lf 6272532570977943535624) (lf 1826967) (lf 1826967)) (node (lf 16577880247) (lf 8707718983484380266544) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1006706695) (lf 3375385) (lf 1006706695) (lf 1006706695)) (node (lf 15637733513) (lf 105563317338136) (lf 15637733513) (lf 15637733513)) (node (lf 1614019) (lf 122605076447246) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 936826793187835918) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9961593097067841052678) (lf 3375433) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 12819193999) (lf 7084387488397454164012) (lf 12819193999) (lf 12819193999)) (node (lf 7181295691) (lf 1004410480049553444) (lf 7181295691) (lf 7181295691)) (node (lf 15638241481) (lf 855780696961564720) (lf 15638241481) (lf 15638241481))) (node (node (lf 1220741) (lf 3416479) (lf 1220741) (lf 1220741)) (node (lf 134152768077972) (lf 1144046259230720058) (lf 134152768077972) (lf 134152768077972)) (node (lf 132506252353741) (lf 1099000916437008432) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773452495) (lf 828753594928267302) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 8191210140627843104918) (lf 1080947483116503056) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738222026797) (lf 139651667968076) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101272217) (lf 6493992579054663139336) (lf 15101272217) (lf 15101272217)) (node (lf 16846315707) (lf 1071957873766400056) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 9739988966106397196292) (lf 3326245) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044936280432214152) (lf 1080987066072563736) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 8412670172896167502018) (lf 950360686377500692) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 6494019607249497178132) (lf 1876069) (lf 1876069))) (node (node (lf 1187857) (lf 3424597) (lf 1187857) (lf 1187857)) (node (lf 167130062790700) (lf 138550008840236) (lf 167130062790700) (lf 167130062790700)) (node (lf 14027432133) (lf 1004407181648838694) (lf 14027432133) (lf 14027432133)) (node (lf 9224444023324234301610) (lf 130852622024764) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12282159239) (lf 131952938606636) (lf 12282159239) (lf 12282159239)) (node (lf 135802505339063) (lf 7822347334334842257472) (lf 135802505339063) (lf 135802505339063)) (node (lf 1990867) (lf 122609505796156) (lf 1990867) (lf 1990867)) (node (lf 1085498367919587504) (lf 801734196187250730) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12953329809) (lf 8264979093723850162192) (lf 12953329809) (lf 12953329809)) (node (lf 34638576148511) (lf 139652204838996) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826971) (lf 792708305234821128) (lf 1826971) (lf 1826971)) (node (lf 1139548161054703836) (lf 1062977062656868412) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 1138823) (lf 1138823)) (node (lf 1417381) (lf 1080977169930895376) (lf 1417381) (lf 1417381)) (node (lf 140200551866527) (lf 1004396184519131144) (lf 140200551866527) (lf 140200551866527)) (node (lf 16980353237) (lf 9002893888271801679880) (lf 16980353237) (lf 16980353237))) (node (node (lf 2885902347) (lf 3195187) (lf 2885902347) (lf 2885902347)) (node (lf 59927477723179) (lf 7600923336363444011038) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535120437257) (lf 14161281084) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 882786895388966932) (lf 15369543845) (lf 15369543845))) (node (node (lf 14027071633) (lf 3178857) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 138550679928886) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297862) (lf 950373881993625642) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127590605) (lf 9002803831672416895012) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3959676955) (lf 12886237248) (lf 3959676955) (lf 3959676955)) (node (lf 106115288719513) (lf 9372081002112122585152) (lf 106115288719513) (lf 106115288719513)) (node (lf 581655) (lf 1062972120760156228) (lf 581655) (lf 581655)) (node (lf 139104664576213) (lf 9003074050948594499626) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4630814725) (lf 3162383) (lf 4630814725) (lf 4630814725)) (node (lf 15503646887) (lf 94568200896536) (lf 15503646887) (lf 15503646887)) (node (lf 4362543153) (lf 950340894765252622) (lf 4362543153) (lf 4362543153)) (node (lf 123709622460577) (lf 6272631653468280750094) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1679505) (lf 3211583) (lf 1679505) (lf 1679505)) (node (lf 12819243179) (lf 9298113863140357341214) (lf 12819243179) (lf 12819243179)) (node (lf 128107668971721) (lf 1004393987374891044) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076870068535266164902) (lf 792727003643379754) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10182981044251920580612) (lf 3342703) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416606373) (lf 8265069188806141919290) (lf 12416606373) (lf 12416606373)) (node (lf 12396576851988690042896) (lf 1004407182319927344) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1648386740300070990) (lf 8560226089090658467876) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 1810593) (lf 14228414548) (lf 1810593) (lf 1810593)) (node (lf 105015911276715) (lf 8265069198701746569292) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076798002143725928598) (lf 6493920521460625080328) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1144050111280365750) (lf 8707800048277673082928) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 10134560903) (lf 3522841) (lf 10134560903) (lf 10134560903)) (node (lf 12416491657) (lf 1080973871932833816) (lf 12416491657) (lf 12416491657)) (node (lf 46734412161093) (lf 950373880114577422) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 1098956382189092878) (lf 1876163) (lf 1876163))) (node (node (lf 9731956871) (lf 3375437) (lf 9731956871) (lf 9731956871)) (node (lf 16040583335) (lf 1080969475228434476) (lf 16040583335) (lf 16040583335)) (node (lf 13893197963) (lf 1044957720103157796) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 1062946279820984368) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237015) (lf 878307490117713936) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 7822320312737077985344) (lf 1499191) (lf 1499191)) (node (lf 123709085524113) (lf 1071979318806954034) (lf 123709085524113) (lf 123709085524113)) (node (lf 9372026984762366017742) (lf 1044926379994873894) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10805829785) (lf 8264852992934283558928) (lf 10805829785) (lf 10805829785)) (node (lf 1423172670715281452) (lf 123159127523406) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 761931) (lf 8707601867903835865096) (lf 761931) (lf 761931)) (node (lf 8389615677) (lf 1044939574134423612) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 9740205143287027277828) (lf 3260711) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 10994736873683535806474) (lf 138548666662936) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8412670172895966150788) (lf 1004410478975811604) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 7231889370199221420052) (lf 7047258149) (lf 7047258149))) (node (node (lf 44533509398537) (lf 3424599) (lf 44533509398537) (lf 44533509398537)) (node (lf 1450157) (lf 7822257256844736544822) (lf 1450157) (lf 1450157)) (node (lf 15906480325) (lf 1044957720237375526) (lf 15906480325) (lf 15906480325)) (node (lf 13429788191944845590572) (lf 1071971071261786192) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 31337759285257) (lf 11543273516) (lf 31337759285257) (lf 31337759285257)) (node (lf 7010591510958326464662) (lf 9298086860234290741312) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632900) (lf 129756532932668) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085497268139327664) (lf 855777391849996330) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 123708011454617) (lf 7379562399781945344016) (lf 123708011454617) (lf 123708011454617)) (node (lf 11732417495893935570974) (lf 1144046261780856928) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 2056395) (lf 7674647250169005228040) (lf 2056395) (lf 2056395)) (node (lf 8523735103) (lf 1099008059235991612) (lf 8523735103) (lf 8523735103)))))) (node (node (node (node (node (lf 286725) (lf 140204578824383) (lf 8781713133058793504830) (lf 286725)) (node (lf 417827) (lf 9298023783451228373008) (lf 417827) (lf 417827)) (node (lf 106115691405471) (lf 1144052859924365436) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321749) (lf 882780298319200264) (lf 6510321749) (lf 6510321749))) (node (node (lf 13490004103) (lf 3244331) (lf 13490004103) (lf 13490004103)) (node (lf 15772000427) (lf 7600878300367170224158) (lf 15772000427) (lf 15772000427)) (node (lf 5302181895) (lf 1062972117538930708) (lf 5302181895) (lf 5302181895)) (node (lf 7852564517) (lf 6789194534027151147028) (lf 7852564517) (lf 7852564517))) (node (node (lf 9731956873) (lf 3318163) (lf 9731956873) (lf 9731956873)) (node (lf 1974449) (lf 8265006136212335362102) (lf 1974449) (lf 1974449)) (node (lf 61028331806735) (lf 950356289807319082) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057873101) (lf 765702100633337892) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10330573028832560971784) (lf 12483584058) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9076653868811560468630) (lf 9298113881832055013440) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470204565) (lf 134154579509308) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 1071950177185005610) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1335435) (lf 3260675) (lf 1335435) (lf 1335435)) (node (lf 1324087979878400006) (lf 16107307024) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 9371810785588751548574) (lf 122604673794056) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1826911) (lf 8707908112678497615880) (lf 1826911) (lf 1826911))) (node (node (lf 1663115) (lf 3178809) (lf 1663115) (lf 1663115)) (node (lf 11879686315) (lf 9371810767442782191646) (lf 11879686315) (lf 11879686315)) (node (lf 99135164195684672269221896) (lf 116012436684880) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927751) (lf 765702107344224292) (lf 7449927751) (lf 7449927751))) (node (node (lf 3422724115) (lf 3342697) (lf 3422724115) (lf 3422724115)) (node (lf 11289920813158002606098) (lf 7822284280641524072506) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1712209) (lf 1062972119015325738) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167084) (lf 882795691481989156) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1269899) (lf 927851487487967304) (lf 1269899) (lf 1269899)) (node (lf 12953526425) (lf 113263120072776) (lf 12953526425) (lf 12953526425)) (node (lf 2023641) (lf 1062977070374420584) (lf 2023641) (lf 2023641)) (node (lf 16980549845) (lf 882802288551755824) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1220741) (lf 3522833) (lf 1220741) (lf 1220741)) (node (lf 11208532105) (lf 102264782405656) (lf 11208532105) (lf 11208532105)) (node (lf 869299194036617376) (lf 950352989393338382) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1013431976446263456) (lf 7674611224670521081870) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1171471) (lf 3547567) (lf 1171471) (lf 1171471)) (node (lf 16040468647) (lf 16107421726) (lf 16040468647) (lf 16040468647)) (node (lf 7969930299079227113608) (lf 1004400584444756004) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 197919140266056) (lf 936842191719497770) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 1220755) (lf 3277173) (lf 1220755) (lf 1220755)) (node (lf 16443138197) (lf 116560715481146) (lf 16443138197) (lf 16443138197)) (node (lf 132505178595529) (lf 1044951123838697520) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192058063) (lf 9003074047650059616292) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10551960982613777399830) (lf 1966147) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 138001260109995) (lf 116561923440716) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288969) (lf 792721504474628104) (lf 6510288969) (lf 6510288969)) (node (lf 17114833147) (lf 1062947375842558002) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13355835527) (lf 3490079) (lf 13355835527) (lf 13355835527)) (node (lf 15637815433) (lf 9371864807339775852568) (lf 15637815433) (lf 15637815433)) (node (lf 97926681115943859833552900) (lf 122606285127700) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 1062937482922655764) (lf 1892515) (lf 1892515))) (node (node (lf 113810124955787) (lf 3408207) (lf 113810124955787) (lf 113810124955787)) (node (lf 1071953479747289230) (lf 113261241024556) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 12249052440094493458500) (lf 1004396186532397094) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 15906726091) (lf 855785095008075832) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671562903) (lf 13087408144) (lf 10671562903) (lf 10671562903)) (node (lf 65425170161703) (lf 9371846814931498893376) (lf 65425170161703) (lf 65425170161703)) (node (lf 8855378520966094717072) (lf 1004417078461595704) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507192074417) (lf 8707745999584586399782) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 106113677910169) (lf 94567664025616) (lf 106113677910169) (lf 106113677910169)) (node (lf 1564735) (lf 1080987070099095636) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 6494019600652427411464) (lf 1827037) (lf 1827037)) (node (lf 68727329366077) (lf 1044942872669356092) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 548883) (lf 1148555359906676926) (lf 548883) (lf 548883)) (node (lf 1466531) (lf 109960827043856) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 1004384089891045384) (lf 12953575583) (lf 12953575583)) (node (lf 8389369941) (lf 1071931485487333384) (lf 8389369941) (lf 8389369941))) (node (node (lf 10268844169) (lf 3178801) (lf 10268844169) (lf 10268844169)) (node (lf 8633913990596238000266) (lf 7084387480700872769566) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503843527) (lf 122606687879206) (lf 15503843527) (lf 15503843527)) (node (lf 15638241477) (lf 7674638249566820237332) (lf 15638241477) (lf 15638241477))) (node (node (lf 88520417992841) (lf 3473761) (lf 88520417992841) (lf 88520417992841)) (node (lf 12953460909) (lf 109963377180726) (lf 12953460909) (lf 12953460909)) (node (lf 100949364644900102929465358) (lf 1004403883382341674) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307900154029) (lf 8707628904894762926116) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 6789122479188201341064) (lf 927848738507571264) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 171528109367350) (lf 9298167925027583557696) (lf 171528109367350) (lf 171528109367350)) (node (lf 9003002017000365523092) (lf 1044951124778221630) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846315699) (lf 8560145027595900534826) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912192639614982) (lf 9372080975723843518480) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362592317) (lf 950373879711924232) (lf 4362592317) (lf 4362592317)) (node (lf 778271) (lf 765699907113009166) (lf 778271) (lf 778271))) (node (node (lf 11476885643) (lf 3309881) (lf 11476885643) (lf 11476885643)) (node (lf 15906218155) (lf 112160789856286) (lf 15906218155) (lf 15906218155)) (node (lf 128107132035271) (lf 129756533358700) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 936838893184614436) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013723795) (lf 3260781) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 9298023806540972556346) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412361) (lf 1099000916034355242) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007367613317292) (lf 1071946878650122276) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12550660251) (lf 13422362691) (lf 12550660251) (lf 12550660251)) (node (lf 34638710399003) (lf 123158724870216) (lf 34638710399003) (lf 34638710399003)) (node (lf 1728663) (lf 1099008065611399276) (lf 1728663) (lf 1728663)) (node (lf 8523800679) (lf 1071953475719888944) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 13221666949) (lf 3277077) (lf 13221666949) (lf 13221666949)) (node (lf 15637815463) (lf 7822284261949826400280) (lf 15637815463) (lf 15637815463)) (node (lf 869299194036617376) (lf 950360685974847502) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 876647) (lf 828740400788733966) (lf 876647) (lf 876647))) (node (node (lf 43432789811215) (lf 3260741) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819194023) (lf 139648580960286) (lf 12819194023) (lf 12819194023)) (node (lf 8560262142083443753096) (lf 122606552842276) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257865) (lf 801737501433020464) (lf 15638257865) (lf 15638257865))) (node (node (lf 14295441557) (lf 3449251) (lf 14295441557) (lf 14295441557)) (node (lf 16443023509) (lf 9371954898024021098554) (lf 16443023509) (lf 16443023509)) (node (lf 132505178595473) (lf 1071972721602969648) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194319) (lf 792724797909237798) (lf 16175194319) (lf 16175194319))) (node (node (lf 105014166282383) (lf 17046986878) (lf 105014166282383) (lf 105014166282383)) (node (lf 1126004372998013082) (lf 9371954907919625748556) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14564368585) (lf 1062937482117349384) (lf 14564368585) (lf 14564368585)) (node (lf 17114816755) (lf 936849882932019256) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 40133315338245) (lf 3227941) (lf 40133315338245) (lf 40133315338245)) (node (lf 1044931881714614408) (lf 116558433779736) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 117111478853765) (lf 1004396185324437524) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 6272640663966070390804) (lf 1990851) (lf 1990851))) (node (node (lf 13892706439) (lf 3244369) (lf 13892706439) (lf 13892706439)) (node (lf 1450033) (lf 123156845821996) (lf 1450033) (lf 1450033)) (node (lf 13758980293) (lf 116009617293350) (lf 13758980293) (lf 13758980293)) (node (lf 16040943787) (lf 114359947362364) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282159251) (lf 878307491057238046) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091763) (lf 112163071557696) (lf 105015777091763) (lf 105015777091763)) (node (lf 696403) (lf 116011630624828) (lf 696403) (lf 696403)) (node (lf 132507057660081) (lf 7674638261661448142890) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805780625) (lf 100065222246416) (lf 10805780625) (lf 10805780625)) (node (lf 35738356211743) (lf 16107864148) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810587) (lf 7674611221371986198536) (lf 1810587) (lf 1810587)) (node (lf 139105000128748) (lf 1044949469739221052) (lf 139105000128748) (lf 139105000128748))))) (node (node (node (node (lf 1204357) (lf 8523849793) (lf 1204357) (lf 1204357)) (node (lf 10773348923200854310916) (lf 112159850332176) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 140200551866551) (lf 1004392885984198664) (lf 140200551866551) (lf 140200551866551)) (node (lf 16980386013) (lf 8560145008904202862600) (lf 16980386013) (lf 16980386013))) (node (node (lf 7379382255801213173892) (lf 3309873) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926672416811) (lf 9371783745845017919518) (lf 59926672416811) (lf 59926672416811)) (node (lf 1646665) (lf 122607358967856) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 801722101559345172) (lf 15906676901) (lf 15906676901))) (node (node (lf 11879456905) (lf 3195235) (lf 11879456905) (lf 11879456905)) (node (lf 12953460881) (lf 123157516910646) (lf 12953460881) (lf 12953460881)) (node (lf 131405666967695) (lf 1004407181917274154) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104396091597) (lf 7674638258362913259556) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7969822190145161576584) (lf 1008913531800387648) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1515703) (lf 1144046259633373248) (lf 1515703) (lf 1515703)) (node (lf 680007) (lf 1071979319612260414) (lf 680007) (lf 680007)) (node (lf 1675403390463279188) (lf 8707800044979138199594) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 4630585349) (lf 3227913) (lf 4630585349) (lf 4630585349)) (node (lf 12282290311) (lf 9371657641756916432920) (lf 12282290311) (lf 12282290311)) (node (lf 35738222010417) (lf 1062972116733624328) (lf 35738222010417) (lf 35738222010417)) (node (lf 1826975) (lf 882793497424855054) (lf 1826975) (lf 1826975))) (node (node (lf 1679499) (lf 3195197) (lf 1679499) (lf 1679499)) (node (lf 15906218149) (lf 9298086841542593069086) (lf 15906218149) (lf 15906218149)) (node (lf 128107132035269) (lf 134154579869812) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 792724804620124198) (lf 16040911047) (lf 16040911047))) (node (node (lf 46730922074131) (lf 3211631) (lf 46730922074131) (lf 46730922074131)) (node (lf 16308920467) (lf 1080976073237823546) (lf 16308920467) (lf 16308920467)) (node (lf 44535388905489) (lf 1004403883784994864) (lf 44535388905489) (lf 44535388905489)) (node (lf 1648386740300103782) (lf 8707718976887310499876) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 1319067) (lf 13825761358) (lf 1319067) (lf 1319067)) (node (lf 94905178124558541550665754) (lf 138551887888456) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023623) (lf 639585917903945736) (lf 2023623) (lf 2023623)) (node (lf 17114783975) (lf 7674728336952530599984) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2617319431) (lf 3408153) (lf 2617319431) (lf 2617319431)) (node (lf 12416589989) (lf 9298023787849274884120) (lf 12416589989) (lf 12416589989)) (node (lf 1630403) (lf 1004407180038225934) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 1044913185855340558) (lf 1892581) (lf 1892581))) (node (node (lf 9731956875) (lf 3408201) (lf 9731956875) (lf 9731956875)) (node (lf 16040583339) (lf 7822257251347178405932) (lf 16040583339) (lf 16040583339)) (node (lf 13893214411) (lf 950373881590972452) (lf 13893214411) (lf 13893214411)) (node (lf 16175145161) (lf 882802294725836848) (lf 16175145161) (lf 16175145161))) (node (node (lf 14295408773) (lf 3383707) (lf 14295408773) (lf 14295408773)) (node (lf 1098979476094877844) (lf 138550948364346) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 123709085556881) (lf 116010422599730) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114718439) (lf 855775192826740774) (lf 17114718439) (lf 17114718439))) (node (node (lf 8191210140627843104910) (lf 83572547584016) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723839311931) (lf 9372081008709192351820) (lf 68723839311931) (lf 68723839311931)) (node (lf 14564270233) (lf 738665109706276872) (lf 14564270233) (lf 14564270233)) (node (lf 16846250171) (lf 7674728341350577111096) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 9740205138888510980100) (lf 3162407) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58827831877675) (lf 123155503644696) (lf 58827831877675) (lf 58827831877675)) (node (lf 7822338331541218279556) (lf 116008409333780) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 6567806583544469602324) (lf 7315726437) (lf 7315726437))) (node (node (lf 26939175854089) (lf 3473749) (lf 26939175854089) (lf 26939175854089)) (node (lf 167129056116752) (lf 139649520484396) (lf 167129056116752) (lf 167129056116752)) (node (lf 14832771277) (lf 1004410480183771174) (lf 14832771277) (lf 14832771277)) (node (lf 1941613) (lf 134151156957244) (lf 1941613) (lf 1941613))) (node (node (lf 6715326495144419672198) (lf 131954482970668) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642841255) (lf 8265069192104676802624) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728659) (lf 127557509644348) (lf 1728659) (lf 1728659)) (node (lf 8892402629997261095088) (lf 8707664936990316838954) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 15100813457) (lf 102264245534736) (lf 15100813457) (lf 15100813457)) (node (lf 69823216705591) (lf 9372081013107238862932) (lf 69823216705591) (lf 69823216705591)) (node (lf 1728715) (lf 7674638242969750470664) (lf 1728715) (lf 1728715)) (node (lf 139104597410012) (lf 1071984262045827132) (lf 139104597410012) (lf 139104597410012))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 1351813) (lf 113259361976336) (lf 1351813) (lf 1351813)) (node (lf 12819292319) (lf 950356287525617672) (lf 12819292319) (lf 12819292319)) (node (lf 1810645) (lf 8560226073697495678984) (lf 1810645) (lf 1810645))) (node (node (lf 5033517067) (lf 3227955) (lf 5033517067) (lf 5033517067)) (node (lf 33538393350181) (lf 7822284265248361283614) (lf 33538393350181) (lf 33538393350181)) (node (lf 48933166948361) (lf 14966587452) (lf 48933166948361) (lf 48933166948361)) (node (lf 9003074085041038983332) (lf 936830091722719252) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 14027202705) (lf 3211625) (lf 14027202705) (lf 14027202705)) (node (lf 63225878470707) (lf 139650191573046) (lf 63225878470707) (lf 63225878470707)) (node (lf 8191291231262545068174) (lf 1004417077522071594) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127590573) (lf 801730897652367396) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3959644179) (lf 13087801408) (lf 3959644179) (lf 3959644179)) (node (lf 12416639129) (lf 1080976074177347656) (lf 12416639129) (lf 12416639129)) (node (lf 103367511432038938879508502) (lf 1099000917779185732) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16980549875) (lf 801737494722134064) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1122437) (lf 3293455) (lf 1122437) (lf 1122437)) (node (lf 15503515783) (lf 7379517368183718068248) (lf 15503515783) (lf 15503515783)) (node (lf 11806208975238779568176) (lf 122606285078542) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1013431976714764496) (lf 738668408241160206) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1417349) (lf 3244351) (lf 1417349) (lf 1417349)) (node (lf 11879669903) (lf 9371900839435329765406) (lf 11879669903) (lf 11879669903)) (node (lf 119311039013001) (lf 950352990869733412) (lf 119311039013001) (lf 119311039013001)) (node (lf 1908841) (lf 801734202898137130) (lf 1908841) (lf 1908841))) (node (node (lf 1243039678052057092) (lf 3482023) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12416606357) (lf 1080977172749467706) (lf 12416606357) (lf 12416606357)) (node (lf 114912858317001) (lf 950367285326413872) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735787) (lf 8707800041680603316260) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1810581) (lf 14228676692) (lf 1810581) (lf 1810581)) (node (lf 138001528610995) (lf 1080977173957427276) (lf 138001528610995) (lf 138001528610995)) (node (lf 1777753) (lf 666607515668217864) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 8707908134668730171440) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208302727) (lf 3359007) (lf 11208302727) (lf 11208302727)) (node (lf 15637880997) (lf 109961363914776) (lf 15637880997) (lf 15637880997)) (node (lf 55531042086981) (lf 1004417075643023374) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876131) (lf 7674728318260832927758) (lf 1876131) (lf 1876131))) (node (node (lf 113809185431687) (lf 3391821) (lf 113809185431687) (lf 113809185431687)) (node (lf 16040386703) (lf 105564659515436) (lf 16040386703) (lf 16040386703)) (node (lf 8634004080183119200394) (lf 1062965521542905892) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 1071953479075741744) (lf 7315742763) (lf 7315742763))) (node (node (lf 2080579607) (lf 1008895936393117712) (lf 2080579607) (lf 2080579607)) (node (lf 34638441930803) (lf 8265042170506912530496) (lf 34638441930803) (lf 34638441930803)) (node (lf 132505178546321) (lf 116010825252920) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192107241) (lf 1062940778772791334) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10805829777) (lf 1080950781651435536) (lf 10805829777) (lf 10805829777)) (node (lf 11658900736126696767532) (lf 16107814990) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 761883) (lf 6272640657369000624136) (lf 761883) (lf 761883)) (node (lf 8389566573) (lf 1062953972912341052) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 9731907719) (lf 3309863) (lf 9731907719) (lf 9731907719)) (node (lf 90068884532266470469812234) (lf 139648178307096) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1630279) (lf 950373880517230612) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 7674611227969055965204) (lf 7852630117) (lf 7852630117))) (node (node (lf 1225023080250851336) (lf 3539287) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12953460909) (lf 8264979114614571089974) (lf 12953460909) (lf 12953460909)) (node (lf 15906611405) (lf 1062965521677123622) (lf 15906611405) (lf 15906611405)) (node (lf 13429720636300764741676) (lf 1062977066146562152) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10330428896601853558792) (lf 13087637548) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076653869361651925158) (lf 9371873836529263165504) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762089264516544363790356) (lf 129749620613180) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1990771) (lf 882798990016872490) (lf 1990771) (lf 1990771))) (node (node (lf 8265006124671624741008) (lf 7527136352371890192400) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 11732696719620923932726) (lf 138553498501216) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1663131) (lf 828737102253850632) (lf 1663131) (lf 1663131)) (node (lf 69826975227967) (lf 1099009158747635772) (lf 69826975227967) (lf 69826975227967)))))))
set_option maxRecDepth 524288 in
private def p38279 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22fc6fb82d51b7242bc45e508f903e223c17a4adda11e0f9c10e83fd000e22fc2248adca11f423c40f887707fa380445f90e91bc60924169877aa13b382471287e107bd423e4478007117e0bd46fb4dcd83620f324bac20306c20c9245ed0e900b23854847822a87fb22f437783fc917b09146f1820304be387c00388bf1c4608741a5833d1c1238946fe86790f060ff43748e210eee1f9c4ba90ce87fb0ff410e83a9041202941474821904200421fec3fd10b9226e34b872687fb0ff44134829839e3732413c2451bc6080c1a583491c4a37043c1812706510ff61228de304be387c352889d104621e41f043e38fce0f8a1f0c203045208ac1b280591c2a0b546dc4007917e37dc86a8291117e37dc1048c2f1c120a541518def1c420294374828f0752435c70d800708a60f84712834f06960d146e08e011bfa10dc1038127213a378c16782d11c2a36e41af832311362274450881f104620a444788bd104e0be41fe80c9019a004284ec20706c20c8c44e882310f243a41148e15211f1aa416b8e2287c30a4470488bf1bee0a8c71082951bde1ba410480a5051e0ea461790d71c36001c1f08e01048a097c19e83491bc613246fe8dc10406427484743e1985e029437490d71c361a14104828f0752012461883e1103e21dc44d90e31bfa0d0c1e383c506660ef46e08e1521ba43a46f1823321ce00bc48f84591046180c4a284ff0f361f6c39650e984060d8c11482270d52016471182d91b71439e12482d31c3e388c35186c0a1c7081c3c190e306490f8645f8df7086e02943748209051e0ea445a87e107c1001e0028007007637041a783431c4a37f434287830652226c40f894321cb1f843ca50d78092115427e847d0e5a05643d390d6a1c70d7c1b08e1521c30b3c6f150dfa15a0be286ec5790af6386c86dc45521b313f423e446788a61a142bd8466a1af115423e872d213e18742e7858ca11f1e0c093908f0651435634b8e2105463822869c9511135434621683ad07b9217619e8dfc906320c442e49498f3204fc4168948a19f1b7435186fd0caa24a44a889148fdf1fbc2f687f6a19b382471290cb8fc20f92864c0670b79431e22a847ca18b233c861c93b128d430616e8e14a17f1bf417a892b217b254c4484933905e24ca85dc95110ed42e6412887a92371954417891aa16f1b7c13d50b58e4a42ce37290b18dce180a857c2f5215b21dc4a8888e848319cc01782410ce600bc3dd90ab82ea0e12854c43b05e9429e24b86c6a14b10f417a50a390f242864a98884a1330eb470448bf848622fa847c89b103e212409f48bf917e3822838c127064522fe84c8e1520e2389445f83ab068a37f245fcde3213238548478def04ae3804215836304060b0415f8e231b721aa402c822f10f6209445f87fd07fd423e12b8e01213238546f1836320e23894101908f1b820eb412d83451c3e37f435281270646227441188790451426670490711c4a378c101908f1b82095c70082bd1bde096c1a28e1f1bfa1a94093836107660c8c44e882310f241f41648db8a0e3378c838909904b6387a84cce090fc219e435290990d81427e22a80510d3a11e284ec5790af6386c84dc45500a21a7423d509984ae380433c83631c2a423c6e0891f104624ac4a2879b0f2a15e42bd86531c361154028869d08fa138470484fd1c421c0414e82bd1bdd41c66f1908f1b82095c700825b1c3e19e435290990af215ec70d845500a21a7423d84970d8a248c41488ad20e20e3a84cc25b1c3e095c70086791c1241c41c788a9104625143f0879a90a3080c114482d905a214284bc9511105425643c909392a62272848c11b1b99423e0dd8dcca11b002c193508b8b520e12844c5cf210f187c2c648cd929a2332842c92d2107253443750818de602c4147507f904a246432a472f8c261734320472b8e561964397507d840a0164115507b819e2dea83cc84120ef255c42f50758d1e1b62839cac7144e033c5ef506fa0e641bc50a8529143941ce5068b9f0a5a2e92838ce0908723802837c5370a622efa836c0570d4a08aa70ec453007a119c2318e1d093615ec6e04e1d9c4a126c70e506b8fbe300a834c27304d61a4436c50678162180a832c78b0d1a1eaa831c6730e8e1ca2830c6310c7a202c2fe851c91b724fc46d505f8c62174c2ae8640a0bb008c009869908f5036e06d9058a0b718c42a084d70a3d41660d181d2a06318cc81850579a8234fc2de5055a0921d72829c5bd0c061e3433987d10f7941461e8904f8fae1f5433944cf835a00ba264c4cf0b4a1322826c4550b0e1a6423e504b88aa13d434e815908f9412637686eb0c05411e2eb8194a08b06940d3802ea087242c364c95511e51b1e36486490d8d410626984e6a07f1374292503d8c6a16f44028602a077174c3188545205e17ac31f5039874a054c0ca50378c66122426b853f0a3d40d63e6903385060f3a818c4890a4540be24486310a8a147a816c7d3101d40ae31885510c2a18fa814c7cd0fe90f2e26b85008333061442f895710a9063e0cc85a9031d0f261e586010791409e36f86fca04b05b40d581daa0471a3436c50218e161c74339501f8e1a1c7c339501d835e075280dc3ef202940661d28194a02f068c0ea501582c6071a809c0a3014e180a808c205075a09ea807c201042d403634086891e89) (ReplayFast.packedGroup 6 0x1e6415a827f0dd21e640038ddb04020aec16082bf1bc6388c6dc86a900b20c1c39486750d2a386c01e82190456437685d886a84ff001c6ed8def04fe0a64704427f84fe00c46f7802d07521e641e790dd21cb21ac4a88883000e376c10082cb21c7438413d50dd8f3243941328e1e84ff437404c8def005a0ea43cc80071bb60804704829921c61cac3b687631c3e388c370827f110e253443790e521d700e419f8dc0a1cb001c4128ddaa1c743746178c310c4a404a86ec7992122031286cc4f109fe180a86ac48b0999432e2778602a11b1a94362402d8f32083c0038ddb1c1200b44a3c299054a37bc71080a50dd2432a016c0071bb60d047128687067e370401c8e090f32083c100821b10d6254443b8883128e00b419d835d06de0dc470a8de308fa37bc05290cb0dde0afc7118db90d521c0602c822e88fb0eb413d82790c9e0024117402d800e376c10086870072086c438893b109e083c0928131027e00b400b8025185e30c42bc857b1c3611f43808dee88fb0a9c86590810cb21bc423e84fb0c051c062bd8e1b000e376c10086870072086c437894d125a1c0434a908c8e0315ec70d8579005a005c0038ddb0d0e11f486e84e11c421f9c36f8700928f0d04712833f1b82251c70450cb854e0a3a860c48d005d251e3bf80071bb608043438039043621c449d894721c9423e229857b08c91e666fb8799211e37dc3cc80071bb60b3c70a8e09053e430284cc6e1213209ea413c09b104d4266443894d10de0852847cdef1c12001c6ed8293211e21ac4a888832132026c6dc82df05b6388c70a90118dc24042860d08f085a427643690bd05e942660038ddb053e080413e88270dc20eb48608e228f3337dc3cc895110d63824847c0071bb60a7c45f83411c492b7634980071bb600c401e80391c36370422a858721b122fe100868704291e666f18df7041e001c6ed820110ee220c19f83411b8238247128039053e084c437894d125a22fc56e8def211e1f840038ddb040200e410988711276251c343879904fa194c3ca4799800e376c3438201001208ac32886a50f32387c2bd868b1c36012c86e508f800e376c3438df7053e423671087e7204d2b760038ddb040237dc704829f0072084c437894d125a1a1c84786ef0dd22b74846508f9c12001c6ed82011bee0a7c01c821310de253445c892d0d0e029414782af1c421f9c84682d71c2a10b41f2508d9c42388c826c6dd0df922fe0038ddb040237dc14f8dc10072084c437894d1172378c1d4894b117e37ba4a5c88310ee09ec13c864f001208aa45fc3a9077a385421683dc905f21bc4a688b907b9209e100829304f12096100867d0435207e027904c800f001c70443fd905e252a003c8bf1bee207c1228e01086e207c1fe864f0c96092470f8007117e24846fb43fd903e092470f88270d46388c70483fd104a3852413ce09103e092470f82451c02001c45f8df7086e209c1a28e250cf2248617a88b58d8221764498829929a2482412c2dd103d0ff61fe8def21322092413c3fd1bde37f41d98825917e37dc40f82451c0210dc1fe8def040a001c13d908f1105208e3718726836706cc0d8802e903f217419e8de310ba097c70f86a507fa37bc1028dfd104e22144118879045241f41b28db91c2a207c37082e11c45207e6fe8de307fa37bc10288bf10ba097c70f86a5104e2214411887904520d9470a907d1b7208ac02989371106207c4478825000e37dc1708e2305ee1ce407a8503105203ca413cde310ba097c70f86a507fa37bc0038827040a09ec13c8653001200341159095065121761fe8de31bde08140038e0110ba22d46fe8361045221e44118885113a38241d989750ca609ea45ac3fd1bde08146f188bf10ba38048468e1506c608a443b881f116a37dc2188007068a426484e508d917e38046fb90d510ba0ff46f18def000e38241a28e25211a388436f87e7219a207c45a83e4a11b30c410488bf04e61a4486586ad0dc61d7c10e872721c6423439450e38bfa1f2440386730eba115c170851ea197388c45f8df707fa380486580071bde378c42e86e1211e43361028877110608ac004827ca19722fc21e8df690bb38246f186a91c46193c1fe8def040a001c42e827b04fa426404d90e31c29217645f8df71c0210dc42e8883103e229c1c7485d87fa38043278de30d52388c1b18e151bde0814003885d103e220c13e809b21c5423631087f090bb38046f183611bfa38241a28e25116a432a412d08d104a2172865c8bf1bee10dc00390caa11b22fc8468883103e22d46fb8e01104a37f47048437068a001c866508da11a02641fe8de31bde0814003827904fa426432786e11c2a41f4873ce2321c70b846dc508d904a37f445f80071bee21dc40f88b5067a0d147008e09086e4332412c09907fa37bc1028007104a21e4411888504f2209e1d98e08904b026484683fd117e378c6f78205000e37dc114907d06ba0d841b28db91c02385407282e11c461b8413e8883110a221c40f8823104a223c49b889f05ea1cdc21487f9084e0ea4413508d87fa378c6f78205000e193c32886a504fa387c442888704be208c4128e0110f2227c1b0908d044d43863708e2295bb1f9c710481d903a00421fec8bf1bee0ff47008add21ab10dc7044add95ba3854870820315ba38541fe8e01000e)) (q (ReplayFast.packedGroup 6 0xbd213fc6490c961cda117c68b0e5100b61f08e15005a22e46fe421b87c238540168dfd117200b46fe821b1c4a1e0c0038ddb0d0e08041178def04fe378c16382c510f6388c6dc809b0502221c4a6889f12320ca400788830ca909fe1178def005a37f410d8e250f06001c6ed83e11c2a08041b28325114224ec43e888904fe36e41668e230dc21aa423e427f8136016413f8280845f00b46fe821b1c4a1e0c0038ddb07c2385410082bf05760b046dc8de31c460d9402c86a9064a4254117421b800e376c442821b0cea1a24341867d1c36388470f876d077e0aa437484fd0e510efe442821b07c238540168dfd000e376c6f783b5113a36e41628de3077e0d94443894d10dd0efe1f08e15005a37f41da83be90df1934100886e913b0f8444e80071bb6221410d867d1c3e031c12782ec913b221410d864907c238540168dfd000e376c10082c1058e0b346f78de31b720ed41b28059013608bc8518280910b0f8470a802d1bfa001c6ed82010c9e21ec6f18365113a388c16082cd1bde36e41da8059045e21e44a98885077f0efc704489d805a37f41f08e15113a22e61d58e08913b001c6ed820110f6378c327802d1bfa0f8470a83650dc237bc15f8db900b208bc43c8953113a194c192487b85760b1c8708dee84370f8470a802d1bfa086c43d83651bc60b1c71188838d46093c70f487b87c238540168dfd000e376c10088831c460b0416382cd1bde378c6dc83b500b2026c1408887129a21ec11348838ca20f8470a802d1bfa001c6ed82010d52378c15d82c51bde36e41da809b0502221c4a6886f913e0c9210dc21b1c42220c4378e2291070f8470a802d1bfa001c6ed820105820b1c1668def1bc636e4441836500b2221c85c822e90df086c71083e11c2a00b46fe80071bb608044378953110a220c6f782bf057636e46f1805906ca1c04117488384020ed414d90b690df0f8470a89370ffa1cda380c87b0ffa253449c873684372b741f08e15005a37f40038ddb0402382410d82991bde0afc15d8db91bc601641b288b9045d086e0168dfd000e376c1f08e150756080410d886b12a221dc441827b21fe37bc6f182bf06ca1c046dc447d845e002414043e1800e376c10083e11bc60b0c16782dd05b637dc6f78e231b720a4c87a8887129a21bc87843e19c120f846f780071bb60a641f090cd1bdd0f860168dfd000e376c15e82d71bee388c35483e110ee2544435909121e100b60038ddb040200b4700847d21e221ac4a88877213a378c4a58e1521c637bc16a88bd1b71438e4a58e15213a378c23e90cda1e221ac4a880071bb6433487990e6a17b011c017509d9296385423e90f110d6254444180071bb6080416782dd05b643dc6f7447d88fa37dc0038ddb21230a7c704494b805a380423e8df70862252c0038ddb041e08048488def2132388434182a105ea30bc10a50998dd20294157828ea12300b4700847d1bee10c40038ddb052642748784e1d91220bd2617d0bd10d9252e0168e01000e376c23e8df70752252c70a84311c120a7c87c422986c61aa4114494b8752001c6ed847d1bee08041de8def052643c443589511106438c0038ddb08fa37dc6f7829321e221ac4a8820105ba252c6f14947815e180a23ec20f185e11f44a38e0888fb11f415e8def21e221ac4a8888308fa0b2c87080071bb6080416490fc985f11f40038ddb07520ef46f78e09053243948784ad58d261fc223ecad52132001c6ed8c2f186206a470482a5053238846f783c721b2424423e802d1c02001c6ed8201014a0314018804b1c361a2470e88b9917221da87fc2bb077e37ba87cc82f21e1426656a83a9000e376c10090f91bde42646f190ff1295426687c8def15aa0ea40038ddb0402093c70f867d058e426471151018dca436287fc95110d643c256ac303041e38244a3802d1c023854215847d15aa0eb46f790f9a1e221ac4a8887721f1251e00389471bb543f68778db8a1f710cc1c650f9805a387470050cd8dc2433287bce231b7243d637090ee88fb11f46f182c51b720a9c6f7809b08fa378c70482c321e943c60038ddb040243c287ac291000e376c1008e15075a09e4443894d10de085434182b51c4111f61538def052200b470080071bb611f41648db921e7016410090f3045619243278215067e43ba879c20110ee21e44a8895310d6221410a864b21dd11f60038ddb0522080470a83631c1211f44a8886b21e3085445f82130d06389456e8e20a0c316942d39060917724ec45d50ef813609f2866c6a9219943ae427893b10e143a6309858c845308041144e1d85760af46f190e91c29370634988d18c4a1fc245cc95110d608623ccc61d0fe111f643b888308f90efe0038ddb0532080480882791c46026c1668db884ff193c117402d800e376c13f8e21005a0a94704402d800e376c875827f1c42001c6ed83411c4a1a1c01683a90402086c437894d11720efc6f783bd1c1238543f3842f07bd0efe4358951110609fc71080071bb600b41d48201216d0cfe84b886a84ff00b419f81a904fd0cfe0168799000e376c10086e5078e1f341df8e091bde385419f83410532370471280390d0e086c435887312a2241c44188d12022388c3b182b5000e376c71286870e4e1cac34a868b09c2386c70e8e1e84ff30bc61890d904fd43b648388d084ff) (q (ReplayFast.packedGroup 6 0x104022858aa07301842de495782de00ba4aac4e50a16061c46e49538c5646124a8c6e320c5253e15b90d6929b0a5486849458092412a463c547118d2506319910e927f18a488442178d12085a49ec63121c124ee33b904c926b080c877492b840e41c2493c5d12071072631781c8844f080c113432b840e0caa193c207064d0c9610383248653081c1944323840e0c8a115c203045509f6102827c84f3081413c427b840a09ea140c2050501118e229846288cb114c232421584020852286c62b0a1916062b785808afb15bc2be41cd8c5e07320e2c62f0389072e31781ca900318b440045118c561442285c62b0a15143e315850e8433080410c42138402084a426c94d109920de4a6883691572534455490392a6240a410c9531041245e4a989449197254c46548b792a622da425c953109521b64a9886c922b254c49548e3927e238a422c93f10891e164a7878491fb253c47e48ff92aa23fa46fc95511bd24064ab89009187230c49e49079186249a469c8c311a520fe483883e9073241c41c48c192762302456c93b1159213e49d884e8cab254432a481d92a22072482c951126920f64a8883c8f0b25043c24655922a1952481c9170ca9179648285e4920324042f248ff920617922cfc8ff0b3d23f647e859ea3231a94116c2030459463e0b181c78c5e071a8c6c5c90c7718a431d518b834607740b381d4a03718bc80d48a18c6a22828c4c7c7229521ee2b8887a913b18d444e44678076119a87ac20521e9036e31b80daa0b318dc82c502d8c6a40b281fc633207d11d622a847488f7115423d47918aea1e42099c5770265191631886448c8718c432146418c62190231fc6310c7d163e2b8858e8b1715c42c544df88b2137a23bc45508ed11e622a84788a3f18cc28f46478c62191a24ac45709290a3e106828e8a4318cc290451d8c661472291c6330a4514963198524902718d4409480b8c6a202a407c635101d376e0038dda8677083c19d41d98c6e076280bc637202d074e31b81d2a03b18dc80e41d58c6e07520ebc63703ad203631a880c902318d4408510d8ba64432878c7b321e142661069098a1030834840502b8ba640aa812c6372049446e30c863103ee446a0edc63703b5461e31a874d084220428c2c1c50bc614328c1c1611105440e8aa84a69107172431481852206220a450c7b7114146063fb917d0fe545fe30f81c102ae05248bc458d8c3e15c40ac858ca2fb1c1489447f78e221e943fb517ba246051c0aa9179816600ba8bbc7c7126d45d631984890b7945ce4598860a2e315ec6a9510d8c6218542a8864091e718c488648d78902410425388d711bd129647984a4a2df135c8b6c6150a8214028b5c62f02be071a8b4c8590309459e3e587c90ce545962f786010fe923664a788d8a2c31c448b051638c2e07aa8b0c7050ce5457e30b9126a29b4534577515d884a452a8adc6311139227e4a6889e83d718c40f5911aa2b318d43a5880b0b6e038c88751578dee1fca8aac18711a915fe2b7857ea2a7134c27451518dc644a28a7c187108120ae104835280230044483882aa02b1f3480a50f982be060a80ac41b2295239631783fb2029052e31a814a918f122487c4847918e211a0bfc17f10b2210a0c3c95711c905fe0c3859502fd44ce30b863103d244ca8a5c635229521de2b88876a29b206457b514b8e9a203a8a4c6210fe5451e2a3903082a715c40a95145861611221bfc4d70c050df61be85bb06fd448631a91208b1b1e9c2c6514381ba048a8a0c16b073205340c9513f8c6244ca89ec631223544ee18d8450a27318d43e387b9081a2032844c571211122ce4aa88b2a26f15bc22e857ca26b00fc06251338baa190a48cc61f123144c63a89128a25f0d340e0512d8352448a895c48111f7255c47d859ea2531ecc3db8672a10f15c484351278c62156c2e9863ea24b0534891c625038123ae49f88eaa2431f1c406511f80e606123ccc7a70f3144761d1818ea237158432251198c6e107480e415382a6163288bc403088d44562ba8602a227404c01751118f921fc2887c54f0a45443630a85550c7d442e2ce8180a20f18dc88351098b8e14ec31d5107880e4072874c57121d121a64638868a20b18043f848a3929e228a881c90d10b3253c42c50fd8c4a43f287fc61721fb1f343f850f98e96147256ec63508260754300880c90bf2b7442f50f78fa21f3c33950f18aea1f3c3c850e78c6a1f4c20e8812a1cb15c430d858ca1c715c42c64ee79dce10dc76a45898ae21622870c1f70c854336371875f045d42de0af88f4a13b18d4212874d1021424624685bc9c4b1f1c711c6170fe1387e3a887570ce5386e03984a69bfb18943f94df7865a0f326f1c73f0e8a19ca56ec9571211036e0b880da92971f3449bc6210e2e1fca48cc14f03810f8614586728297105c1f041438296050c01749118912133247ac62f07d606740e348f391e6235e4aa88d6918b253c47a48bd91e6255442b48b991e6255443048a18d5a202a433c91110cd227630b8642910b217c4ab88c48e5f18c439748838b9218ea10bc03d042d21ee2e7861f0b1521de30d84690b1521be26e902e90b701dc417c87712a220ca1f0c7d30f72203210dc6790d8100b60038ddb043637dc84890f107c2385410d8df71c1210b4016882e88fb244442d43bf886a) (ReplayFast.packedGroup 6 0x2e48bc52d3902a29fa968c7b106d146960f091a4a59f02fc01752cda4b2118a8d0c1ab2341101e20381d6a59705b480b52c983460702963c1f508994b163618077258720e449252c18a2e15a295fc4d30a1d4af638c87f2a5770a0c1e452b98bfa203a94cc161253146ee0b891baa56718549594adda572190c2d385a915b94ae62f785ed0826481c209880ca56f00fc8ff512b8c5644aa95ac74d0ee94a1e30a9286a567155c32252b180d6131a957c6690e5128e60d284df0c05073651c81cca4a7183422e92529c7703dc71d52a389024a8a956c28f05b21f4440952ab85260a8414f8f84a5530a6414d8faca54f013c86352a581c6048a441c07311054a8e039920ca543058c0b08a32a53f18342c044af897a12bc2de529d8d621abc2de51bf8c1a13a48df858095cb1a34572529b8e2e1c64062418382c2060a2bfc45d0afd4a660af8a8aa52f152c3225295880a40ca943c5550c894976850889088df06a492e415788de055c43d52858f4a1fba940c717079549be42f927aa4b7188438b8500a383005404b4af38b864702574c0ab005d2b9634587ee91371ba444d462995be07e43144ad98ede18fa568c54b0e9e1dea51cd1f50a2127962f5863e8c532b7c942862915e225ce1ca92808c5328e44b9862915dd25de3e689768c5328f45768ae924b62b440fa8629250e181c312927b13ca149c49b87170bfa1fbc280879308b615f493788f095a31f345788977a1fa10144bb49e5a4f614e4571497783520f341a0927c92b31d3c2a185208c53057c303856f0c5227945798ad115b21ec43e283fb22020674430886320ee219c47f88fd12122564268847f24f6200429385330e6214745724973882218943e387f3101e25cc1d08763089125ce4b9897722a1499693286250f8e1fcc34986350352102481683cf22421b8c10685ad22524a4e22c8602a51f4a3c57752918d361eaa942caef250a4a3e9458af4a51b0e84139528b902a2bda942cadf250a2b7c3dc840d15e24a263a68810a50b28f4577928b14722bb45788ae9250a4a2429d8ae0a51728e45778aed15e22ba494292890a4e14cc18c86d70ef61d2c5735289a4f64a1e484926fa0ee49ba942c40925071d348165281861649fe2058448a4fb0c2c2028448a4f7181c31d52798e96147293bc45d1fc949d62dd81daa4e71ab43468672a3970d541ad832f043e472a938d0f71015463e1fa819d121241dc8c7526fa4b62b4c56d819d07ea45aa936c23104d90236043808d005d49ae110826ca4d31b3c36a8672a4cf08cc1355151a4ca1f1c31287f30d2644848a8880ea4cb1f1c46852638dc619ca930c3030891497e36a846b098949763e983cca437033c90d850ea4b707845405211819e0712880c19d24212ba60fa89e6947713643118501036e440251cca3b147217245744a3b8b8a170451d525991a621d292bc69508f1495606791c8a4a715f48df84eaa4a3183482091bf0af9493e48088dca49b1f0c4805223a4460712925c69908e949263e98812a48f122428e517d8e2245f2922c4d31201490e2d385bb032149060258476a47f16ec0c9523d80961a6423d523b819e0722285c4810a15037e06f802e81d7076c072c0e501d600ba91cc623246f41140e043cb8a860f2a91ac81d123a1b02919c85f0c75023e047818ea4631e4c87e522f8d3a431a916c5390c7548ae06780fea4531cc4408522786a241941ad47738e621dca912c8eb121d488e2ce850ca443131c266868f243f012c8635157a2ae13a290ec3f5033a463a90dc5e3038948663718728a09b1734826521780be09b290ac7cd0fe5484e2db8524a4230fe48b5520f809611e2906c15f019e0604905c85923b103b60769058a413028406252078b7607528dbc55b236d12a624080cf0952476245ec8bd0b0112a646c84a8a21712ac254857b221548162e98642a40716740c2520184721eec35e51b3808a025a458d1b3116147c60d487cd23e147fe02d8096a3fb057c0678952a3f710748fcc7d3101947de406880b07ce1cc40e5850f23eb23ac432509180c642428f9d1670c0547c63f987f10c061a4c3738728a3df13e406251ed8c2e457c3fbc717126e1fdc2fe91eb8a02012c23d47b58d321fba198c7b506621e428f4c289079d479e80980c4a3cb136c3a0851ca3c7245448f51e1878e180a8efc619224d47760d781daa3b71a3481191b58cc61eaa0b7c16f2369476643188e912a5475e894880aa3ab00fc062801d012d474e2e7858ca3a3412428c84dea39f122428f51cda2ce24da8e5c0b7005d4726240850ca38f1b04481891ea38b1a4c393495782ea255a8e1d0c70d2a1a643fa51c188ba15fc27291bf91c623da252c60d08ba12942bf51bd82b21eaa49ec619127946ee0b6802ea37316a482c51b78ba6191a8dac32f026546ce48386c0a3631a6423c51af89ae14728d6c6170c8946ae30c864485f7403c61782faa353134c28651a78bc614328d2c1a32245468e0d481c0a34305b4099519f8b1e427c1ad519d8f8e203a8cdc7b91019466630b91978ba618fa8cac68f08f122f645e8180a32708c4175518584620e12855c2372155456630985cd0c7d443e3e3880a8a17134c28551098f8e4562877c32d06f943860278478a1af08c41be50d18c2a18fa838c68f08e9418e110821f218d41363098642a097)))) (q (q (ReplayFast.packedGroup 6 0x325c59e8afb019e27a41fd89fa95f718cc31a8b4507f62bea59ec6dd0d0618cc31880f5022a04746108d45006a015403b85070dfe14d459e4279912a087414882fd1a760ae468483ad190e21ac85d90972022354413d82790c9e002404d822b189a0b7c6754c87840216c42d985b50b46085c10988bf20ae00e46aa84fd103e31ca4fec2010522085c1098215006a00e433e86870d0627f415a8c37986e321c6d88d9d0b0e4d0a66ac94d19e1332e1488d13056a349c34186dd042a21d449987e30df9331e02c822a93fb0ad46d34895843a42fc44a89fd19c6331c60b82ef057132f631a863118d72e5c5ca88151715305e35686330c6a1b8c3af875c93fb330414886330c621b8460b842905fe333c15c8cc518d6334465e8c4301364d3c07a89fc997b10a437086330c6e028416d8cbd0d52332c07a80f300a642bc1154ccba69e0bcc004934a98d71cc4319863707ce404417482e5212e0284032888f01e603d41794c17982e31ac663c2fd198931ae39886330c6e0bbc17482e5014201949b580f2982f330414886350c6e31ac6628ccb199e305c1d483b3084e0ddc6634ccb852233046358cbd0d52331414886350c6e333c60b83a90876109c1ae90af10a131ae16190a30d5232f260bccc10dc20a4413d9097111e42a466749fd81f6336427c876b0ad12536354822a916f045413a4895843a337485f8cc1052217d42f9936519c20ad46678cc513fa4a5405f80bb19aa32340dd8895088233441df894d116e224244acc6b198a332c1ad83510f161124214840b0676007c44a82f502fa224c60b8829214e025a66ac14d03e236b2387c70f0ce5225644a839293fb087467089fd043a18c431b80bb074a07fc64649fd856a02fc05d80b5018633146678ccb086e337431986310c6e09b413a823301e6310c64681ff031202541ad85650d26336423c80fb13fa33529b9c0a101e527f624d89fca6cb1bdc9b2489585ea22b444a526d872e49b29b8c39723094d9617e82b8a1470b0c16582c9197a338c621907d214643d285fc21d05220abc1538ccf19c2331485f9364a6df01649b6c6a5045542fe85f8cbd05a60b3c67187fd19a142fe9b78c4326e2338c16b8cd1085a4db4324864f0fc642fa9b8c6a926d94dbe05286330c6e0b5416c8cd119c610b435482f5112642e4115805300ae03cc0838c16a6db016411590bb111e42a29b5c10919194d9610e82a7198a0abc6708ccf014a0a442d986350b6a18dc141936526d6338c16b82d319a232f42168aa707420e14665836315194dae31a8637199e0a4436e936b197a0b3c668842d26d34c7c55353678d461cda9b2ccc519c2333c05286330c6a4d945a2936919c61b749b58cbd05a2310c0678507191a4d9c4fd536b8c6618dc9b553698c6618d45a28cc505ae0b641698cd1188610b40678b31191a27ec1d0811504d54d966708ccf0c6616cc31a85b526d2338c16b82d905a633446218cbd07ea10b402c82272176223c17980cf16fe4d9458a5369814a18cc31b86dd26d232f49b5c6a90e6e24e448290b9111e08ac17b805300b203d40798c42a6d318cc31a82cf05a208c46688c4307ea2c5464680cf0a0e27c49b3c11d19b14d961ca8384a6c70d2c1c15361921249ee2e0927a9a0334046c9535f84564d76361935b920e22029acc05b01e536b62fa85e7038134066d682dd1a014d3e9a782f2a6af00d48075355a10a1bfa9a9d09f08f2011413a53518972427a9a7d25d04f94d3617b934ba15a08aa9a4c4810a5e14325d2cba5173e14bc5df4ba58a5614d45d253478a3a1494088856ca68b1d1c247851c88e3186c26b85430e2611c428051f38c4247ca9a1c4bb0d1e011423d522b8a5a48aa929c5c324a504ae09580a9005d433e33b90cea683164c2ce863b10be071a99fc0450d1e12ec23c533d8dd21a5c1568728a2a318948a8533786760d6299ac14f0b1545463e38635266e454422c91210b5a4cd4301533b86364b1a99cc4970db14cde98d931f0cda197c3e393370e5237f299bc7c70c421fcc89085ad0c6a436499ac3a1036e112a3dac6950f693dc67b88f831e560a4c7d54f719ee20a5414f8f0c9ee33c6414c8f70a667188438e87f2a6630d6c997c12d06754cb608c8568a657042c08f851ea6530e8493053278f8e37f2992c4f90ad14c8e010802322513c4e7b68f1305323e92990d32126463cdc1518f24a6470a7c1508fdea6433c4c7da82a51f494c7e1d0931d861e112298dc31926330e842245317a62e0ed41d58f82a62f3f741d98f8ea4df170493753158a8218fa0fec1fd22b54c4e0459311810600ba987c019003644a2986c9d50a722982985c50f0bbb177431d5309901e20443db90f6a60f082c104826ea5d7150c97553058eb640b2981d01f0fe54c062af92ff8dae133297ec2350d79137626e802e90ef173c43b52fb8dce137a97cc5cf09994bde099802ea5eb198436c52f3808e012c2c552f18e920b9a977c68b04dd45fe822917e899f4b2c0ec81d702e2133a976d1291021035e06b80dd005d0226044807f005d4bae3a584d70ef6147436686d30b6e49c2974d0f722632034898880e910714ec44152e78a8e1d2c3bd52e58d864b8e4838874a5c31b5c3bd52df8bfa140296ec1af03ad4b6e2d485b909954b6633e900f21ba08aa96bc85f23194b5637c8ef2a2f3) (ReplayFast.packedGroup 6 0x15c116433f887635b2179c2f701ee0bcc16c82d51b0a365c21682f485e742a462a42a780d60bbc100829105720a9c179833f182e09ba19fc6350c6e36146818057044e08ac1ae864f04f60ea41d687851b2d0bce3198637067e028403280f301ea0b7c16d82f31b0a10b46cb433f8c6a18dc19f8d8518c603dc41382f307520ecc1d684291aba365c1bb8426867f18cc31a86e30d721d743b082f701ee03f462f42a79a2634ac60b8d2320da339c16e82df1a2e312421680f705e500c6002827905de225410e803105720a441538d2b1b0a30e4148809f18c643cc68186350c6e09546d4867d042a21ac43690971122209c1d483b3075a35746cb83770f09027e3198637013d0a9e3198637182e0a9c6918c33067e027c630433f982e35e48798cfd05ba0cfc6c8888f075a425c41342a78cfa0854435886d212e22441538c1d184e0d1c60690f3104e30641d682dd18550d1e17a842d05c230aa153c6330c6e0d1c153809f8142027a153c67d042a21b444882a705e90d1e319863109f21d8499642a78cfa08544368891054d0cfe37186330c6a0b7c35c875d0ec20bd4153c2f701ea0d1a018c2af000a09e444a8291054e21b444882910a120a4417a803108520a4431a863705060cfc153843710d625b448090bb05aa109c16b8c6306ba0ec219fcd8505ae35b2018c4290c6218dc216809d067e309a002c279112a0a4431986370bca001405280310a120bd445f80f305aa016c615842d184d22fe44a82790bca0a4400282af0062142417a84290c6218dc14188bf15f627f4216809d067f0cfc64f49fd85ea10a454389fc95f710a4613842d150f10dc4b649fd99e20b3c6b648bf917e4374153496d8c6a18c431b8901059e109c6768c8f073207fa480c6310c6e3284615833f1ac522fe39882ef0c6a18dc11286a910a20bac1ae8785884e10a417a42a78402085c1098215117e00e433e8683054d0d1e1a386a798aa03ec6ba4347885218c431b8437068e03ec61f833f18a10d1e31886371952359c19fc18d03fd027621684311ac100c614880a50bca142401a821310d642ec319863705ea0bdc07b843b18aa03cc168805319a9001644a82790bca0bbc10e82910572001443588732176425c48290ed107200c419f803d013a0d1c31986370d4e0bdc07a80f701fa317c05080f300a601944a68cfa8e6b1b8413e46a78c4e142607a82f6868f01ac31985b10c62168c24b84c7099613e43b5856901ea0474086807700aa30fa04ec291067e00f434486f70bca0d1c24b89f101390d1e148834708c60a441a386330c620bdc07a86270a1214c429d8bdb0e362ef2313c6330c6213e42b245098c6618dc28443478c6618c431b84e105ee03d42b283470a13347c61886e121ea09f462f809926b10d1e31986310a7214b429b8ba2813f041c9ac409d867e125c23284630ade18341a386e121ea09ec13e809f013a189c2d885a305ee1a9c293850909891a9e27488dd030e24043e2873b0e6e1a9c28645098c6618c429c852d0dae2f6a1a3cd13183a348c17a843704d2343a19fc7850dc2346a018c005009613f434a90db08f2125c01889f1067d0016109800504290cfe34a804b09fa11e41a386e121b621ac4389097109e09f4001850902b21cd2018c49713e20d1c370803500620cfc10943479a4625b41a349f18cfa1a8c97282148063125c01a821310e221cc43a884f1072241c018867d13d31a8c36140318062348c4b6c4b71a3e1ffe07e82f68063125c2bc827d0062002403b80fd02b2320c25b8c808f0b346c6b890f504fa404462c80091b1a253416d8cf68a13012c27e90db08f215e40188347983a12ec691403184fa003409f40058d0e19f4344864d0c9619d40188003000a00d401c850904fa221c44f87851ae231f46cf83471ab20ecc194478589fa11e439a881f1b564cfc61d4735981e12ec64145e584020a44449888f2106425c10b8213042a000c01a80390cea192c33e86870d060a9c157827d0a13346c6378d2f09fa161c95342a7986e369a13cc509054e225428489fd10d6425c13c82910e6a1ffc2f290f30f0a315c1668d968f0b0b2c1648c628bcb1e142f247ff9a2e0b2c69547858522026c13e86df056a340239ac9fd10d6425c85d829119961b8487a827d001225342f2c5e505920b0c62245e598ae0b1467a450984f2225410e82911a7a142415c8d09190e21ac85d90970bca354416e82e119d643cc62645e58dc243d413e8c4d00120b6c4a68cea8a1309e469e889505220abc6a68683042a21ac85d82d5059e0b5c6268ceb1aa20f8e02c894c84f317d42f983e7206609e21d7c3a104d909e613c82a7075d0ec602c8226875f09e444a82911a760abc6a68683042a21ac43890bb11760ebc67583b106c634dc28483651a660d041f18d548a1318d431b83f707ea0fa41d08aa68763214411386a900b2354416c8c4c875f0a441578d4d0d06085443588751266080431986350c6e0b4c1688d51189a08c44f483af07622ae41fb8a86876318cc31a83f907ea2c521d7c6350a0e14246a283af07f20fd40678c97023a27c21d7cc0b1a760f9c14886350c6e0ebc54683e926d10ebe1d883ab075e1b74313863707ee1ffc39a896d0caa1bfc37e86110fce1e142f249e98d06085443a893310e620e431a863713d21ff454b49e98c6a)) (q (ReplayFast.packedGroup 6 0x30fa04fcc5f000a027456f85f113460e044c083bd12da0ccc10789c10bea18c42da86370bce168c04f826b0466267c0178047032a07fc0e0409f841e17c4002809d15be317c31986310c6e00fc04f8a87005e263c4cb896f12ba306429980cf03fe32346268c43012a189c9554a878be2001404e8adf18be18c431b8c8e9303317c002809d15be17c44d1896d07020cd4199820f138217d42f986310c6e2e8c1e78981014a0a2c543803f005e323e0418c3f83fe304a543c27504d61acc1198673005e1a34023835a934718d431b8427150e2e8a4b6c09d017225b41c0820f066602cc64c49818c6a18dc4d1896f07f626024b6c9c10be2317c03f9266870327042f88005013a2b7c62f8351187e0e04167826b12da0454609496d8be2001404e8adf18be25b460949c18be2001404e8adf18be304c1d285f1000a027456f8c5f0c6218dc0ff811d017a27044ba4ba399a235b414f8d3c938302743198631171a269e5bd852b16dd25d64e08cd88be302742fa85b10c6216d431b8209043e17c44ba83a5067a0d24122825d03fe04cc08480b300d232624bac21f0442001404e8adf18be25d44d38c3f068a2e8c6478d3b1a260a5c6c090db19ea2e12647cc8f1a1234bc63782a31a4e436c67b8d1a991f0a5414e8c731aaa353486d8cf71a8130e63a487430ce5269e2f88975043e00142fa86350c6e02944d38c39084e323c0b78c7a9873269c00285f112ea029414786ef2132027456f8c5f0c6216d431b85a307020d1464d81ff032a091c61c4c9b8be6179c3fa8109023a0bac12487771979269e2f88975043e08244d3809d014a323c64cc99f005d323e31885b50c6e168c64781ff01060652647c115021232b2633c231070530fe2f985f507a2001404e8adf18be16cc31a85b50c6e0e0466e8383084d25d60dd85f18442001404e8adf18be17c464b8c9f052a0a8c6498cb10dd242644a783a918ce326c6d68343069e32641c08cb9059e0b5c16a8783191e32d461f8975212a0f8a633cca5013a179c2d183490696319c2c58cb919ef15ec5c243818bea17cc1e6838099bb001404e8adf18be17d42f986350c6e0f441c08231084d0e062d985b507022a1c69e8cdd1ad933d663c8d890af635c2646ccd91a3e0a646ba4c5f860e0c0c04e8b92984318cc3189324934b2fe4413cc03102a30123c2c147005d02764d28827134a02743c24c1785ba09ca4ddc20f041a0f4204ec9a5013a10a431885b50c6e168c08d81ff12da269c0ca809f04b20d44107830718be0b2c4dd4c13992e327c14f8c8c966301649a649a598260e9421486310c6e2cc404e8c13085217d42f985b10bce168c05e80b3017222540dd8115023a04244d38cad182e1fc43cc83410f4a431c1e884c7041a00bc67a8c21134a351421d8d749843308421d8c2699eb16c42d985b50b46415c21d8d7099db080c83649a5893a2692656c5b10b6a26a61198068934f17d42da8333026526963198631134e269429589a898270e9421486310c6e0994131824b04ae0c140ff8c8f191a304c6568203006a19f48368ceba1ba0862640cc81079927066a2829f1ae9027621486370c6a02744e08ca1872e109a63dc20d051e19ac0174c518526333a598c1ff1129270631b86350852027421385b30b6a08c41c1820f065e1e14164830505960c1c41389bb885218cc31a86310b6a18dc2d1896d03fe065404a856b18f641bc05b8b311382314462a8d850a0e20644dd4c518c6618dc21c907318a131ee6ba84391acd2cc621486310b6a18dc2d1896d03fe4c4c0ca433f9b0234ec1508cce813b10a42d985b5013a35b45438c7b2309027604e833f1662328219fc09d085231ec650409d885218c431b809d18f60e940ff811b067d339e129877699bb0a8c14a8cdc98f70e5c543409d885216cc31885b50c6e168c04e811b03fe25b40bc819518f62a1c66ac24d070931ee04e85b30b6a093413383851b22096463d8cd106b60d4401c878b067619f4092821921d604ea04ec09d19a9338e62c821899bb364c84c8d1699ab35b469e84371ac5332e16a83d0990f1b8413d4c8392da0652640c2bd07a131f60ce916a98c7241448e4c61909620d262fcc5f1ada10e46b14c5f885e10cc6b04c59907221ca624c6610e513116283883d01a1301e1a587f097f7301c40c8bfa9877141c50e4c39813e0baa61bc2cf089127f640a8b8c8f0b27f43c24c33829a0652332c665047e00ba618c05f00b60b9a60bc6350c62305c40d881718012a6654f845d153130ae4f183eb13f530660678c3e950f18d431b8a8718321794179c2f3154d306654386350c6e2a145868af987f22be260bc6350c622e64604881917fd303619e83cc98171b7437f4bbd8bea17cc6fb4ba38bce168c1a1834521c52cf686e83e2813b027469d842b1a6d2cc62158c9a962b08d41364afb8f061e52543c637150e2a0e1f983f107da2a0a543c6350c6e2a1c58183eb15192a1e31a863707d20fbc54b433f867e34f24fec439087634da4b6c6310c6e05340ff49018bea17cc31a8637084e22fe14183d0912b327c21d8c96904f327c21c8c9a8f0b358421e8d3a8bcb0fec1fb8a8e8a13015c4a642f387ea2cc2153c36310a109e6436889105ed00c604d827c800b087444a8279000a00c41488035042621ac85d909710da224417982a6868f) (q (ReplayFast.packedGroup 6 0x4dd61f583f917214dae35c8272998319bc335845919810c5e1d0831726994da61d0830f08a14d963b0880aa69f1ed423a534d83f211428bdc01d034e45ea9a5c69313814a962a492a4a6634cc41a953358d1609d2996c6590cb61f628fcc61f0b1e42248fc920ea64b426417153158cbe19b439452e78cae1ef27e0cffd1f820a7c7a352e58b9a43a48d88974a55f12e48258478a55b06e430152a98cb64aba58cc6e9051d2bfe57f83f907ea2c6257fcb4f07f62bfa945c5a70b520e0a8cac4b7232949fe0d487d3079d1c9634586d90cc21c9289dc31508a1369e2d485a70706369c89d52778f121f62937c48d010e132a774c0cf0a19373e6e78ee89ccf196433487aa9b9f399c0be8dcea43f1a6490f525b82be4842926c37b06f216f281ac61f069640d291fc7b9102148ee2d18602a42f18d484080a50c061f4414751f98d261a542c74d798c5e35e28ebc48d0999037e05280c481b3036406f51d18c3e40d68449034a39f1a4c3d550eb8e9643aa8cfc4910a4946163e387f2a2db187c30151518dee494a89dc237005d44763a78522a20f02ac17550f381de00ba878c61f0b1d43ae46392e70bfa136c36891d68813102481650a9a15209d286dc1f5227542fe18a8448a17b1c24339508b8b4e422a854d217012d05be0d2816ea14f345c40850a3843a49b284ac30b089941b637c84e89b0b151c6c241298346405c0eb80a10251419e8e985e7099133560f8814d2239246666a8446810b05342e88d9312320214822505f8a421494244856ca0af18d43e99067079d36a620481a90fa60f3c0f8814d074636a422382c1249140d684f858ea06708241a84a0d8a6a283280ed04522f540460be80fe960718940ac87a7233d2a5e11b8272951b0fbc1f58b0295072a0c5468a969223174c2a289109fc7134c06781c523ea143245fc1a90f9a22fa7e4c6190f8e1fcc468870d0e3e1e7c8948e1f10153ee60d4841520693e7620a90ee96a71be45a94d018c3217346804f778d9a1b4c87b4f739e3634bc7b94f159f3a3ff414c8f469c93106c3e98e48850b0bf41188957050a0b8a724c1a92065390672c8e4105323922773c397043a09aa1d5c3ab1f223f241d98fde87573b9c7c283ab1eed3b9e1da83ad1f8d28e6012857714713a6e31a85710c3a1f1c8094df7858e0b0c409414f98a217448d8814e9b630ccc6d6c165026536ae7d38f15054a3ee26d4c5a7247d26a624689a89b4f083c10583829b3f3e9c7d8857b1d11367674d8fd90af63f8a546c3eb1519365e26684c70d1e431a6c9cc510c3e17440a7869925e611e26c8c7c71b1b1d344054d89834a083c19d866f208901f62b7860d11fd01ee03d800100f936163a792469af30674926408f874a023a6b8c35b06a21e2c19d4d6d81d240fa042c169010a06426b3c289050603126b1c3a5031d053e0a790869ac3106496e4d5d883240726acc7c7084a20326aad123028e42f26a8c61f035235360ac81c08aff15248e7441f8c3217340ac90e282e705cc20f901682e318342bf412982e204a40174a8d87d20fb45464d3d81564ab2252c5c30949253e34a894e93831ba44e04665841619922f2c3f10bc934de33e82149a5f0a4c954454d8c3215322c3c6990b0d34ae30a9314918f18d446342178402085a0f3c16703cd342630c8d0892eb17344ba409d83e602720fec5d503f92b760f68adc81b7077c06d4d278f9a1e62691c33521e1137629185210922137268dc1a303ba07020f3c1e7220d345e3db87b321ee378c40740ad8c0602b48e84d0983ee417a4aac4d312a9243e1ad83510f161eaa275c53909d6243c93d4d0388aa187c680c1590b1533f64e6881b133d10b6773842b085a3b4267dcf971f7a0a547f84cf783ea05340c7811708a133d6208844c98a3187c6284ce188aa11648b64cdd86760d52668c5cd0c261622662c6150c8533063ec8602997b170c4df4cb98c021fca048c55f012132d617f927e996318042f681f5038132b62ac8c82994b0e8464dc31908a10f061e08602993314dc9294a878c6a15cc22b87b9150d269e31284590ae6269a647c3f9247532362a18c8388aa116492d4c518ba24cd2626c7c70c6a11642b986250346180a487c8e3121d024622a84570122175c2634c43933e20644e84c3f8a5249da5dec967017a26d25d1c61f0b152a1e0b585bc838f49bc0e34a018c4a269a4e0c2a90e51269e3e681a90c05265e202844c931f10448a8454d8a9a07dc32249818e621afc3ba49758c26162a2c3c58708f5189e20d91f88be31ab43758672813b186489f40058c4e027c62f8451000a317c313809f03e21142002c00512ea02742f986290f3217c457a49758c4e027c62f833f12da25be4ae844892db25b44b78d13053e33024b7c29518a125b669d8cc5053234224aec4052131189e1d0809e8be318d4318928b15dd0e06009801d01890cfe19f8381053e0a946a64381998a0a8c670409f8702027a2f3c04b0d2a436a1c0cc5f000a027456f85f10bce34ec6628299054a34241c08d4c8bcf001404e8adf0be2179c6678295054633041c08ce08bcf317c002809d15be17c414f8293067e344c1c0d099082a2ef204fc9c118be001404e8adf0be2268c4b683810bce025404f86330c6202dc2b28975134e28045b5853716bd179e2da85a31906065a1c0c6310c6e) (ReplayFast.packedGroup 6 0x519c0db837ea84f14ec0679462833307345ac81cd148e057c2e48199102a0734311898916a22d5c49b871728d617f43f79427281650fc3c988f128ae2d1a0ccc815039a26245a88b57166a0664a3540cd81920332a35c98728322d023aac75517ca440453554678c6615c431186011982150c1ca816f02b240cc05b80c1005e12448f29455a4ee1f644ddc78f06a91d56067819d191e07140af8a7e8a1f2cd40398a46839b51540f7850f039a519c8bb8a26839b06a428787cd1376188ca33863522ee269c99987f30e1644a44058731039a2f7c31a8754a8cf143c3e6945503e224dca33946990323012a33c7cd126e2e4a9b0c53328be4d82a30cbf514d22ee2665cccb079947de5c28a6916c5143ea2a81f10a1e300c40d8b928a1f4a0ca3041cd901a0f9c06785330a1e16542c991f70bc60732a32cbf314d22edaa31c4810bb95186a30945503e24042a30d45503e2206c40a8b9aa8bf14cca264bbb8c4613d42c54b6596ca20645dd5011973220646044199890214bc2e4815f00e6033ca138199241a210480841998b92057c0398883019e177c0cc49538a66033c2e3893f090224242ee818712a5492620d9248a8bb08d41395455817a5152a2dcb9b102a2e62a2cca7f102a29f2a13c53320ee061ca2687fd284d515e22d9438a8ab070c31c81ff28a71014994545197ca20545f141398c16181c5f9407180e204e40c0544f9a7e180aa26c18720ee033c8d3c1cb039216748d3544b82be072aa23c697043a1ca2a1bc3a5286d46063e3862523021fcc01380192535470e02591c28da31b44a23544980924f023d4c5a71a061ea2a23c6cb0ce54a4e2b99292a88b0bc40805291a5220d425adc53316b55106a208b60a8873ff47c482971f61510629d8a02a87f1c5c2a98500a067083c819543d89ae1482a1dc84f119d50e6303857ca86f0254823437f8c660dfa4acc4d712b150d67bb87130ee950ce3ac9166a1e713e4278851c81d303a487954318b1e50be27e87eea85b16dc034542b8d86118ca14c8cb123d509e299921aa84b033ca10542392ae0e120b7c14702dd508690d859d0a21507e26b853f248d507669e82e4a837106c898475589ae1d5488a52618bce13121cdc40b07364982a0cc6250e2e135c2a183cb268a24dc3da91668bbb219483b88eb1212177428652e186324b82a0bc633268a4452a0ac74f0ef148962a987788a1f202c406873107ce4c2c0e485df0bc618ec912850ea44714cc304863b121241dc0c39222a45b1824916541389ae14fc3ad9246a22b19cc8279114a823177c31d540f8f721034408522389a6033c911540d8e9643ac463844325714ece0e280c72765502e0dd8876a813135c6c25407838a486c2ef818712124632a01d2790b6e500aa02c15910ed4c2e432907711d6242498554038e961044408527989ae150c93c54018a9e49e2282c50511f947e63d3815923f21fba9ffc6cb0991450e1829142a22716bc0b49112a3d306cc8f4802e9a2f345c40653fd835226ea9fdc29b1d854fe601a93f78d0608629bec23126f91fb634182148b0f22849c790230fd9013e0278586a7eb230c44053f38b1646c487153f1a0421fd20d8c85f18f9023e0a6808e828b05140d853ef82c60fbc0e553ed90da0862546c3f315194fae2ac8778a27b185c89e53e98f4e43a220ac32d08294f9e21584311da5407605c901ca7cb10b477553e3841e08341e4494181c61d3c4a053e1890214a425353df883640b2691c80b1a46378a9eec6950d2616229edc21d05060ae28b9c6610e4d2cce599852f167d06660af819903890ee68b983b8a7b3016c0174db18922416a0d8c1b11b614f5e27a9240a0f341e40815397a72e07229eac7b9084220326a6c61f1a994f4e0ce8c8ea7a3031c0e452bb8c32468a20ac41525754f3e80984dea79b41843a5854b0bd617b428e85b71015142e294850aa797387c9ca53c984621ee4210838494d311a46284a5d8ce61c1c26c828b0de9275652e8a690a6227529e3c55f0ef92be61fd8af8a78b134c9d550578f8e46023d4c7a92251359682b8602989f359469a80fb189d4f0e20a8231060e0baa9d8c0cf09a64ec29e0c2ab01bd4efe14891e6882f1ee420b9248a77b1a5423a53bb88fe23f29dcc7a50f3e19ca9dbc54b22b14ed6118826ea723174c9c853b38e9e14829d8c1cb23ea4eaa82bc7d320ae0f3c9d7c6f309bd4eb62969040819b033440e4599819e134c308862f033a0fac3e181c90b2e21842cc88fea75714b428652558a6e134c92a53a98b5a202a941c41b250543a62e690e8a74f361c6a982a31b5d430622b90c0a74b14dc08253a39082040a9d0c84102014e7e1cb82311f3942ae1cb90aaa73b116c4ba539b8b9a4bcc9725377a2ce4dda9ccc6cd0ee9461e3dc9186a72f41e408050a385fa428a773c2fd1dcd41863a5854b252e418431f45978c5e165a9cac7b91015165e26980cf0a5a3f8c0e28597272723fc43053918a8a18fa9c7c68b0db14e363a682e6a717134c03e51818c4a4602773c2311dcd4e260ac87a8921f0d6c349890ea70f033c0e291f5257d4e16119826ea7070374119830521320b9a8c0d1811b214e063d2879f1c3d1ea63d49086a6ff004443f537d882a0baa9bdc7c725794de62109188a6ef1fcc3f8879d203d4dd647588f6969f4dd459483f3169d))))) (q (q (q (ReplayFast.packedGroup 6 0x486e093813aa427122c26551fd8052006c0624019804e006406251f78d32483a8f8c4db0a49472e5c9946917f1316656788151599065e62c8216825742ec86983470ca20c9a020c1970326016c020812aa33707dc8264129837604a28bfc6770d4a128c361514b8cf633b4889c463119621e2885c68927d9441e75582931d85439620e81af1acb1f4c31a8d64a0f702b493a5011a20e0a3a6c8c1af0fa6439c16c83ce9b1307846c441538ba2054a6c4c1a31a993616378828e9953329c6548602991f18040d2911297ef068c90481d29717186431f4b898dd21b941e74b7f8346075a5b3c7b106d52d96312921486030c0461c8774968b078c8db459592121652589c61903f2190a546c16703d20762541c1e3202d29a62508462948303d44e7d441171507269488354838b06741f581c8833307140cc81f1133a267c4d494191725272e87b93ca937b26f41fc83eb16fd26f659283f3168924fe49f881910362fda49fcb87102a2e22489cb65102a206c5b34595839607242ca94108b27061c83b94248a23219498588eb0b26144246bc0cf20ee061ca2683e710221cc4a1041c59226071446b8533127d254e8948d9091af244c0e288d7127f45dc5ef48d7922607143e38953033a235c067893f289a0724484877324f626f4534917717dd26f68bb8bb4927f07c41f383f507d6466c58441c591ae07c40e28533127d071646b81f1038a24fe5bd881b17c507164a9819d11ae07c406781c5289a0724484877324f647dc40d9464838b254c48988d703e20fac5cc860b038a49ec49f91f6838b0fac1fa8b090f720f9c067890920ee061c0e2859d245214424a9c91311ae07345a08533019e254c4de944d121249ec5a38a69166a24fc3b985df039126f61f3918916a1254e0e681f1165a206c5ab491391ae07c40e689bd12a614cc489495391ae07c45bd881917c9244e0f889531226242493d877328c220648fb49bd96b2206459649a9a8b6206c8084913819e06749e989130391254e83b93d3289a244e1f58b9a838b06740e288f520f5235e09c8a6b0a66073452381990c72070c07a81ff11ae1f444898411251229e2489c19d12d625a42d387b9225229040b183f5038e4e2453748d78272066431c81c301ea07fc3fb8a78827318e40e180f502f207fc0cc898f027122f604389a890ef06a46c44827951a2a0a3fbc411229505c62e181708f5340cc8e547558b96442a2eec62523e1176e31287f68a1f02e48bf41818b8a22f20a4c52911ad04e60cc81812826060428781990bb6052409c853317bd04e683b8909231a501409c41498332143c2ed90771212218c42c81810b92057c0e1863901ea07fc2a981490c7614cc4dc89b70822452c3a6830b25121f443bc8713225105262e4860b0272272c0a445db833a057c07a81c30ea9060628785c902be06640e1863901ea07fc41394030bba176c431907710b224248c6860b0272272c5db8073030204d4208875b101e20443e887a88bb7135c0ce815f18fa07141f380c70bb5209e0ce815f01ea070c4138755838a1d548394827a0ee24244138ba717c6182c49f4827a0ee24242e48533284e46343058bb68eab067490e81c5019e461c58945dd8a762ed2287c5c90332070c31c80f503fe07345ab860b0a1e1d545a085dd0a6648ca3aac989130e50345a845dd9312261c2e4815f0c6a188c5a080cf0a6607140e5863b03360f9c484818723fa486c23f8731101e20442fc85fd0b4e16ec3dc87b720a6497c2a98b508a1f057c0cc81c30c7203d40ff81cd166a143c29d893f12a6244c5a0884709ae03fc06384110bb71d6c1e5d213102106660cc83cb180906661e58a7f104e0f2c0cc86230b92176c49b87170bfa1fbc3c985dd287e116c5fa8755117250e22eec15f139e27445fa8bb92832181c4a98be48bb717241e581990bba209c1e58199033a18bc6048bf502721f0c2b7875510c241dc47f890909a221dc29985da8eab50243aa4877a4f618ec3058bf6904f0f2c53f83cb03321724a0585dd139e27445dc94190eaa509c5f245dd82be06746048bb90c16254c49f94511212135c2a19077276511c61fc819d019e14cc64793410bb90f2e0cc8471079625ac4b48a7928321d5453590770a66242493d81bb14de21dc52f87738b8e509a1e5c1c30c7203d40ff847103320fe43e2910120ee21a4484895b07961dcc5f7860724f624fc2998bb517be507c39888010f620e6c58d47738ee6474c5da4773a202218c42c85c902be188c0398181026a1e9ca1843cb8332440443086c90b92057c23883f9033a188c49b87170bfa1f2c3e487ef0f2603043d383cb0aa650fc641845b08d650e44de94190ce62f6436580cf0a661dcc98543cb8e2e209c1e587b508f5209e83b8909104e14eca1381c717b1209e5d58ba70a6649ea238c81503320fe43e2819d038618e407a81ff0c5e209ca2c89cb02be1724880886110c641dc42c890908e22edc2a9814917e604e42b7927b11fe14cc26885db9b0a51420a4c46902ae21dc2e780b7026a052486092b1030111c6434895b20ee2424431885911b217240af8827102a0734311862f0a7601cc49f81810bb604e409a942728a2150c23890e50b1e169422d91af094e1cc42cd880088e311c426b8543268a27344e587a128ae19cc58e91e50f624eeaa2bc5710c46) (ReplayFast.packedGroup 6 0x11ec2bc804f1d9a054c1a18ec31d7e1f9c1b0879b068e186e85d894282a7014434e804f08f6427c30d81531cc205f464b8a5e809f014434e847b0af2013c1a28e611d7e00cc0be8127268204ac4244917a8763bfc753825b1d92090c75a86a527f6371402b82571d8200dc2508ec3122e3b341a783451cc23afc0be812715f701e40958832922f128433b87e728261b14730891f0686245c57d8ebea7f74feca1dcebd05463b0a9fdceff04b23a9a32ac467007615ec32a535f8d4a01649af52a7897247466c98096992f13d464b413b801604ea883cea71d660a7475550c38596443a844c04b08f242248634ecb9d963bfe15293fa9d973b2c14c8ef2845f1db41174efb813a15b2717d10b123d327e35293b0992f128c7634c938cfa1a8c25186c31247247c43692b090a71b149618078909b05648e847979dfe128477d4795a8521b1a13bc6690e59026604c827728ae0a548834655a87605021fec497012d09de04c8ebd1d4e0a7c7614099852252040248697018a069c04c82771d8a3534863427781320a44a4080490d2e03146498c911d860eb40d38277069e448c0e083fd0e590eb639587290c4a1f2c809427781323b341488049018a02847178ebd034e520434b91fd003209dc75f83431cc2448c8e8857b0e5a288437180f71b8a091c17342779d9a1a146488c93014e069c34b829100920c743c182770e5a198437290510c06187c0df8e6129060d542bd879684ef324464986970fb6189480991670d421b343ca8ec92186248c10d40998522012406294810d2e47f400c809902b206fc1a1834f06924a9c1d68277052a325c64a8ecf1da2404c1d986e50e5a1f342288439165909de22982050d2e0a447698c9d193e3b947718ef720261e0c34286e50e5a1f6c3e6916708a21a8421e8795165a250c13b865481330a4402480c5034e520434b91230e5a02640e083fd8c3e399a04cd48105221a5c02480c5034e448c39686e30dca1b6c33491d1245e02641d6ced7052a3bb204cc1a72246028404c802507fa0eb414a8e651dc60cf477b857b14420bc42288b84875b38c47318edf1dc23b3c01d857b067a3b4c768884d110e0a041d483d5075a0f6419d8ed508162e1a426d0b9109a0f8c0a08eb702fa091c6e343fd834e0c741fe8e631dc21a14a3f857b07a23b4c1aa879787b60f641d08b2687fb0a547328ef70f061a1401d81270af604fc42983fd0f2d5206a4094851d960a54779548585460a5c76154839cc24744766947f245e3b12a40cebd1dba0a74769547f8af600ec4a4547d83e64fb2a3dc5d30a8a279492351a791ce21848d35479807e025a8f0d1e102e151de039853101fd2d9e3d888a311fa2d9c23f82250d7951d6050929aa6f718949bd54739a6a34c41b08ce8a453134c914542f87de0fd459543318f920cc2040c08122f147e631287a702b2163ca1791f8a3c323c40c3850a878b0f148f052b98eb60f2e95c83ca910b022c0ca443f887e221485b50b18c4a06a48588b64a8e301cc88f843d020551be3e38798a8db056484346ed8dda137aa35c45d0df23beaa34c0e11ac1519e80b94658b520752a31c20f04160df2534c67b14d151860d787d3083a0f3a13ec6a90dc209f249ad0bb212e41f43278934a8b7077482c53b184564d6c3604e5f87e6057c9d84db99b72128472f4def9f2612846f74f3989423ce2a2bcebd1da60a6475454518e324852409c42501e2204c2fe86010a4a16e40ed54418a6a49ea877ca2d102a2892076c16901d9100e196840321de0f2415d8446928f42043748947051d47a613a8273043e08cc8f4416b83e205aaa1cc3ef07d62c021e9c20f041a0f4a0c8c19104c6064aa18c4252315358e0a68d62a84f1844836542591862232a10d3cf0c0502a605481a301e5364e6c98476a2e7195c8b944b18962018424a54198416083417351418b96060a697c4351dd5323e08d810b03a5246648c92ab1a5e3daa48ccf111e5a0a5c783416b82d60e8c8a08cd50b4e24622dac5b5191d06b60d681d2a50b1c4494247418e82491aa09c0330cf212842bd846528521b12a08c035068e43748074407880e3cfc3408f38880f1a24341900883db07b4203489d8f8e18940d1863703c622742d085a70b52202c056905881b7077c06d901c95d71be45755117873a07c488b5095881e4252a06c3a108a104a60aa8128a817103c0f08446951b1504a1e404183d217540208a8c83ab18640f18642808301040ea4cb98c4a32e29f3d129221d47b62aa91eca03316bc2d09018a7cb1c4c339504b8c26412c972442da7ca10b49f38ee4a8130bd444990b907c55016202828ea14f25ec4bf90a715ed431634290c48dbf1a3c23d40318dbe00c2a01c4e3093a118a9f6c5d50c8d4f2e1488728a18b15ec84790c50f354c2e283930a8a7b141c29e49498f06049c4a453bb99fa270a59ecb3d04314ece2928566a7432d7c2988b76a6eb4dd401c803d1d394dd6735803b1e4d4d06093813c8d0f1a1c01c8218832f00dc0cb8076a617026c87a888b81a220fc44552b18cfa0862095c36102552236440888d04fb08ac004827ca52318040ed5275a70238920c1c38b0305497e3a5912924e1447e2e5911ea467182429c918ca45305c49ba850c835706ac0e94dcb89c215e422e92411b95055e0678593274102166c981570109)) (q (ReplayFast.packedGroup 6 0x1cc242c60d211d113e2278af08907456c2d4840f1505113e0ad8071089e2b7a0e5c5e111f901c61b5862915ee2a040388aed209a184c8ac8af1224e15842a5855515c2279c5738ae324ea235c569407180e22bc2064c303269901c6314836b11aa0da48af8579013a28f40388ae30aaa176a038c62906d623541b4915f15c21eb44f3807302be170c30b8af707e625e44be860d08ba14dc46b8ae70a9618fc2d281cb10c2218c43286c911b2216442281710afa12ac0389471026e19e406484a7090a120c91a41cb8396031c88e48d78902397a46ac7ad13ce18a456f809d0c322c4c0fc8a3d20c24a5c32285bf250e2b84573852715c601cc240925508ba440a3d6d11b0c510dae578874d25022b7c3148af1279a2b9c94c912706d6191431f85a70baa28f43d689e715c214c403981e31502033c90588d7087a4e8a3d6c7ad0c510dae3148af12532149c2b0855513ce2b8c1b5863d11a9108e211923e91ab18a493a862915e24f34573912715c212042e5807311aa116c22e8aed0b1604d490681d51501235603985cb0c522bc49e68ae70902129c46a818724aa078c540436ba5022b7c1b5862915e24f34573855515c6134c2b089e70a4e4a64893904d227e190c2d385a90b7e492451e8af515da2b8456d845d090201cc2cc84a71502235482c8187018e4eaa94cc6190c51482e06785310902057c905911ea51f174c589528186064a02944c5a710154a0631481f902b6114293ac09d1479492e2e58073095148be105820904d945162ea88f28d57008401380f3283118a631486ab03e245128a6c4c10ad91dce31092808b2b033c3b9945f0b292bbe0fa84508c5318a4577928e889f0c2c207844e87c30f84174462995de453421486292289458e12d8352a28b2bc40ad8c9a8c5347e43144aef95de458c8a25207a10a085a8bfc52b038d2bbe5778af494d300dc5345145931e2b7a853c14d20652bbe0ad8aef10362b7c208914515e1423e22e8148a0c346dc89386130c51104e20987f7213a180490349978616265a7d9c547248d2fde0d18bf7008e0702569c1f915bd05ce0f181728f5b446c57847a18aaa45620adc39702b50da657b881715e9056e847809d02b62b4c51e81610f420e845768adf0ade171457a881715ee2bc484783690712186488d912720c2279c5708ae7223e18ac240885511f61eb494447a182b62bd44bf897b211e0da42e68b1315be205ca36938915e22bdc3d08de3214d056e84783a115be45fc578836915ee2b4c51e83f11f66457c570815b15da28f488d89e70fde47b4039924b15c611748ea8e129f67423c8af8ae102b62bb41d08adf06d21c5c9de8ae308ba446c4f38fd900e610ec70982631f6545fe847861706d244843e3880f0fe61b8c3db897b12fe4ee4468508fa11e45fa8a6d14d15bd45fe5778af510360e8456f50ff83ee46aa355cadf21fe1aac57a5163a1fe0dac57a50ff90362bba865c6090c7523d60f1842686d323d41b4908f87422b7c355d14d06d725ec4bf905715e10da647a83890c2e0e941cb8369147a2b4c5408161084a2bdc31687b115e2457c0ad916315c22bb44f385cb0ade447c42a88fb03c6120494b8ae682b7457c8ac93e90f4e15540ad8cd124ae1fba1b4c62f038623d41cb83a507422b7c30b83e7071225ec4be897f12f228f45699299211e2bdc3e3841b15b642dc43088630d922164451879915da15bc2e2818511a21fcc93a87930f4a443c89487ad0db61c2c1b4836b11fa2b8c18f80570d561834115857d10f2117c481508f872e0e944bf897b03860e8430b87f9084e2bc43e690ff060e457c942894b0fe60d2c3cf87050ce608d4366911b23aa09ba47ac3a511e930fe24b93bd187d23d61c48af507420e5c56f881b102e2bc451e8af715de2b4c18392830e9a10949508adb150223d44318859211e45643bd8aed0dae1714570818500e6446c4f3508f8ac2156c4f3911f15c141fe345875f0e4d227e02a84a100ee4b0c3634357a4ee1f643c7835686571b8c3b191c4801f08141408887113e41fc007832a9dff1b8c3b187289dc713d48ca404f9dfe013c37b91069d93180c3e3905495f71a3c907488b8136141c4458280928b1a9402c93b0809f3b2457d804f052e0a741488eed1da63b9412c825b048637247788eb90d4a015c4a28eef094645fc48e8925217620e411683611dc60d0c7328ecd82fa00cc03c49458092047c27a922f018a251430f80a303813b260278297053a3bfc37b910704ae3b4a762c477236243a49f9856d0aca16943b48524868f1a8c1a34ec1923a42ec6764ebf8d4a1b0c9ad907c9d6b012c86591e69b8b081404d80551039325e1b0885095f7013c14b829d1dfe1bdc8838ed304b2096c1218dc91de2250e75c89178d4a12843408347a6ba33b20a9c03b211d013e77f8ea7009e371412c943a809f0d1c7608eff1d4e013c24b81531d9a0d3c1a28e611d863afc019817d0546049c75e82431d6a015c57d43479dfe3a9c12b943a82a73bfc75381531d6a090ca1d41538cfe3bfc753804f092e015c0a98e61006605f403c883b120e3b0c1518ebd04b64234764412b824e04aa0a9c67f1dfe3a9c027849706863b0c75f82a306c23af412d8ec90d4a4d748c8404f9dfe3a9c9fd8dc52876096c12182571d923ad476086770d4a245c762869d00a2) (q (ReplayFast.packedGroup 6 0x4e6a302c3f315f1171e0ac90348b1709b40c6826e8b1305f403c452f8d124b3410b45118096179c27e92f924ad12a6341900e8907159c662856a88e314ac50e4447a61a29d2209c68326ad10363418b3c873b00e459e4369a23216ec87341fd85fa4f6a0fdc75b102507b6212875b01e20f2a0f4c21d244d079e29892a283cb169c88741cb92ea0d34668416b8b120d3c2c541678c2e5142048c29101bd01c604880bd00e10246038816b131207940b38971039626c404889c88397079c4e189b9136a05ac4c481cb0fa6106c4e491890fee33f20e5c9c3139227442e3848109a618ac5708909121a41dc0c393490a16031c39893c31306058c3d881cb11c9079e0f2807103f627242b093ec83cb26d40b5898900e207944e181e703ea07a20f3c96b02d626240f381e999fa027c4d341e793721724570890d10b2242c46f852b0c12134c038816b131251a44b88309080a111c1c490f9026a44b405d89cd20da25fa0f2c9b508aa19ac32e8631134e02ec0fb8d09139a2bc44bf872d136251ac4df407183ca259c0b58989137206a40f38071018e033c0f6897080e305ac4c481e7080a079456d87d313a207e40d48071130600a401181e928ce03ca0f4c1ed12e20fec71a41e783ca18c40b58989134e2b6c3e989d1139a205c4cf41e582d626240f38971035e079406384191ac2076c2dd81e9139a07844cf8627102e27420f4c16b1312079c4b88637134d07960f389710c6e07944dc816b131207a44b589c312ce14cc0fe863b083240b20fec7310c6e269c4e6860b231a24240c392bf136a188c51e87d30c75079e0f289b902d626240148023038603cc4b3896b138607f439881c303ce07fc60c89a719f907f60af80cf0a661444a0341e792ce25ac0f389d1019e2724202830b26fa260c1fd881518ae07a64d389cc83cf06a429986350fa6499494989cd0c0a188c8c689b51216134c46f906d1c9225fa0f2c96702d626244dc845503ce25c4067809d138614cc62889bf24f6242483b859328be07944c183fb27de27446d4899e83cb1cc420b89d107e627240f2899e83cf05ac4c481e7138607a41b441e782d626240f389d1250627220f3c16b1312079c40c899e82d727244dc84a902d6104c0fe896b0906270c1ce898f13a10e762e4862508aa11641fc910120ee242457089b5017a320ca1f89670a4e16544d841fd88aa07f44e1840d0a5e260c89c839d13a2314467b89bf12ce181c2e084708a5f07f44e1819d08aa0fd40b181c718a226fa209cadd12e105ae25489cd0a5e270c4e4816b12e20784209863b902a27420b5c9c90a5e270c4e684a9137211540ce881513a218ec4b58c51081a05ac4df898307ea058c0e3463b939a14bc4e1860b137217246568983243a41dc484863b15c214cc5de4cad8a5e270c4e689c9102a461c4e8452f813a25ac4e48483895207e430c89b90906446c8939287195a26c2206c5330a5e259c04889b082d710340b54c4da6f6189400d85730c6a45dc3e391e695db0e849a64add89522b4e0f09094950f3e047b7829f1e15120e25481e1034618dc1d485730c322b742418cc081930e8406445d78c324812254c99f15da26e425489c30bae25ac56989bf08aa116467e8c43139218943e38635189a50fc9498971136a066c1f5815f22fd175e56989bf1386181c2e085d7139202444b385330c76242483b8cfd18862a1c6268983243a25c257bc0cf272d2bb6254861915d92b4e56989c30c262bb689389c895a72b4c22a8c5095a7115422c896b0b9233f462189c90c3a50fc4da8ae1189a24244b89077216d2a0e1c5911e895312a44e4450d884a519454144a9937200a40118af71362446c2868aed01e602744b58af1197a006c011809d012e11544b38971195a14c4039815f019e15546dc84a88a1b186431883a90ae614345699287036e3302286c50d013a25aa286c9b90a1a32b624089b512ce25c42948ae68a1b172c30c89b903c60754322904d0b52149c82c80c7136a259c28689be97c31c640204b5582b243c257bcaf7133e26e45aa89c312e226c429983eb0b292d564e1897112ce26c46218cfd0b8e067465689b515c2242483b93792036260a57bc9c319fa31346214af592ea0d3c6684af18b9a340a576c1d50b4e4272573c19d02be3f8a571c411263923fe20884488b23182426985330c56067406791a72446164447f457d8a5215f22cbc15f0b2d15f6308856f08ba170c6bc88dd11e213943ef857c95c314ac865450d80e6143256dc6310c3206a49494ad38aaa320a540c1a9084d28f631b81af252528a6765910693cf17e42f985bc8e7b1b7434186fd210a4d5a39dca291596033c5f0464f8e76193c39e49a9935230024bec3eb16a925ee0af924a92f31c5485e491b8c2e18fa46ac6790942054a3d6c2d5089118a62d48b128bb71e1c97387aa8a1b120422e84d327c24554286458784061aa448d446d8f8e161a227c4cd099211b486044038c0613b48f343318f3e0cc20f2c30b222d059e0b381e51ab9023e0f7808e872b117470d436b82ce516a1b4c1671ab907ae16682cb16fd056e86e8cec80e30e5420140418c5201c40f1807112fe25ec1b5862902b607ac899816700820da42078ade83d701c4314904d15da0dac51e85c5089e0da430b8af103d64a5c902928713ce2b9c5708ae30957) (ReplayFast.packedGroup 6 0x486c41688af072530ce2b889a71a32030c8314853843a01022c4c5af0b4230ca222c5710b56168426584cd09ea418a1f2c3e518360c3465f8445069e31b4019824304ae096c6728d0d1a42015c35288531a3212842c48833217608b41b083451a15214e02b830d197e0d3c63680330ae2426c24b83450b123234685444587ca0c3465f85710b56168469684450486095c12d8ce51a1a348433c885320c6426c27a84cc90a734843528c1b00ae0c3465f8d1909421b1448e90bb045a0d841a18d0a888b0c3465f844504ae3432222c3e5183631b4019830d197e15c40be824304b6339469080570d4a19e4a098d192136125c42943e5861a096465f430d9a5e0c3468683e519ee311c01c84451a42358443590bb26de09446724cf78072111469083e5061a34340838c91031a358443a8907007e33f48ff820b092e33943ffc67d211912de233853702a511161f2830d04d23432215c87321da119a1f2c3e50856341c18682651a190f9660d8d2115b2348460d80351ac221d4483867d07ca27a469443e59a4212dc07a8c1b006a358443988390856341c1f2830d1a1a17ec2d787ff188e015403c8c9102f211140ff82cb03b51ffe2158d07183600d46b0886b2176340a25bcc1b006a358443988390856341c25b8ad9183512de03b805500ae311c1628ce48857306c01a842b052235844368891096e1ffc68e44b7983600d46b0886d112212dc62380f708560a4417b44b7983612dc56c8d2119ee1d9424b83e50a2e386c2b54cf7983612dc56c8cf71a4112de60d80351ac221cc41c8d5d188e0f940868d791a4212dc68a87652581345660d8d151a5112de2158291096d35e601a8d6110e620e46ae8c4710ea241c43590bb0cfa27a469482df19da33921f2cc1b1af20f946908ad9183635e41f28d210cfa341c01a8d6110ea241c43988391aba37dc6234e1b822632426fbc6c30d4a1a8c71a8ce487cb341c71083e499ef386c69443e5806a358443590bb07ca37dc69443e5806a358443988391aba311c6dc90ed10e222ec21582910eca145c16f8ce500ae01dc07a8c91037631b41f28cf7096f138427a852f1a310f9621582910aea15c436a84b71a32054c69687ab0fb6344421d83e49c6b0b7c6944e21892e388268ac0351ac221b4448886b217610ac1488509077e339416d8d149c4336e470d8d290d5a1d949c7842b04220ae270dc0351ac221ac85d8df7861a3434284825319c936e62f485a10c7d35e617e842a9ac310ac14882129a070b341628d290a123392592c6ad1a0504862f485a102412b662b88d60936b12844da41218c86048431f4aa78bd2168456c442b964a10ac553830d1a1a0994131824b1a42306c6728cc582b64ac2592c041198a3442553cd071a220a7c020430d9a220c34683829f154e21b44488b249a0715d42b9868b24c52c966838d11086e0bd2553c30d1a0e344414f8213042a10ac3418d24885715c401e842a951f05e41c9442b8bce3462186c3031a22340c67282c31a2a10ac2fd85f9079e16bc16281db188e16ac2fb82c70a4a34a42d68df7061a2a3c3fe8aa6951f26f41fc8c910a0e033c68e812114110c365928a8f1656033c18689f29ac3125c25084a31a324f5c68e4d5d80aa03dc03b4393887a0e4a681c5711ac2340c6bc82c91aba36e41b08d0b0aea0d742bb833b1a220ea443888bb1c3535e66ae8db906c2342c2ba835d0aee0cec68883a910e222ec6bc8e1b9a0e10dc14f83dc9af335746bc8d19007a311c59e8d290596340a6dccd5d10d642ec6818851044e1aa402c8d2905c2311a6d4c68d237935e643a890710e620e42b8804b1af234849a186df1836125c01a80570b1234ba6c8c4970d8935e635286c09abb35742b88d609a0715c46818d618d121a0c68c85e71a49340e681887910da357610c80391a5f31b4691c1bb1921340e68a83630ae2340c869886b1a4646441168d210c92086401e80351a324d0c60d4d238ae2000402b82192562306c3448d2126863462681cd1506c6214468a83630ca2340c68583270016089a681cd1506c6083c113805900ae311c60d8cfd807e15cc2bb80a127b133de2b3906f1a3933866628cdf053a32fa662c2a505323492660cc7702fa309260fcc7102fa307a65ec5a1247514f607c84e30a7932b635483e327ea1ce2646c12b106520fe28383e310fe20fc0684b9f8a762e7a641c57122d9315e2e1913698332b0c40d8acc93fb301440b8c02935326a45cd89fd173114d629b853514492fce5db881b175d2ef62db88090a392c0e2f5851c95f311745f949a99352206440b8bfe95e728ac40b8a2c95e31aa4a084add90da23be01a82128787085c2548fe887830f0c1e0453d9312127446688ef0a792b6e2508e2094eb1284232493b8cee1a8c49d91e30d8528f601d90c4937f1f4ca0d49b9883a36424dac037229526c601c910a8a5f00f429749a78d0a51fa0f3c5cb03cd16562988594933f173482549898d02500a4c1c43b1a5d009e014802692ff474c5814031852e00c244dc2ad113525c6371907e92d70e8c85340ed83ba03b23a0c4db0e81054e342815292cf185c94b40b181624eba486cce100e12396646807090271f4c69147a9872e1ea2120d463048113ae30484ea804f009c8bd47f78c1a2bca335c093260118ee03f91428c27185c95e460b8c26)))) (q (q (ReplayFast.packedGroup 6 0x204440785bb252143e608e84c6a1e313b427b8602a1cf439c7724d6185723582873c43d1da5387e3ad80711c3d43867d08fa506c63d3a865c2fd00812cce5998b4882cf059c020410380e614c408150c58a622dd25facb8517ea2fa2603c26f180e09ca85ec6270b4e4342853c4db0de9425637b9152a11f49548fa93d2a10b17f42ff929497e315143234aeb95d62fc283fc865108a03fa82fd05f0ad141ee2fe85ff079941b62f585fd0fe11dce2a187730f6a343268bcfd305423c8236fc77d0dbe140256fcadf1a2d418638393e4a09714940385035970a2fd640c8bf4981b09cc606826ea0372fc440d8b829fc718640f186449ee702c41e04f6fa13e05aa78dc1f9250d3c0e4ba8ef989ea45626f1c7f11351373649f8b80950f2a1c6f182991b99378e6f18f28901320243dec7870f790c6e18d83a108a2047408a8f0306363be2781c31b0212503277cc1f502453b2e08e8eaa9d7b015c35292c49d4f37d414c8de69c7319e44a2411382261dea71ac5a50b4e1af244fc037113d31ee22c8c7a9c63217417c4e2183ea386e12f84509bef346417246498c92192c39c4de3950e0a5478b4dcd9f020a4c7d44db39b2236cc14c829f1d7936ce75482951d4d36467558ec305263b4a6bcc45708b214740384d618082246648c8d611af20a541518f0e9af33c6c14e8f029ac3246495582a51ee52bfe1998dcc958b0294548d0991b0a1fca544caff15122a441fb8ac49a5f09742284d2d814a0a3a694c79d0ce53496366867298af183462b4d23807a34863448b3c9a3b1de4356877c8f3b18743e4879d0fe1222e370888a98f7115c63d80709a331d3c0388c389a2b18ac9c54d118d9a459a686c5fd268a459a63dc54f0a3d133e0528c7a81cb03942674d0b8c2e32f48ad43b9833a0ee490e46df80961b7a3fbc4d30fed341e32b91b49a070a0c0204cf78fc63be2672c7570f6e49220f2c1e522b5331e2eb856690ef0d446b881c1003e21da65fc0e7207d2a2e2fe88070a491e4619a8790831f0e9c989818e87d350e454583e9152932462d6907a910b0e944424c8d8eb2417a468d3b922ce2342636ccd121c243a2631c5cb11b2216490184a6989331240038e3901ee3b62624cc4901f603f46d94c499b8e03e471844f384b213cc624482f80ea20bc2844c49a136096c2664c478cae3122619c07125d21d72018c29701ee00c492e82f6876b38146f583b51bf5306e3e787d11c3e4bb2593cef30fbe3bda223c17d088d2c86105820d05c92b7e3e787d11bc64bb256cc6770dba1b046318736892b1adc24a4ad7a62e3f12547c5ed0c85292634b92ee925f0ae448c8040915f150426b91ea9157106407548a980b24dfa453cc851b5e15ec6cd479b86c22c6a381c7df0df915ce10685750ae61ba434b86728cff0a1c02043dd88760f7230dd0dd198d0f962ba857324e50f7e351821a87271aa4428438d8bf24ea2111c22300810c366918d1107ca341c1868cbf0bf617e42b88c6d07260e3421b83db07ae343419e834b07a234b43f38d25056e179c56b857b1a310e361c9838d18da34441f28d07061a32fc2fd85f90ae2087456f82a307b234942f38d1907be0cf41a583d11a5a15ec59343df9a220e4c1c6830d197e087456f83d918da17ec2fc85af0b4234341ef8d2104c2306c0ca817d114e186c52143df9a1a15c41f28d071a220e341868cbf043a2b7c1518d250bce3464104867b07be33f41238c4719ca1a949b78881120e36441f28d07061a32fc1048cfd188e091c672936f10fa22b443c88cb0ae234441c6821d15be0a8c69285e71a3219fc24d8d1d023213e454791d48cff15c41f28d071a220e341868cbf043a2b7c1518d250bce34641c983d918da17ec2fc8b2102a6186e1e883451a590f7e35f8d0d18da0c3465f85af0b42306c0ca844502fa2b645244393871a34441f28d07061a32fc1c98d2505460f7c6868437043a2b7a1efcc6d072634941f28d071a220a8c1868cbf067a342c1a58d2d00820c346198cbe872731b41868cbf0ae2179c68c8393067a0d2c68589a71a590e4e1868cbf071a34441f28d070b5a16bc686843707260d1468583df048e33941c1836116110f7e636838d1a220f946838d0d086e16bc2d08c1b032a05f452a43939a220f946838d0d086e15c42f38d19071a31b42d785a11a5a22bc2bd8685149e0f7c0ca438d98da0c3465f85f90ae216bc2f485a108520e846868393068a34b445488af071a34642bd868507be06543f88a7087bf0c3465f820919fa09841238c471a4233949b7861b0f350e361868cbf068a34b468883e51a0e15d42b8857720c6179c2708d25054619fc381892d125e22ac45d83df07520cec1ae838c915f34341f28d07061a32fc10485f90ae217a40be8c1b192233f408a8c47115e346484d85e709721fd468e80fb145522be696830d197e34441f28d07115e34941518852915f0f94683830d197e08240be8c1b19fa311c64881150ae215ec51080fb1a3a05e415b84f923aa125c51e48a99a5a229e3f08d10872731b4685839307423434214830d197e08240be8c1b19fa091c1308c4719ca34841b0882da6de21f4456838e872731b4685812707423434214839319ca0d841c688a7115242ec869884b064e486c328800104590e4e6858c6d074234341f28d07061a32fc1238c1b0066) (q (ReplayFast.packedGroup 6 0x29408680df0026011c99c850301e64ccc36b84bd03aa15a299cc041125e4ce47fd85091102230c32782d50ffa4c8299cc2a11e5e1b7492253338aca03cc054861903c60702973c0571dc60a449738f111f5e00d41e1886b21762532973c29126664b9c99c8e5b1e5e48ec01a8c2f07854ce62848879217621b44478413247638fa999cffb1e5a142401a90dd07854b9e14892e71e4e3cbc34086dd0d521424986c879110242ec48a88c3111e4c0637e8737102e0bd2973c291125e00d41e1886b10da42ec4488509077e0b547f04287a5ce010497c82871dc624bc12982d1106e3eb47d082cf264211242199257245120de9808f271c7e3c8401b8836a60301049af9340a5f34ccc78052e983c62fea973c291050e4ba49898ee3125e094c98686b31dc600d41e1887512664b147d38e4b0d121c0c34680551dc63e9c99c92f8a58b4b1497382cf26014e260dd8e2ca6ff05f490d52e9925e4ba49bec2d11e014ba61488ee3125e00d41e1886d11224b049748f4e973b459c6fe4287850e3c047718f27006e3c4449782d104a638fc790883780aa03dc21e883705f10a1e1438041173a4cca9bcc11d1de52e760208ee3125e1b4c12982d126824d7c7d68faf1f420b3c99084490ffa10cc5ce9365823a3b4a5cec20d23fa495c11b8b9d0df22f529afc035008203dc1508fd31fd210f4344935d85f2224c9add08304314d2675181bb1de54d0672582a11cb14cce7a782a11ebd4c5e7298e5b1cb21a2460553139e9e3c047af8e432596104a980ce531c963944977c217185e0efa381cfad1f5e3ec436e87029cbb396497787df1cb94be610b8873107200d46ae92ed00f14ba61df92c2850f0a4449782871e9e3c047af841310da224491d83bf1c864b0e16a8f56850f1b4c36b86cd05223b8c497820d04a64b0498692c5059e0a1c980821710da2244852805510ea24cc439883910d62414344803525860bdc03a8fa125f205f497452c3889203dc7d08fad1f5e3e9476986dd0dfa1ff421987db0c9e4b0c067863d03aa2a92852ce4f214a392a986cf111e4e3c8471f80f7006e48ec02a8837912620dc03a817d1cd606ec7555301823a4be671992e71da54bbe72d873d1cb14b1601a8fe91f9a3e9c7298683087a4b12976cfa102fa3b4c974c1bb1d114b9e10b92cb90da224491d52c581ee0bea961c56513524eec92f52c185a224ba889c689007a015c24e911312994af62518346a557247448f90bb119608ac0008462a5471a6c68c529985ba30ca94aca69252750a44f452818f32418a694c697041234a439652758cfa1a943ff891d123e42ec436822b24e7000480747358e6a000c807514d8ed6453246ac68724b22352935c7612431499601b867b1aba4b0c4f4526390ea241c4f4525d89c614ba506ca0d173f14e45cf52578c4a2d94562447188e22852446c6a50d86241c446524b82de00ba922c50927ea31aa91dc0f705ed24d649a886b042d28365068a14a41f1a549075235867a41425c0cb6b170211745af5101884a1d348804bf18522031259dc74b220d2c8e30b91849557174c5f8478581721e12549cab3157e117455549d9807e479a1f6c3ed13b125f6549923512fa2e5a565cb2316e60fac59d4a9395462b2c1f68a92a46b0fcc1fc8b2a96470fcc1fc8b22a45f06749c947d98cee327a378c6f10fb12a6654c8a9a92330a4481487f51b0a2462911c04f1de542a601f90a894f70a44914922284ef196c13b4a6194f61be45305229972a1be45b652238e563a8a906d4510081480e37091eb80ae4546354822b27ea1cda6fbc79322a1113e11a8df6811b49a42a8808d089d47a63448218a16347ac4324c6b8d521ce226ecd7909b9202635a88088a7b00dc29e4a758cf629d25fdcbfb18d534f616a8d3c904b00d441247918faa1e424c4c03713113b8e0258ee28e8b1d1439f874b00e219ca5fecbfd23d12d9e3168b66987f138461f43ad816a0eb25fbc1e117ed372e24b8dca9c5f00e47174ae78a5a2b9a61cc67d26bd1f5e3eb90b092f714c44bd4a5da09e30e452e51f58a0e32b28f5c8eb17d9478e21090d6a36b1ecc6c651af884a08da455d1bb115546a65f6914f28ed464640b8acea313205c53e517f90322d62692c81b17a52fb62698bec981b1cc43bc43d387a630343698d24a26344a49b24c1b88ae11648254237983644c20bac175046e0e0a8bdc0710a9e35e21f0cd1907c12fb629491c897d748bc68c82dd24d524fe49f8bec915706bc20c83d3115524fe40b893f17d5406e2b893dd21692fb649f8bec97cf10a480d8be6a2db147c0384727a1661c9a8aac71b0081454e03880d6a2971d3c88b51438c564912882c5ef22091d062a38741268a4ee289cc43d1f952f5e2a59414979f1204294922886230c440204bcd979e205c40c8bcc979f2f3c40d8bd6a26f1b1c961807aa23b47c42b3511981420b9a457c615115d445e2a091ae9b6303bc6d84bfd841608241354bfb97f6206c40b8bfc8e431204294818723511c3e390870e95c318843e393330fe61fc4385938127cd129624085290949221640d8a2482a3054444241fb92162b820ecc6950991039621281d9259601c407241d9884a07ec07885bb03b13bde7328eed0af63bda885ceef2216372424e8eeca2173bb473281531ded441e545880aa207443c3869128a203) (ReplayFast.packedGroup 6 0x4c0213ccf5925de3d5a065c27901961de424c80bd09c23c447d68faf0dba0ffc2098faf1f52392c07c8162893309e424c852f9362127e0618040893309e405e80cb09323ca479686dd125e09e406180411926127c78091f50e0238fa24fc779125e094c1688c36893309e405e80cb04f21de4061804105423fc407e892f02c60b4416a8f5f2642142421a90de82c74d04a1e8c3a819709e427084f502c63c447d68faf1f4e1a0c0658fab09424a52065c16304f23ebc2708f111f5a1b741ff84131c961a0c01a80cb167a3d3a065c16326ca09e427684f702c613847888fad1f5e1b741ff841309aa392c27a8fa708a61acc2708f111f5a3ebc36e83ff052234e469d892f014a030492b82cf26421ff4065849f0931135622b904a893f1964346828f1f6240b43ef8a2e893308349af860304664112065c055006a080469c8d3b014a3b4c0dd938b1d1236141e38f9f024e4fe44358905103a032c32744139f5a1b7449782d10e023d3a1ffc68326aa104a0b1c27909ea13841ff84990082058c4d8849f1e563c9c39e8e3e893f0a849a08ff50e7a3fa224cc4f509c20a444928ff71e5e3fac250852e87ff09e427a84e1181601044d8816307fe3cb47938e3f0dba1a0407b84991e021aa42848879110242ec48a88c3111e1bec39b881705f1126679684f51e4e1a0427684e1017a1acc79686dd199a010419f892f014a083416793210ffa10d417c888f1122241448a864f0df6140c3ef80711e621a349af82372716113450443ff808213d401a82a126823fa434483ff08032cf47af43ff89ea01041508fe90d1203dc0208035125e0b3c990843526b9058e02089b10a4e24bc0b18f2d06cf0b4436e87011e01058e02089b1125e00d41508d7f1af63fa434482d11ebe142499c88791196118c24c849f0a1221f446080c70082029416a870126421b6c26a8733086a0a3c8e483a911d210041ff816306ce23f2605c0c304f12496148892f124a3cb479386dd0d021bfc494893321762264284923b1e020b4471f4925852224bc01a83c310d621d443690bb12662244284923b262e0a1c17dc2d11ebd0a1e3418c0a84f324bc143827900820bec6498fa91e223eb47d78fab094600d434189e9123e2494465883913123e9c02580df01ea3af403b92f900aa0b447254c939362324c7968f2b1e521b7433b86a3094627a448e90bb120a142497c82d11c7e141c39c4c93806a0a84491cff119263fd217dc92f05f63c447d79365124530be35189e90436125c2508c2f1f61248e7d68683006a3eac06f804b1f4e128441bc92313d10bee020892f13620bec79588371c7e1cf4793804b1d96037a45ac49708f120de7968f2b0cee043406f804b1e4e12844f4891d2176142416892f885f7010449782a11fea0bec72c873d1fd2012c9bc80de8e7b128493242fb8cfa0a8408680df008e012c7518fe9094238bc4f44279850e24bc148873d05f620dc7fd8ff31e5e104c07e8278906f0a4441b88b526fa0a4472e8ff11fea128c33e9263104939761488683082621d448382d11eba3d6c25189e885f70a1c148873d00d60bec112826e8e7b3c447d68faf1f561a0c39e84130fbe21d47d8890713d2125c2508c2fa3ee3e9a17dc291050e1dd417d88b51fee396c797882500aa03dc01a88731dea20e408e8077092e128405f81bb0ada3fac9729240916b22d47968e591fea48ec6178824916b39747958e3f0cee1a8c45a923a9cbb1a0c209887510da241c448923b1cae39744f48497094247dc72942fb925e4ccc1488287218e0bec7fa867d0d46209443a890713d2086c24b84a11ffa47dc7f450c7a6fa24ba17dc291125e104c4368891077e4b049614287925e0a1c17d90c700824b9c7d48fad1f5e1b748fa87011c954b9e14382fb218e010402b89b10a1221fc41c92e705421b7479491f5272e38fa973cff11e5a03f401a8077258b125c24e8afb1fd1431e02b877905224b147d48f111f5a3ebc01a84130d061cf443988750fbe43b441c89331f622624605868d1f4e012c57d90c7092e456403b853917f14b1602b88371ff63fcc79780fd006a104c43990ed1072262403b8feb092e2bea41bc50910f242ec436888f05ee03f479484131fe10bee143806b125e0bec7d48f111a763eb47d78f4f0d6620dc14882d11c964b1429e8fa6906f00d47d4841310e643b441c89891f4e2bec24b82d11c96015407c807685f70a1c49782fb00824be416886b300820cfc035892f258a094c41b52c59af20294347804b15f6431c9af80df206215c409180b127150bee143829125ce4c4c9628ffb1e5e094c17d52c5852202ec12992c4a73703f407b8e54a58b0a1c3bc892f186e4b1417d8afb1fe2396481880fd187530de71f8f211e5203e421e8c3714050bee4978035258a1a0c2098afb10e6125c41c8d5d1c9e395421e80fd05f54cce1688f60a5cf0a1c3bc892f01760b447ad80fd144d26c67fd82a11e5d0a1e1438ee3125e4b9c9998f111f4e3ebc9cd8e4b07c621e49b280df008e26c4744539ba6663eb47d793978dba010449787018d520b54284870126414e4e2819244a71706f40db8602a6bf08348278d84a6673b8c999892f26be39647fd8f2d1fd200d4690535f80820a847978e3f0dba1aa428480f7110242ec461888f0e6e0be43fc8eab023a495c5795333925e))) (q (ReplayFast.packedGroup 6 0x3ebc36e8f11029e392c8fa8f4f02c609547d541639f5a3ebc34186a3074e3e9c0b1891f043627a47d8849723ed058e7d6868310da245425487030072207c744414f807e1a0c08388c11f4e4cfc37d8fab092e24ec4f487df123e3ec4436881f095200e474440d1819600046fa803f1f5a3ebc36e8f110232053c0688e4b02c61dd47d5827900be3d3c65692750a06125c2b342798d064a9c2098fa7092e498c10b41639dc609547d38d7f1e9d053e34184e109ea1bfc9038fa681a3032c0008df500b6046401f8fad1f5e3c4434186dd254e3e9c10b88751266241c38186fd0fb6034424c8497098227a47d540d18002032c6fa803f0232016c49792a71f4e114c7888fad0d063ebc36e877505a213043468f4f23fe161c0a7877f0f550006065892f04fe35e43bc800101a209e44d88163199a3ca4143943d1c7e03ec28380bd1439058e13c89b1125e032c13f8779000203446bc82a11afa3fc41438215017a058a143c291007e083402d8623208a0b5499087fd180a40b490b4279893e000210acff101f63962068c899093d0006065892f00020a4461d8899022a3aac1508ef2800309fc3bc80cb125e01040008f2d1bae02ec01f8f2f0dba3ca43808e3f01f6141c8fa8a15143a3c04271903100be4744793400184fe1de4068827900023fcc72d8215022a3bd210ac0fb144d000613f80d1008202ec13c83cb00023fc47af8e590d5203ec59840018dba1a0c2978215267e39741ff84a9000200e449682f71126223c85c8905129a1ce42838e42842b1b7414382151eb247d4729452f8d063d6c72a86a900b20ffc10b8fe5267e14ba1e5c279007e01043bc8d79125e0294106805f005e15ac7f88e5901f6141c50e8283059e09441e590251fbe11244be456b8ad64cfc4928683059e35ec2548001000600e44948921125a0bdc128888f188a393a496c0fb271238ca494cfdd1cae3a8421a80fb0376364a492c6831fde24841288fce8ad7095434182cf1af6324a13cc03f0ef224bc08382791ff63fcc1688f6111823fac99f8ff70ad61bee083803f0df52306271925d142a125c29d91ff013a2f2213cc03f125e35e40838779258209e499f88c11fea3d7c93a84970df5230634186dd267e397402d8107014a08341ff84a9000200e429782d5118203cc28187391272241485c888f129a0efc7ab48c181e204a48378e731d4215ae24b92748a5f3fbc64f8f5a84f309e47f4821710da22441df84d585aa3f7a13cc2d504f10856341821709c623047ad40d184fe032c7048e0d1c1e08546db80fb0a0e0bdc449888f210620f425480010006034210ac0cb1c1a383c10a92c11bc10e9e24d925c842b1a0c35483ff042909fe13f852f04fe13dc27680cb125e2494148833f074e3cb46eb84d50ad609541678f2b0fff4c8435187fd15b115ae66680a505d60f046c2938b1d55135649780a5052233347968119007e13dc16a82d1264224a478087fd086a15ac3548ad91e550e9e19f829109ee13b427a892f014a08341508d7d1c1a3fa401f8119007a1a241d384d50f5a095402f82cf0eea411499084030ffa10d46c287d3172e094422447ada6822cf497c43a7925e029414882a11afa046401f84f51fd213dc270820d00b60b54168932125f21ff421a89290ad63fd43d6849723fe0e9c13647ad8d1200f423194290ffd0e9e0c6818b074e266c91c456b85aa016c08c803f041a13048ff8269013a1eb42b5899b172e411498292169253016c2a1855301e6462c8ff4925893e09fa143c287125224b485d9083042e12a47ac8001129909fe065892f04fe3fec79789b11c1e00fc08c89251cb628bc3ba8ff71c3a3d849b7887910da267a70ec05f254e3fac10b886d11220efc1678fe0924b032c13f8e0f023224bc01f89b11e5e0b447b08e1d0932125c26084b91fee3fac49287fe9c3b032c13f8e0f13623cbc3ba8a2f9dc63fac1348217145e3f5213fc0cb04fe047408c8dc884ff032c497827f1877010406f803f1133375c1508e0c84ff032c148827f1e5a375c44c8e3f18763cac33b89211e4209444a28f00987709547809409087a09a4790489984fe3cb436e8291125e1c061688f010d520b5479287fd077e1cdc461889884ff0a44065892f04fe1c043ba8e1d187639647af8ff507c638e461c88791de63ff424b886d037647dc9ba83c29877397434183ff133f085c2548039181630ec25c92410ada267c0dd904c9cbb1a8c3548f5c9c3b24bc14887011c3a38347fa867d124209447e94e2f831a3bca490c6a3087a248270ec0bf05221a0c1678d7b042e12a401c8c3b1816017c9534d93889a280a6bdc86d07fe224435183bf1fb9302e6df81bb1b911c067718701181635ec72c8fe91aff0f8c86e82169af71aa4771868307fe324e10b84a918774dd461bc1bb1dd9302e6f08f59042e21b444882f5087a09a47aa47019dc60954703821710da22441df82cf1c0909fe148892f0e024b047af82d51fbe1ff41df8893111e420c85c8905129a09fc9394a2f90da10f470e4701925e032c05f82910dba1a0c16882d504f2116c38086a907fe12a4000930d129909e63418278924b4b8c10b48c18d520ffa380cf591bc212e437dcd9323fd126602d84139df6025a13cc2790d520ffc10b84a91fb200041df90ad12990ffe36e886b10ea21b448289331122) (q (ReplayFast.packedGroup 6 0xe9c0b5808f000224348158615041229ec65c87ef16ca4c9c3f9869b0bfa459c02480b7069e2bb48918f030696078c84d893312fa140435886af1f4a18f44f38957084d29ee5768fad1f5e23043fc8a7b063e3eaa53dc7f91f5a3ebc36e8261049237d48f58f4e874f081c0b58543074e4c9c05e83a1138f289c214845103c227f21d3c5430742269447f8542863f1a8c56c420782d6023c00083a71f563eb4103831f0fde0d2c499c7ef0d362bb404e82091f4227245c98a79173a0e2c58d83451265267e1a58fa0863f2f4460186f910a5081e7d68faf0a8619dc1038b65036209741228df51e9e3b0461741b195de11442248a2703e207841f38bd117f22d4429c8a79158e18240d8918c840f3ebc35186770dba2694835940f08123ec458d83451f3e081c4e391c7063e2d422a1d1cb264e111e5c98bf91036300a1d3c08f000209247a782611bea097c7d0844715da18640b58fad1f5e1b748f587f911821fbc3f987c90f960e9c7d380370a1221e44258345069e150a442c2ab1589111e047816b0002111c7d7485f92ae0e0a223c25f04c209246fa8f4f1f42217c7d4888515de11440dd81f1088e3a22442cfad0dba217c7d491f51c9601248e587f924062e4c7b590e702124f0242fcfad0dba217c57793930ad1217e02491cb0ff2480c5c98f6b21ce04749e04587979a22122a1ce8926fe3e7a0b5c77902d6150c0008779011e3eb442f855b03f2427c2288fa70692161c744485f8002023c7d787790eea217c2a14915868a3e7a42fcfad0dba097c36b826104922bbc6fa8f4f272615922a1c7750ef2023c7d68faf0dba000448a85550a8601c43488faf04121b341308249239a37d47a789a900ae217a48ac001011e24522c3c68100760d2c19e8fb10b0e3e7a48ac779133e156c04e911b0eea3eb413082491bea3ebc7a786a900ae427c7d3868100924f047b59203045621e448a8a53204e0a442974a53902e2d8c502807314a9267e3ba86911f5a0824366899f264e2e74517cc431385267e1308df504923d3c02b8faf0dba26a442fc7f922a11b0688b85a51a55023e047885f0d820e844cf4a1581e6018c86449b183ee4aca360c85f011e26c422881f903c2112457784290d824c9c51389fd97f2066456349b190be023c4cfc0bd1293030c0208a2712870bc45c9485f8ef2023c0b5c54300e200043ba86910d7e15642a985550c46082427a84ed04be09843668b9d02d6114442f86351eee202c2d6938a90bf11440f08cd508521c0c42f8bff03322b3242fc85f050e2b0c5d7897b17b9217e0cc8815159d05ae10486910d9a2e744d4885f1eee202c9ca85a70b7616b42db87b3225205ac81e8e67035206940dc8cdc927702ec02049338f7648042dc8c668b23289c5e88bdf158e16445a8492d87422bba494c421247d249635e9270918327f45c9489992262d7a442cb7116e620545b5485f95be2e744d445c78b8e418a42ecf631eb215ec73948518b4a1492381d0ef14550a1e1438a7c89571714255456b901616dc16a852481bf10d489c408f811e15ac08c8d79022a037c3ba80010412097403f8aef21ce02ec80e8b6d172a4b54020456b811e15ac00046c1882226922b5c2470ad514be88c80c484f34564826935104f1037e04782610001023e00080df011e1b04139852f0d8209cc1d086c104e61c0c110834b069242243ffcef11b923bcc4a18eec8e071b0413980bb0eea082408e8109036e07dc0dd81bd1af22fec110834b0b8e42245c98be707960b9c4df92168d8309145778775048a1bfc08486c08e0308d487b46c1972610d421e8fcb059e0342047c0df00021a44104825f0492023c360870119721fbc31287f30f8e0d3c8918cb103ee472a380c0bb00821c04381812303ea06ec3ff843d14a648a453d817d1c191ffe7ea8fd31eaa393c7e787ad8dba47d2381c0bb0082047422890e724523bca380c1090dff114437dd0e717251b063bc917b0ac21b3408e810d08a2439c5ce917b13523ddc40585bb0b6e1ecc034850f0f562c9c5cc40df81be15ac000406380c603ca2c3c57b0fbe25222b5c049278209fc173452f86961fba254c7871015126607e8eee8827073c0ff43ff90be48ca1e5cd871ade15ec63b427f8092028413f43a784121154934909e84fb425c13e4287a5a629da13fc21d018909e60dd8974847742bc284421b81ee37220b1c8851455053e11d924a81bf000402493c104120924122877501be053c068843d05d2087402080c5004a13745c98aed02c641bc20884c920c647e44d2416399f6001c72a80311f01053e05080c50522053c6ff8fd11faa3f3c7e984a301fa19dc4f4885d05ed053e21e877517260b6c22440df84921dd412280492782087406280a1014e034421e905f15da2e4a068cdff1c9e3f4c0188f7881970a847fa4001925e032c0008fad1f5e37d436e80d10522037c0a787791f52058c725943d0a0e47d497c8251059e3e84224932108662de20b1cfad1f5e3c4434186dd125e0b5416893211e9e1ff43548737127220a485c885121c209a43608faa829f0a4406f8fad1f5e3c44341892f09ea3e9c01e814f0f5a095416787ff1f55053e788803d1f5a1a0c36e892f05a20b547a793210d521ff439b935b1271037e01f892f01be045476940d18002032c6fa804101a21de47d480c31f5a) (ReplayFast.packedGroup 6 0xa5c1dc46b781be0a0e170932882d70b7c123889082bb0d3c65840df8fde4c9c258861b1972472c06f81f7069e448a06fc61b04121fbc34d9327096218943f987c90cba27245ce86b501be472c3758049013a2d9465c827f05c60d2c139815d20560d141a78097224605d447a415d8c3608243f7869b264e12c431287f30f9219744e48b9d0d6e1ad43ac80df23961bac04e85f30bf22d9465c873104e609e490f834f043a05ac89180410ba613140f185bd0a4e0574141843d1fa60a5c7bc428396da280c5958aa305062de206fc7ef0d36082435c824505ba2e7406f899a84ff01248e5809d05be09fc81591ff069609ca375c62516ca221232ec69b041227242f8461b8c4a2d944978ac5017e0a4416982d7014a0b6410684b1264e32e4375865d15ca1ed4056826d074225f47928f571fba3f7c7288fd9007a186a375c62516ca24bc56287f30dd60b5c25893270fde32e498f80c3052224bc16982d705b2472c3ff921f11fe09b4851834d225e2c6c9ba81e316be3c947ab8fdd1fbe394430dc6830c36403a47fc6ad0eba40ec81147ffa09a45642e681bb12ea3b8c957826e8dff18945b2892f01762b12258c6250fe61f243f784b10dbf082495144b18e9e01c43a486250fe61bac3f7892f041a4ee2142c565092e02540ff8eab1de249d475c4283833a4e1a0b5c7ef0d36082431287f30f9208748fe91d5173a17c49b54031806205ac05e8a53050a0a0c4a4428591fe294a0b5ca7b006205ac000428383f233d20b5c6df11fe0a0c0b581f7233646ac83181190dfe09143ff416b8506082447f86190c6a1d6c3ab875100e2088470f90f70aea05ac66391aa850723fc49786ef127a24bc05286ef041a23fc57686190dbe18d451382d305ae0b643ad8757050609bc038828f007e0a445988497010e174c017863f147212c440189e7050a2c6c5b581d516bd2dae7928fdd24ea3d5a5afc435285e2a8a598c56720de3fbc7ad8e551fb60efc856936e91ff2cc422346df8c6a1ab436f82090d22097c36c88ff0c32175c9c8807121ee1d4470f857502d523fe47f84468dbf1ab4497820d0dde2cc422382d705b21d6c61986d50dbe24f6052893d0176169c313828e8dbf0f0c2b38a2723561b7c1f281bb008209a40f44b3188224c6256cc75b0ad129ee0188a53934a24ce57688c083b7226422e8dcc81a346ec82c40ada376076a018c0010e9a00c400080d10186010498c82d7015a110491140ad8062030c020800101a23c6c05e8703130602b43be84f526320b5c49984ed018211440db81bb08a207c417082d70816154c104874f00e21d2478d86231122294c1108beb0962025c2ec857500ba414a529c6231776163c5f58789197902b63b2825f04c202b42244983925e0b5c98c46df842a0a8479480fb1c7d034631189a90aaa446c8159287013a1df468e91591fc61b7c26b84d90d7e26a448680c30376260c104869104be09843398a5314f60b840684a7b81be28145bd8a5516c625ec5524a5385ae420419a907a9307010449782d705b24c8421a8a0507ca19be1349226897f06f40b5403180021d34018416382c628120b5d3cf271500c6018892d000205ac018866f0efa2bb43a785650f2201c41cd874915a61c0c10480492892224412e84b1010e025425f8451089241140de8221043a2fac02080c50aea0094053817720a624ce6c082971a2522463f6824505c6110410d47ed982e11223c8c2e126351ac640a8bd48cdf2bb43b2826104be2bbc2248703015b0b841f2403182d626a430c911b041200043378049015a1e443be854b00e209fc358825d048a0b8c3f686430b4a16a40188069246d1fb64d481e319411ac64d4911b013a1864893866f015a1e443f686b104e51fb6123823105ba037c5cc8b2d17362c2452983f71c091e464d4911b0eca098412f827f01a102b64d48619224e19bc04e911b041206a4056877d0a9601c435887490f22088491a4791841209cc16e83cf0442413a018c13518163b0c77980311c651ac610e91d4815b06a44d48619223618c410486ad0eca1a44130825f0c7e0e9c82785a1015a034606883e5087a2812337c9a922365122141c92f05b20a0c0208c3b01ee4d0471f4499893237220b5c00102d60e8433746af814a4cec05d94048cdf00040b5892f05ae11221f2d39b1c1203ec6db421b843638ca1e1d04d066f06ec305416b8e9a023c30c9127013a446c318892f014a1bbc0b5833723ee0f943be854b0dda0b4c137803f23fe4754148834d05ae0a0c9ba927707864e2c4c182f51126420c85c87911e0238fc9b78f2a878733346bb8cef18a60f0c30dc6a50c350f9630c86310dde08343b286d307ca45648d587ab036e1e24301874f01610cde047816b0c32449c04e911b0c6224bc05283370efa152c37682d304de00fc8ff809723aa007c148866f00ba107c1cb92410d621e4443688910d5e180c9c581a303521fb2357c2910d5e0d640dd905903fa1fb6213898305e91e4610b87ed1fd11ac67808e3f1e5638e479846af878e1e3c19d466f9aee33bc6298e391b0d0cde30c80a50dde0834356876504d21b4c12991ab0c7e06ec2d285a70b520e9c339879106b20cdc16c828f00d24b3a1d3c66f1a3105ae30c9127013a446c0b58207a15209d20b5c76522b246ac0dd9226811f1d344d44001840e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cd46e4867d04d23bc25cbc0c5007e2dce1d0826a96d70bf417380a113520bf400087170e0a1c64388929b003247f401f826f16931b3446842fd860a0c1c18182fd05922d245afd19d088d2d261838b318606472a57cc5af03292bce4da8fee95ab13e443dd05f10f618944ecc5fd15a90bf618382fc90f71ca4373905e85fb0c0c8e58447221e16dc2d387c7071a18d417e800115ca2bcc27c85690ada189443d89d909952bce1c6863505fa00043e3910f0b4e16dc3db852315ca2bb4262862515e6404c9c586e709e2137a579c00105fa2b9488785bb0b4e1f1c1c686350c4a1fc43498af309c21c2c06090d9264606e40c880971dea3ae47558eef1b92444c7764af3a0de3bba576c267098e4e3a572c5e709fa012c74d80c495831ca431281b7216529ee6668d3905260c32529d17d221d271ea0f80f2933702dc0a192388e3f1c7c881473585ea224c4479083212e1cd24c1cfaf1ed6392c9858fa8916f22dc22849498882086a0cbcf111bea3e9c1f28196913f37d47258fa7113e3eaa1f2cfa709423eaa1dcc3e5077237d249fc5bb285924f672c82971c8924ce86f850888d311a483a492f9eee202a489c0731b910ee61dc8fa88437086c769479589421e54534490d8cee251202ec05d207123fe1b08d568a8733046af40ad984e30949c54001815a0c0c000854291eb3de47e9829b1e41226616080a508120a3a43dc2fd23fa006424486cf0daa472c11b875b21ee0b246b6880b23e24c3c062418b831607023ffc7ff10f50a161428898915f3cbc14d8f86912343d471f48858ffe3f9c43dc4a31c0d1ffe24d849d1c151abe3578ff48e87375c706829b1bd506c60d88ff08dff2b9468846eba3f2487a36fcf7d1e4a0a6c7ef46b78376488a000c307000105ae0b58f5e8d5f3cac14d8f82850b244c14288171765164671f829b1c89076e0ed845d127d12c69418d85101d0e9e3fe915084ff3d6c6f080f91c8509e66b9938b1ddd0856793829b1efd06c67c0829b1e5105ae780803185363d22000c001006202b410a83a70c2e1fcc3e385fd1a7634e465c87ef1f5a05ac2588fab0cee09e405e890d0186495c497869b23e62bb435c827f036109e62588fab0c2e1fbc65c86af04f207dc1a781c084f312c47d58fad0cee185c3f987c70f9a17f465c8d391a7609e424b928f0bae4e440f18ec912fa1ae47d28f4f05ae0b842c88f6a84f309e43f784b11f561abc34d86170fe605ac4e494328d5f24bc78886ff05b20b4c35b8e4b1e9e125c61c44b18c2e1fcc3e38d3b1a7232e482487ef0d5a1d749c89022874f085405680310002185c3f9816b074e1df42aa816b0c2e1fcc1d38fab2236457c3e487ef0dbe1ada1d3c7c915ca0e9c2f842798ace41bc7d44215842a02b401880010d5e1bac7d58743096209e23efc2d7046d12c68158fad20d63ec434d867702d60d3c78188af1cce341c2588c3284f33eb4375874320d63ec469c8d3b02d618643ef807104f21e448d585d70ffd09e634d87cf21ee1eac35c834b04f209ca3ffc69b0786159c7338d0702320d2c60b8c328fbf012434d86190a9a4e441e187ab043a1f3c8f347438c3234e469d892f0dde02943ef89b10e851f7e49786ef1e221bac7d582d31e9e24f435b82d9092e30e472546eb8c3234e469d816b0d5a1bac34886d90bae40ac9c8807121ee1e460db9049097d1bae30c8d391a7605ac49786ef014a1d6c49e82d700e208dc32d86eb0e87030c060828f035242f43e984028dd718643758fa90c7e174c83746eb80e249a42b346af815a0854499465d836e415210ac0ad0c3208543be85550ab615840188fab1f5a000435b909f1f4e19743578fb11a7234ec37546af8fbe1abc57c8bd28dd7012436f821d0f12479a35bc09d1f5a19dc4978f1105a60b641e192411e9e392c7d386a500b230e401e822b094221e46fa886d23aa0a4480746af8fbe2eda32ed09f1a010856000874d015a0004018876522b23ea488d86192356449c0fc858f1f5a085412f824904c2426c7a78df51f4e015c07c89891c96232417090bb21c2089a10ac92f05b206ec7258215244d163e5798a0489630b7417081b0850b244c5d841b19c9625147a740ad806200040568543050a12c431287f30fde05749938b650696271c0d844b1850a150c7d6816b134a1d5c208875b0ea230cc34d906b1f610a164c1854281bf21ec811858e815b00c47d68001015a0a147d5877d130612c47a780df15de4f1c2ac825d213e37d430dc9171f4d037e0568285130612c47a78fad1f5619dc3be80df1ed6186c27a8fa7122e37d412e8449128a0b84725461b8e9e159424b87910b233afc72540df81be02b2258c247048a1fb2142c0ad0e9e01c43a6874902d61b4c3b28b9d1f520a1412f826115de11246fa870305c20ee607c8e4a850b1d947d4816b0e9e01c43a486d3173a02b43a1874d125e0b5c16c86af0892392c381821584d203e46fa40ad8e9e01c43a6874902d626a465c87ef16ca18945ce8ae50d361df449786ff05ae0b4c16c80a5158a09bc14880bf018602b4142416b8412083449740df85ae4c6a018c00100621fbc99386250fe61f24258861b0cba037c0ae839b16362bb451384290d3608243df8b65110a05ac35b82e311220f9c207825d08a227245ce8759043a01044fe8a270ad2164410a8ac11692) (ReplayFast.packedGroup 6 0x438b871900821d8c53d896d0e921d3c38886e322ce189404442ad822a3642044c03f2026479c51c808881bb000406e86e9055a22643db84090f7a2b8e1d08ae28f7b104480847b7855a03745b58b5f05aa0ab45b5800101ba111c60d820d221e1c7c3d987b720421ef25b9c68b125d2dae0008b6b0002037415680a525062c6244cc2ad0002037437482a9113203741568307057a2d7a3ded0990dd21ef25a4c0fb1c650ab600080dd055a2e5a3dec7290dff1a4c87e42ad8dfe0c1c5a4877b0232000406e86ff0f7a0c1c5a4877b0ab209cc37482ad0d2e1cb484c811d069244b25a4c6ff060e1dec00080dd0dd21ef41568697173a2d243968553251a09745b94b4981ba2d240004b9d9352037400087bd16931c5ca24496f96de2f5440c8bca8f7b1bfc00087bd060e13e43bd48cd803a47023dec7bd060e1bfc13683a113511ef618386ff0ef6000406e826f023209bc38c89f08dff037400086ff0f7a23345a491cb04be25ba5cbd09928a6472a5a4c0010e2e4264a2989a8919b037400086ff267a1dac6bc86e90d160ab4396933d041a2d22236c46d14091bfe00080dd119a1bfc5cb895d04d211225cbc26711992dce2249405002a00745ce845096d70abc06e43c187820baa4f8c0a52269233637f8b730f7b0c0c37fc0010d1603748e586cd041a26a40008a2f0dd22342236ca2d103228920c5c2b7014247ba06ec6ff119a1ef406e4111822a34ba06ec9f1119a062c23680dd0dfe000434b820905ce111c08781110f8e443c6bc85b70f661edc894825d01261e6481086e7268e439c5bc8b6d16c230fc5c149f1919a1bfc3de88cd031611b402180dd0dfe00041738447221e1ecc3db8209056e028406284f91af24082466c18b08da037437f800123962694173805b00861a5c10482b7020e028412e80c5089213e4385840f1af22344079848f21e511b637f88cd0f7a11b437f88cd01ba111c3e38625180d233623680dd0dfe228694691ca88db1bfc0c5846d1c42062c37f80dd08da233400082e7088e1f1c12f88a120d204344f848cd83161bfc06e91cb08da233417349f1a21e1ecc2db85a70f8e08246bc84c720424a02236c9f10dfe1ef4000818b056e01244f880dd0dfe0b9c22380a1221e2b9406286250b4e16dc27c84c708d927c606e86ff03160b9c12f91cb089211440e78429144e000402482b7014227f4062452f9a7634e486c40dd81ba14bc37f87bc8a5f1bfc29782e713e204343bd49f18dfe037429782e7031623360848e1a8a5f1bfc000818b00920adc466877b09f214ba466c0dd0dfe00040c583a108a20adc02482090d9a09843b58d790f0a1c0c17380a1018a06dc0dd870709e241842ba945328aa43640568d7501fa34ea3c2c6970412044e38288d081bb062c104811300021a5c5d8917b172e1fe437f810d0212041c4f880a10ef6097c36b892f0e0e427c5b590e701ea037428787851cce0be444988cd22152dae5b58f4e97632e5c08986ff0002062c34b820900920adc4a480a12776031438384f9125e1dea5cbc6ff05cd044e37f818b05ce2e5c06bc001135228bc382871701ba082404f821f203a035c08949f18e0a1a5c104810d13e12e5e000818b13521bfc4a482e693e32d243bd4949809251d237fc3050dfd1cd628e8bbd091e49c237fc3070002062c159820900921cd405080c509f235e437f47358002062c02483070566082460d86ff8606317c8e58447071a2b843e386fb8c4a479a28ac0bb0e550bf608c877a8317062c17e82e7021202ec6c880408933189451c917881af189407180d70dfe28e20c5c73505fa1ef40c541d1929209aa0c5c4990e6a0e3431a82fd00020b9c22380a1233a1f1c88785b703161c2c38e90d921e64c8c0e880f283171cd424c8447221e16dc3e3919d05fa0b9c050851504da09bc618803f018a189414887f10df603cc0c585ff036e4d1c24b8ef11dea27c4755418b84de09b45cb858b03152e5e209912e8df707440e7912e8a2b1cd424c8447221e1edc8ce82fd05ce00049c7851504d2025420986fa8a2b000439a8499088e1f1c17e82e7071a18d43fc8b970ad214549c58ef51d723b0c9018dc8972f443c3db938f0b6e169c3e384c70f32179a24cc2fd0e6a1ef424c4925a25224925b5cf6b1f5e480c6fa47bd88220b9224cc73505fa000417382e50f7a2dac38b84f902c61dec134849896d7000417e87350f7a0b9421282e701422dac134803f18621dec0798547074a025a5b5c00116d6058c137876b09330e9424c492fa25224ba24cc41309323b4a5b5c719221e00648fe917c8f7b0b9421282e701424a0c494826b04da00fc61886cd0dae1b4c3b5929b01e6025c6bc8b6b09fa4bac3388c510f792dae050803f25364cfc0628c510e12497c33887bd8f564cc239acb6b05fa0b942078735000226943de872300822e5c2208d90972f289c21489fd08a11ef65b583a10e6a26945b582fd05ca103c17380a107360004135826d08a200fc618868b229a07c406280f30c4a35e404b870d0d9e130c92385f70bfa1fc43de802ba2ea05dc01588d096d7472c39ac2fd00020b945b587350e3613e402092e11b221104135803f18622e7239ac2fd05ce02845b58b9705221cd4172844104d609b401f8c310dae2e760f880968e6b10a42288ed31dea3ae47558ec30476)) (q (ReplayFast.packedGroup 6 0xac12a82530492093c044800108920b74167841102461dac36b83b90e061c5c38c804103222a1a0cbc3af1be906465078535142d048e015824f1836095400086b30112082c4d28a27077213e443d905f0e1a4ee4836409389f215b2044c3050056082c000819118f6022409182530ef615642af81970126047490782b505ee426411992830b0e0a14776850f03b50ad60c880890056048c129877b0abe1564000920f023a024c0cb854f18f6082c3888a53081242640588235059e0f842ba879d1dda0bf444a82b4881300ac0c880890246094c3bd811d032e0bde02082451b210ad610586251402251c11a9166832f0644044802b0246094c3bd855f0ab2094412280f500020a44157920f0356065a091c089032200ac17b8001032231ec04482b5024609d43bd85590abe047422880f50d2e4d4c44f90e705f2224c4478829120a10244d4872d0ff21b6c2208ef51c663bc439e8dc888833fac9b38fe6881300ac10580010e0a294c11a8d2927720bf47f68feb07be3f9a091c2b50112064463d802b0416000435982490d161dac0918aef08120f2437488d10e59102634587070e2e24bc4d443c9808225b40008a7b0d1600ac359820b079226a439690f70dce4e2a1e4c02b0416044c00043af9bd60a4c6eb439b9e4e10247d342fd94722d8a15ac089032200ac15a82f784aa0bf215ac19100021c2438a8719011231ec015820b056e09d449789a90e360a4407a844908a20b3c15b88b7023a1b5c57d81ab05ee42944c180551be906ae449888f2106425c0d582171fd6394c87a8f7e83573cbc4488f06811300040c88761005602241288123048a1ae43718c7b0e9e1d3416981ab03ea26a20cbc2f71c9637d402a819684ff00dc53a41ab8056082c00087110e2e1c648b09167008215d44b684be8113064401582dd0892023c01582d3032200043af8c7b0356022413a41ab8322000401586b918f61b8c44c4191832209fc15a838d183618d4015820b00021f1c887919d0e3e169c2db86bb0f6601048108233059e0e6c129824504a206ac34a8693099641b4292856305062a1a1cdc001005609fc15a910f0d76082c60d87b320421c7c3e39395233a0e3431a823308360e6c0d5c7290dce06aa1cdc6970d264cc215ac2b5088e00ac16e92c686731ae4105875b25310ad613f87c700561ae400086e30c6a082c119875b05ba01c4619871d093109fe04991ca835707448bc40dd884e0ba2049c02b258e024c57782510882048a049c11d281900ae06e802b0e9a024a088c7170df5024e0888093088d06460008095817a1452049c0dd01260b3400080dd0056024c0d582b50f8e18d4371809504ce045c01f8ae5059620342d385bb0b5a16dc26286250fe2479c34984f121b24c8c9c581b90322025a04ac00101ba00ac04981ab056a0b043e386e306722b943ad875705960ebc513880d0b4e16dc57684cd04e218943f88693068248641e4827f1666025456b4339860a024a0d5c11f09f22b6204ac4c90ffe2ed2049c02b01ba1d5c049802b0c6a1f1c00087230082037437183af0e3a06ac3ad8071041a1f7a049c09300020374371802b0f8e0ebc31a875b012a09bc19c82e10142016c40693590c4a02a46484339800209bc259839b022200ac1718339144d12ce15789f086731094259858b03fd025606e802b0eb6024c00086e302221f1c1d7839b0c6a1a2c8668291055e025417080a1101a16ec2d6932301e612fc80b409585c6109419c8a27077202540ff84b39dde2d24769433995f641bc7ad8fe51e52395449a8f808127000406e86e300561f1c1d7839b0eb60ce41378093022a0a0c777433981ba0ce400043af8412511c31087f113924ee21cdc00109f200ac06e8ad90002037437184f9288e0464137833981764332141cba5175a2f242948bda83a318940d28602835729ec278938b1b2104460158411265100ae01581ab23960a0c06e402b8356472c29781d100560974224840f08a2000434b80dd056e044490c8a27239610a44fe402b8356472c29783af03a214bc0d589a52396000406e86e30d161ab4134839b0eba4e3c2248095010e130c25984c1081e0ce428f85f720da202401541d18a5e06ac06e80011142292437186ad0eba4e3c81b9219056e472c13581d1144e15fc952908508824c920e8c1d1055e0b8a297c1ab16610ab67f78e0909423f9213fc4e109fa13e47f28e0915e609fa0d5c001055a06ac06e875f0ec60adc1d742ad8356000406e87630742112417081ab000203743b187bd055a0e8422487610dc62a0408884510ebe1c0c5f584050aea1a5c39681bb036e515486c86a70a5d2a0600081ab01ba1d8c3de8697055a044410486e30e2e47f43a488d08f7b000406e87630ebe0ebc0d542ad800203743b1875f251a06ae0d582ad00020284083803f253626a2156c7bd01ba1d3c0388749055a023a51cc96f08ba40d45c048998d2e082446847bd800203743b1875f04dd06ae4d481ab000203743b083390e920ab63c280008357000406e876106720ab44d4416d82da06aa3dbc1a3150110261498f7e8673115c22c916c855b000438880dd0ebe1d8c3a482ad041a0b5c68c8711041a459c38c871704de27c403f820d213245e40d4833907990ab606e80010ebe1d8c137808980021c6402087630e2e022415680188113) (q (ReplayFast.packedGroup 6 0x41e4a2543bba8c60eea297cc7d0b0e282a1fdcbad0a6e2f221ddc14f28450c561d08cb506290db69348096862b0c541b4c1f926d10c5618a8d89062a20241d08ae302b20da45128b1717fe29dc6008ac325421ec43e083fb0f3a2d2c0ce921d00021f94430886310d222cc451895b018620045e58597052208741a8831d07760db437086a9284a1ce21b4cae310121c0c2978369050d14be1d087de862b20241d0800115c61c0c4d28315227642fc0f083e7050e0da458b8be917fe300456187e50fba1f843d8879d1696487443088690d92256c2c08801026a1cc40f4821d121e1dd21b4c1e1085214bc62c81990d6248cc48490770f3a48741b442ff87420bfca054827a83e47fa404c1f126d11ffe8158bb68c5f18bc9178c7c8fdb021c8eb479d87421e723efd13b1349060630681808f7b0da45a547b98916123c2b345818b8a1602358c6b117a51e76202931c8f0b18849f84773a882410c62b41518ba2249c0a893108e5347844c084a48e4714cc5bc4721841e20aa1b4c36916ad14be58e8815163d1086107865f041219c43d5835286d320545ac42f786d20bdca304417882e108216ec52d0a5d0ab616e82ac8e37011495346a78d4e24da287c5290a1d00ae07c802a831704340c541d18aee0742380c67713d11bee27e920e8d77468c43b46a791ca1dca1d6c0b7075913ce27990628c1f1ae43bd46058af63b5a2f2c23504dd164e8ae91af0e9a0c1ca1a442188421ee4118941d2325162e2cc8bde887f0fac21f450f88ba183428745879172315a2bfc41b260915f639088dc89cb134c240852911f62374272453580664dfa242c5c3090914be067944d1082511228ac1871dd1143e24089548987134c2be449980e64e92226d18914fd1106067840908810bce41382f28883210408144098b261ff4a2643ed9a5616948a5406180c2416a11ec60f04790f8637c8aac80471d6497e40138026008ca3c4013a8f22334009802100b603421e4d2cd04310e6e0be8dc685eb196497a42f385ea0bcc586433994120ab615689da85eb181417a42fd94860fe451842f785b24b7217ac5e515090b761f983ec855b0fe44f942859b8e3b5c2508eda847b18445e342018c32078c8dc8640832f2ee45f28531145902265028b630a6e2dba015c055111500060158089058a0002089c783238d035e44282ac80030224015820b00020b7c16d80d7022609541288449007e028406e877b253613e44d493bb018a1c5411b4113805608d404482db05be0b441058001040203740898253048a08f44d493bb102208dc2d385b70d2a1c542658041032e2fcc5b1423d81ba00ac1058001233a1c4438283e08227022401582df05b6080406e80d7046a082c000823d04ea1a2c3b58d79046e044c4d4423d81ba00ac10580010d2e08f44d493bb15bd08f600080dd12920222100c02b01120b6c99440d78056022416d82df0402035c129810d0ef6037206bc02b0112041c071807105b6082c00080d7046e1a5c99a40d780560224083820105be472c11e80d704e908f6015808904020b444d4820b046a038c0388001239645843ce871900821c5c16d82490dae41c41cd83c9085a0bf2100c2db021211320edc0b5208a06ec97b412383520f3a056c575271502260448307011202b401582c7058603765af91ca815b0c0c044408f847a0372044c123011200ac000823103b602b49dd84471352023c3bd928322020a141238251007e13e484c8201008203140128099056b06ec6b842018e2a1c24100428593520e3431a84470ef602240b18001043613e40ff81bd036e42cc0d583a504e908061058701226106ae34b82b70e5902b60ed802b046a08cc09180890416000421480ad048e0944224845105ba0b3c20884051836269401f877b09f206ac020896d14f606f482290b308064cb439641ab89f2306c148871512f21dfc0d584b926a502b60ed802b024602240008201056a1c0c14283b909f2086c1188697048a012415b927d018a1cb401280a7014619a437281bb067602b40e48c8318aa03dc69d42b588224c6a100c0890002289c4d283b9082213e495c856883b700ac11a8089041600040ed824704a2080438887170e320bdc02082b5089228bc8b091670aea00fc4f8896d02210ad638c80410e22082c16e82cf183625b453d9167007e0442100c02b03b608d4044820b000208048e586350f8e00fc15a8c1b071a443c38f87b320421bea15ad1cb0f8e1b8c6e08338840300ac0ed8251048e08d4118812304160004214898f089211441f382dd059e10142078c1b16360804020896d14f630145638b510f8a067490e886111660edc18e83530d264ee43858ac08403306c148901f0efe1e742f381ab83560bd47d78fab1e223e9c7b586a3040219f422986e1238d076e015823502460224105800103b61c4438282b505ee0f8651788d085ef1d3460d8a52856b1c6438b823523fa1e14142c3a104e9076e044802b041600040ed91cb144e0ee427c85690eb6306c38f887a83b7048c0448001144e0ee41d084f904ea1fb415b887a832f065c7b884a1073506462388a2282470224015820b0002093c12a812303221d7c3b58c1b0772058c529846c8323048c0158255049e022410580010322306c8e58a27088e0ee438f8ad48323048c01580010d161b8c19c91ca8247) (ReplayFast.packedGroup 6 0xa8c5614bbd9fbe3df414b8fa497771a5c4114bb39d42382c0be8fd089b3198426c893697631af43394bad8d9a4daa5d2c67b09361a8ca154b9f8d2e08240db81bd2166511c393892d21b12e7633d84a11d792b8e95a89a8928f13e47f142a9813a00a48e5426b85d60bb44a382a8808309ac020429185222b8a56ac29115a92a461488a90972f0a4469648238522208a13bc29104ed133e14884ce8c3b187402040c3818601025c0c2912411105e148841696e70a448b941db83b601021c0c29107010446148811093e30a444f844b1852212c25b5c29124d529de1488a768e1f1c3c020472785221c9a38fc71f00812bae1488aea958b0a445624b618522311a4a3c291128d2c661488b1883d307a4020497992f20102201c291080508be148822e96bf0a4490c4971852225c25a9c2911dfd0cae148832a96930a4475a4b3785222fda599d37b00812cc61488d8486030c0402040198522006258fc291238907f60fe8040882b105402046138c26010258bcee700812c4e8518040961b0a449544afb85224c52579c291242d22fe45f804092a325440204aed9f720102480c90100812ba61488d3c92130a448ea45dd85221772470c29121011f0614889088e1b1c3402042b7856e0102159c2b300810aae155804085630ac402042af855e010205fc0bf00810aa615480408e131c24020472b85221caa396c2910e590a3e148828e8e2b1c5402047b58f8201023d1c7b50f46334246ec4d10bfa455a462caed17f2289c30c81f7256634248cd854d0c8a149c92088c117a22ed45f78bdf15d202ea294c7c50c5d02ee22e8eed0a4e070409a80bb023e1fdc02082a31dad036606c84dc82f714a422e860d0ade121482088dd11c244ac462817b02e12bb60648bf895d332e46fb910495cb1f342028122805307c4014426b84d60d621f8c3f125a12b8e87e8b650d2648641c685dc933703044cd41ad835a00ba149c30d15c60a541498ccc95c734e414c8cc2923324640528d6095c3115c1794adf9eae38147ec8fdd122e3f7a56ccbff07b22d2a56ac047037243648f34ac9861629e2561c29d1ed909f685d827c958306fc9564aad9fe23ca41508fa8950305f4671807886270c4c7798eab05423b4a144c6ef0ce5006e00d82888fbf006c3ef48ab803622aa30ec01b0c391f0600d87c08777006c1dd40e9803603a23c2c01b0f09272e00d89ca82a3006c0a845938036164a0edc01b03b529fe00d8b72924b006c492473580361cd2529c01b14a5266e00d899a829f006c0a74a7b80364c2253bc01b26bd217e00d885e81a3006c0684a75803646ba046c01b01190f4e00d83d294bb006c52e474180361d02387c01b0e1d292600d8ae08e3f006c38f4a438036343251cc01b20c1234600d88d081d7006c0754a2f80362b7a11bc01b046d25e600d8978944b006c8b040d980360362511c01b17f9283600d93b88103006c0404a0b803646ea4a9c01b12a526fe00d89be81b7006c06d430180360c02042c01b01091b4600d86d093fb006c8bc49db803646024e8c01b2701273600d91149393006ca0b49c380364072409c01b1025263e00d90569307006c87549818036369a094c01b0251255e00d8f7692ab006c6aa495180363f224a4c01b12ad17c600d85f0926f006c8f941b3803606ca3d4c01b0f5124be00d9268925b006c8b341438036050a493c01b2251243e00d90f69213006c4a842418036090247dc01b2089239600d904e9173006c82848b780364082339c01b0ce500be00d802e914322847a182991f312286152829d1e19032e4508f2b01963eaa450c8a1053e0a947df48a19e860a8c78c489f852a374a44ccf311e8e0a8c78e48958036187c2b893f321224112448c5ad0b664362445cd3f22e231c2442c01b2376405a1f0c3e1159121de01c814090a32d4c59b447199ae3364301419188e206442968533179111c65ed84710a722efa404cb1303f22144404481583522d42100c10b023e08023aac7cd27f902d605a80408b03033c83f925a88b3057ca25858110c610f48b444578c32078c964418f9c920102062c5ed25bd01c600d820d15d100a600d9125029a25ac0d381a5031d006e4e4801b0eaa01c200dc877277621dc4e189cd018601c400d845908ae00a440a89c913a2500493c80c490f7185c9c84877939201c443b87558a961d5243bc9c910ee28bc0389109189921de4e488e5003600a4061831b018920ae24d8e168f3b10ec00047558e9e35e238cc42705e63b522dac4f921a111be20d846e88ab13d493743a382b2187c2e88c51074607c44b592f308aa064c2da8d4c87f741dca25436d834607748924289851222aa17bc41d05ed0da62988b60847308e49454315853a38f2189c313053e0a9476e43139d520a8c759430f9a2e3e82061c0c3062624b217fc0e322a50ae61fd8a0d144509ae15b87ee843b1d5462b40c386d20e8465a831501860e8489d87190439030e17f8ac726d207c453c815f062a47e4513879d263e030c1f38bf916a22fbc0ce81c70a722f4210ec315074218943ce821d0e721e7c187882b263e07c43f982b9017e1f2c0dd82cf05aa0b5c6b8826b04da306c00f836c905706ec81948098c2e46b490285668f431e848f6461d8c3a4dda3efc5f90be64a748b347c1a2ce4c0a39cd11126610fee5cf83fa8b03)))) (q (q (ReplayFast.packedGroup 6 0x28320c3d11b00220274519819f23f2061c88d80111575067e40b911b00222b320c3c817223600445668579030e1864893911b002202740cb934f033e278403982f1034214dc22e84991086318c21c89091c0d06860cb8aae833f446c00889e117c21fbc3c98619224e065c2bc934f030e172c88d801100e62abc29b845d18ae23dc47c88db1062129c2ce8185087210f41888fa6830f1864893911b00222aa20bfca2502f724b43f94171a41a2d0459c88d71669059e30c863f0b4219140cb86310f9a1f5c25f4089818e004e2a5874f005500460cb8457008e078c30c86430b5241645c080c7168a44fc00986450a4e16fc94b904d033e022409a81a1030e00440b38a1713ae287c4b0896508ba05ec25287f723c249443c090ce82cf05c45318073122603fc21c817e8023065c5a2861903c6067c0449297030e413489f86430b52416406381a10ade115c0238b810c8a149c2df81351742283c4d589af174e2edc30684d3113a2f840b3861317721fbc0088b34830f078c8268619227e190c2d49059018e068400986450a4e16fc2d38457026a08f40c38ba114be2e9c269845f10ae060c0b98b0e88bf237c36484e9253e1bdc3c987e7164d061e0c38a17179e287a0c3c17114c6244c1eb8817167247ec5ea417182e223c40c38bed14d601cc6e541a1944229bc5d58bc723522f620cfc619032e030c3148b368113078c5a28a0516c6067c0448b98833f065c5b7913312ce413452a8b7b09562e12044c089209a2e12044c61903c6065c5b78611168a2d8c0448457026a05c422e88f711c6410494b8b7a80231efc3c9929f24a246fc478846108be061c8a193c5257e067c0d084870e66004449886fc832f065c4798f1b13621e842c74197832e4a1a227cea71ba9102618683ed87da0a5414e8d4a87db34e414b8d7c832f078c0cb438f8cc6195c183844e832f0fb42aa947d060e3c6c1c780f511e640ac24f862b08122e6c0cb82f107b63ea2204c81716f629545b180cf0a62102442094768c574644552438f871e1e845f1438f871e1e843ff438f871e1e84566438fa28a1e842aa88f314fa033c2408531092e18ac07a815f0b9625ec039920b23b2302401688d9119a4d6418384a71caa316c726867b11fa10dc3d787b111620e3a5aed0c516b92fee6db829d1b6923ce2aa9159250e185489387a117f623cc0608bff0cb211ea479cbfb0aaa456494388f30b421e843188a3b17ff06ec5ff820f0cbe19c633887ab06b12ffe3a683070ef229fe53f877a97fb01a40174bfb8aaa4a1c47985a10c6206dc183820917f61d343bc4bfb8e2643645178957100e1dea307c6b30c1d2fde701829d1bd123d647a8bf71e0a0a947bd4bf785320a7479146f1878e1bc2582cb0517322fce1ea8b56960b0f6c1ec8b2c93d7272466189e599be0a8c66649c993920a7c1528d4a939335f41508d38929f33841868d7d0536333248fc4ef08d6273244aca771691209e67f8d050fce33ba3cac5a517150c5e2a5874f062e00aa329d25902a50f4e1e98fbc8a2305540a3802e864b144432983251ba9194e15082a31bad14466fc8ddd053e38321e9c2a51e2d0c5e15f831715a10c961528df4862f1d3c07182bf062e0f4c16882d501560c921e9c54b28fa00fc41389f0864b152c3bc86190a9608343748b190d1606a436089c90e5a17f483d87f10f160f4a18bc74f057e340c2a583168647051c0aa8070862f42643bc422d891e1b34900402b8a4614842d289e4801b0c5c1a7822d1d223a246de869b00920d2c1a28bf71d0a39d41d983231d2a0034715802b05023a3c44384f910521b1c24b84a123623a32006c317069e08b474883231d2a1a8c34d834b068a2fdc73a8e891d0a0ecc13980491b7a31c4639820903163a3c251800d123e1b0c33d8e8d0bce13f44a785110b0a160c2db889521650036743800d06be0b6c74542818dc2026c1404323869e1a6c371872d09c213f43ca400da142424c19283230ca600324b8c0a100ca00ba116c34f062e3a246de869b12e2097c1248e951d0e39c402b86a9068a2fdc7428e7507660d84370822d10f2424c8508323001b0034140485f806e2e9218bc34f0d360d2c5fb8bff062e217c1a786e50dce31dc9c58e6490bf0c5c34d834b17ee217a42dc05710b6142242fc34f052a1b943738bff061a4e2c73043178d361cb427f84fd09f22c7c1a7834b068a2fdc5ff804917f608245f986730aea1e1c3c490d920262ff412486d710be300474e8e991d3e3a5c73980fd093a000421e836113d60c5c5824c01852a39bc73b8e7f1cfa39e41b080fd093a02f44f54bff98f20a546374bfd841201241a58273046623ea5fbc20911362fcc374872d09fe13c4052828f24fa027c5fb4bfb869e1a6c1048dbf181e0a546dd834b2132226c374872d09e213fc5f98bf7835227325f9c6cd28b91e567488dbd0f2a3a325f5cd41289d2fa66a38d490c052be62d08af885131ab41444399865a0e641a846ed8a261bb2030d47900b601822a7c54f25f52f9e250849b1c012f763af8a7e86e30dc41b782e497b71ab435982e4979b2f6c5e689ce97b72fe429c8a02979b2fe4391941f16d91c8e3918a0293bf0bc44ef495981d225620fdc5c11a2a07ea5e4c133005d048e3e68122977f19dc8464bbd8dde0a3a561cbbd15863ed414a8f909587) (q (ReplayFast.packedGroup 6 0x314c6ae82e7048e30922d9c081061a168e14a88528103154c10485fb0aee16ac2f485a12892070404090f88aa7127c1d185510aa608242fc804909f2168c130825f0492096c20480a50c3a0b546fe85b28bb32be42a18a788b67112422345a3874613e4024849f041215dc2d585a10996096420480a524de00ba1d1c5ab0b42131c13084c48613177c64e412b8256212429a40258cf63afa00bc44f053e005a006c3a10019005e44f8dd4801b030c01280170e561894006872116c21fc449686970c4a43f42058738804b003406180170e5618945b087f1089617e42f981bb173e0d6a00bd0db002e49f484c4017801a030c00b8277061201240d5884d17e22e0437183192636329401281bb03920b9c1bb840506750c260068308802f003400b830986b606ec64d40178c4a00343f887c921fa030c0248bf1193600940dd835512e60cea006c0c30d26003431287e9061211445778449269a07c40f081b7070200644ae83a30e0a005c3b0875f0bb216cc2d185b112da012494088d1098a025c5d645d9803215d468c45b3802e030c349800d0fd20c2457784510032076c3cf87c0802f003406186930c4a1fa41848aef269a11440f081b7089225741d1870500322834006830908922574061845103c206dc57780190d2618943f4934d0746195c2d993bf0092005c38284bf037607c4247927d0cc61e641a88d7106f60ddc92686bd0da217622d9c7050d2616cc2d885e111a1195e2d685ab0aea28942f0c6cd25f90e8e1c08b5f2796166c1d19373170218cc02482930c050e8e2cd905f0cae000418dc31b2166351414a8d1e86370c3414a8d4286130c24221932886131a4c061830906164f2a184c00d0c4a0c6c0e085ff0bf6317c225895d0d26030c5a987e90e0a0c249df82c90092202482f86570c550c6e62f800d0896257434980c316a61fa4312804703720d3c40f831b0dce1c148598d0b197a16ac000830d05320e8c08b811f2656131c1418cd687472e0432b905f19ad0c6e061834f008e317c006844b12ba1fa4312869327960c6c3b793bf235a1784000400d8d26030c13b91bd0d26030c3968e670746187c2b886e30dca1b9c374872b0f460d1418c8ca503f206dc9c58cbd07a218d45d18f6f25c24d44000800d050e1ef43d78c1d02fa343a3d7c295076634ca3d1c57101861cac002938b19351e861ec89f28f231cb430f90b28f0332bc64582a519391cd64b5899a84830cc4120473397ee37fa37ecde51bc20a746ef46f19c4e382c14e8df08dbf128c5f38fd68d5f329c6088cab1946217c659413182620cea335cca318ca15ec65b46578a4e064481882b88c573b1c77782991d5d18a659886028c3b16bc2d5857717f916462d285a900d1136626c86de862b39042c882a5062906c60d8861d053a0a94785461d9f2e0a6479f46139ba60a746ee4315862a39022f0c30d0bbf0a6464545cf9022203c2d38a8e8b3f3e6c7fd82991e89167609484568b371cac373906d0d264f2a2c6c1f9194915f645086ae8aab185c65e891a8a1f2dcc9c7450b804a005c5f844e5853e3c2226cc4d9053a0a6479b44d99e120a947c844b1a42a2b12253c661094d12ae68c8774894f19a40bf44a5823a44b224cc0b125f63582246c4390001121e32c84d88037083400d40df8c3e037a1c7c667071d11d601b8b9c88c3030c480445f8f1e1bc222cc20b12e10a261068288831701240c54441841e1e2c33943fb8412012415b84fd0df62fc42f385cf0b1a1cac335848d0b62187c34b872d0dce15c437288fb0c050b7657f8a22847b14c422041db837a1e42088c11117c102362e9808c833f02fc0ed41878e9a12c20b8c73514f5053e105814e80fb14b422e848501ee15f482040138c5a065c30c911b224e061c1f9819f02be08f40098a0f142e172c03e8a1f02e242dc8b589f70bbe17845b291f90dee2884287845d0ff613920b8c18707e6067c11e801300fa446c30c9127141e065c50b8a1f0902172c0af862d10ca21a4475850b0ff6167c2b791f914410226858944a80fb446c4b18197142e18648938a0f0a964edc31f8a210b4a47949428a4311a21fc43a387930056315c06383fb11e1004e11e8187033e057c1f98619224e004c4d6807d0a964edc044863f1756512c2d285a70b7e15bc43191e5250a234411687470d9a2c3c1c58b6680fb18648938013135a065c5d0823d030e067c1f9862d174e033c2968e5f05ba134ca2591a70b36184c5f0817110d21efc0ce895b100201f4188873117561dd43d186cd0c39004e0c3819f07e6065c2e580730026117c5e080cf0a62116222fc197002626cc0cf823d030e057c1f986190a9618fc2d291e50112512c4318859223e0e2c9428b1111a208b63a3822c8027067c03985cb047a061c1f98619224e065c29b88d708b2031c009815f250a47e423a8bd908ba117c42a885720ee1b2485b8c5724622d0222fd11f087210f41838fa6847b061c0cf83f3102e1864893911b032e28ac5db8bd30b9601cc29b88d708b202245f1419f813a1fe4226818707e61864893809d2236065c4eb8a5f14c614dc0cf82f105ba29ac2a58317276e18fc9a78a6f0b4a11747db8fe51f26400414e82c920121d8c291419fa23602744eb8619224e297c0cb8a6312d2061c309920d17c217f43e58a470fde423c535854b268a) (ReplayFast.packedGroup 6 0x12418c83b3024203a428f4121809a15c4196812114420acc121804904b2095c00582090bf617e42d6906f16ba0e2c1ea80b70c3a0afc16483cf07762bf21d9cc7f02fa001a196d1cb0d2e08242ba8e1f0719020651289a8809b020418c830300990c661598697001617dc2d584f9023e062c3b78b532765013604086970486096c02682090bf617a418c832d1b720704024825704b2013457c811b041217ec2bb85af03fe03ac21291ca865b15d42b885ab0b5a1d8c35e8a250f550c66040832d04ae01342b8800b213617e42ba85770b5a17a41aa833b0cd60c643b18aa71016378a18cc2570b5a090c2d7838504b201342fb85ab02360b2428f80690f520c62196c08104b20acc34b82090bf617e42ba85ab0b5a012412d8243065a1af42b9867307a20d141d9432d8bf617e41608b53079e02dc19643b38b5a17a402685fb01021a5c12180490382046c12c82090bee15d42d5866117121b8c22182c90c3a149405b8319154e289440989a8863315c4005909b0ace41bc6cc8c7f0af6368a026c081009a0d3c1a181bb027e09642d6825b04860acc34b800b041215d42d585af06320ecc5a983ed0d7a289420489c3021601a2204c5ab17e22e0481f856720de329a1f6c72b154e2c1400043b384b2082427c80b70c3a0b3427082590ae2002c84d86ae863316b42d082b30bf217a400683190b6a1fc45dd880b1349020604083430ae2002c84d8081068a0f2c1d982b1053a0e0c18643b3810215c4005909b06860d144534081827e0202196c2c90c3902061588383061a0cb41a783a3053a02021d1c5f90bd21fd41c1830d1ab635f46d783b30fc22d5a196c383061a096c12b85710016426c12c8af90746366c6b58c851ab6369461a84a102fa0cb41d98a4487470ac414e832c8707012410482bb014a0afc12c861c865b096c12b85710016426c2d685af1abe35bc6ab8d7704b2090c80c8c250a860e0c67784a106c228fa0bac453007609fc6e288c8827f17ec2fc8c808017133c2a9844500160144104857702ea1e6432b800b065a04fc3ed857120c61b5c204432d888a04fc3ed85710016418c34e82090aea16ac2d680c30aa61e641d1832d0bc10e8e00580c307da154c3cc85df0b5e50dc09f80510ae2418c10485770b4213d4052802f0fda021c1d186d7274e17643f38c85186a16ce0be8a788aa7002c028857120c6082412d85b287db0d3c1a185530186002c2228051041215dc3cc83ed0caf09cc04380a5005d178644d8a391a321af21f6c00b0bbe16b42d7844506860e0c1a7813f0dae0cb49d3882707da1f9c47f8b1a87db0fb46a544458492091c22244f3884a0b9209fc5710016418c09f85e1093e0e8e005857126860d2c1a7832d068a1b5c12d85d909e60e8c6a544f385460fb209fc13f099f097c2f0413f827e1782204d02b088d04fe2b8800b0bce04fa196c5ab0ae2168400584f30f321b3c2b9413f8aee04fc32b832d001601442d685af08120aac26788bd05aa4dc2204c00b04b615c48318409093d195e0ba813f068616bc00585710bc24d0c82385770aea0cec83182090bf21b5c367825b0f0a177c32b8799077a1764224843717291e662b885e70811195e60f8a7c8bbf177c69a45e1801601442b89063041216ca2efcd5f0ae20a8c2f38d6a8b6715dc2d080b709ea1fb401741758ae2002c24f9062827f15c40059063093e04fc177800b00a215c483182090aee16b42d085b308120fb41518d5f1aae13d4052802f02ea1fb436b824916360d8467745b3801615c42f343ed80160bbc028857120c608242bb85ad0b4235ac6ad840909ea029401781750fda1b5c124879b19fd04fe00585f90ae216ac2d685af0bd2168409f85b309e6090c3fa8d6b1ab60e0c1f68cfe8b67002c09f85710bce352a09fc13f0aa634d209fc13f0746154e8b1825908890fb61b08b1c8747002c37b80510ae2418c10485770b5a168420484f5014a00bc0ba87ed0dae0924a398b1a827f1bdc09f80c30bf217a43fa85fb056234e469882ab061a0f441d98b2e827f0ac421c8d388017002c429408183763272005c00b009a154c10485ab0b4202042d98409289202941d1810d0232187412484ca810316ac2d0813f0016154c2d585a10102132c26281bb0232512404c40818aa608242d585a104c22c9436b8249098e4cf40c582e6801717ec2fc85ab0b5e1684005834506960fb42ef84cb208e1784040825b061a0f4469a8d31183e0ecc52345e18bbe16842d584cb07da096c69c45df8bbe0adc00585df04b21a6c2a982090b5616b42d08261048e13145b586bd0ae633f417345df90a60964040840887db002c1a282ef0bbe020418685e107da214a2f9c0b5005d17861048cfd040a0adc14a8261048e31dc6b78d771aae314c677803b08a6049c04d88a926dd177e04085a10b56131c26582ef0412214c2048b250316092417345a38bf617a40e0400b8b66002c040830d1aa6168c6c345b38b56168409fc25b04b2132a005c4970b66222c6388d3f02a600ec46488cf2176213c6388141027e002c0938d31067a34d460f8261048e351c9b68ce88b67020418685b30b4635ba2d9c4970b6631dc1e581530076234c41d85df0746047464e45df841215c42d585a11442177c2638d7319fa03ec62945df810201242a9849710a610245c0869716d6))) (q (ReplayFast.packedGroup 6 0x1cb21d5cb69019e2a6a1d1cbe307b62dea1cec1bd08050e0e72b8e4317f6245c729432d965a0f645cc41c9865a07243d08a06865b0f541ed89f9168614cc5a6432b83e626a218fc20f0ce10c6623685390a6e2eba15ac8af0b3d0ace0cb800083e718945b28a9083934e8429d8b5a838f12841a3417780522822018c2b307d22a941fa8b08800f1434003861502ee13e48c281c70aae13b427a85412056138401882c105960b1c0f987d30f9e200c582809d018202dc18c863d03763c0c0e4831f072e0eea0e4c1c904ae098c132937506b21d0c2be8793056a3c9c4da8f00863f0cec00f812f092a279a18cc2c1244507ce31a880d0b4e16b49c584828063071c0bb93df000e155c27c8541031207cc582809d006107ce12182c503e500c60bb8189000e155c27a84f90ff21adc81584e11e0600c412b825b04b20c6419586f11c1e0c7c706432b8616015c53c87d917650c667398f550b661bf2185cff5136a3fa2018d375061600c415a879306b6098c13287430afa26d48358fe886173cb47838f011e5e1b7490191510616375a15ac2b523b615f401892b10d4a21ac85d8ced04561d0c185c05328f100c60188f5e856b3c5414d8f8882ef001c815861509c2071c31a915921a219142d085a70b52046c85e8177037606dc579830b0d822044887880b160a0b2416185fd0fa20ad427e8b1f0e4e143c34b867526ea0c641958383073a0cb47ff8ba51fd90e7674e8ba51d490e0e7938ba51e5d0cb6343887321da119c7298feb167a3d62195cf5b1caa3ca459e8ff28617001c30a90d10b42071c322811b217a169c2d48177036e2bcc0dd915920560b34165875b2242203458285fd056a13f4195830a86333cac7f38ff91d4210ac343430b97de2d445c98ac707d6367215ac501213607ce839831482ef1094408880d059a4a42003c1771716169c2e985d5000e07cc17781c71fc646ac99381f70c4e0b2c3ad8b0520de3fc47ed922908660e0a003c17722b22e2c2e992410baa169c2d281f3038e2044887924910160af42f685fd0c8a147408d906f12120b0c0d88007160a096c7f88f5b1fca245c7f741f38e560c643e3891b16be4a220bbc63506160e340c481770e56166c3e3938b03c9062605282bd101e40b45984177a64e06240e3830b12520e3408f8619013a0064285838105de0ad41c48263049609942be81f3084a0b2420d817707060cb42eb86430ace16942d39106865b0c5430c811f0c6a1fe40dd863d036e0cb45a4804b0bfa20144f384ad1d890cb6196867d0cf63cea1c1d22910a229841f083d5087d0cb62cf86a3065a24e439b86e11e1e3a041ce8f4c865b1a8c41490b90d860f8c37e84a11ecd07ce99381c70b9e29ec81684d903c6196c0f942b583120c2c494811f0a160cb42e7902d05690cb60c4830b12520e3430c811f0a1618d4164841b1ae2011c0dd93bf0bae190c2b385a515150626185838d0c32047c00c86350092096ca24824317024efc176880503120884487430b823e0064160875705961d6c3a88c330ace196c2e981d50632088428581c709b20c2c47a843317250c6639586931c490c2e93f81c7264e13641cb81f383e60cec1d582b387d22cb20f9c85116360fd41f041c78742071a0f7c00d0c2a13e432241c7882207e422541898f721af209fcfa71bea3eac4da8f4e82431bbc3718d60819b065c53c408180b600ba014c7f9005211b431c87f9118a00a40098a0480531fe401487030b1a289a014ca270b1a02040148ad313b900a6040928512be189425388d106161d240148717273100a6040802913a625cc4f6897713ea0fdc0668a1b23f228842b78a130c1a134c29440cd92ee27d4942895f0c4a129c46891f914421a9c3a38a13001a32943f787f303c21e4c2fe89dd1f6614ba040c08112e627ba040c97713ee47e451087c50052275c4b1862d0f6205841fb80810d4e287c65286070ade17240f089e1033a45ac0e3862f0a0a218a040c97713ee47e451089630c4a003450b87ef0fe61e4c2fe8ca503c21dcc4f08a0f033a1d040fd8a1e80531fe404e80290e0500ee0ee81ef03e2013410485f70aea15c42d58a210b12062467e8081019a00ec63a8c71191230f421b869b153e033c5ba85250eb21d4c33940cd83e60002027c083005d00ee04081ef0ae228842c4820919fa07740f981f102f20134005909b009e34fc69a8d53189600ec0a08849091a15c4005909b009a34fc01d845313222a7c0668345024e34c2027c20903de162467e81f3009e15c4510804d189e048424f84f9054635aa090c5ab0ae228840268c4f001617dc2b2856d0e9e1492040c57103e201342fc85e90f26020469a8d5f0fe210ec3f08b86810315c40f981f1000210e45c2404f8ae207c421b8b84809b0c0c12c82570b12013c158825b009208240dd8121009a0a7418682bb014a0afc30e404d809e06ec12d8081009a095c2b8800b2136366c6b58da5186a3214250817d14b5048602682570ae2002c84d8d6f184a150c6bb84a114b5013e15880810b460d3c1a1813f07460e0c027408182421db42d685ab0ec617e44058aa7041215d412186bd010104862f485a1065a04840dd83190c810486159812104ae096461185710016426c026825b063235a436f8ba88567095c12c8af914f1048612c8257041217dc2bb85ab0a86) (q (ReplayFast.packedGroup 6 0x1b9438286e90dc61c34385800d004a0e142fd85f5034a06a40dc839b07024efc01f804900960bd42638d6301ba18e40f284831ae22b84132824b04d602a45558a79118a2ed403984cf1c0a0a646ec448384620e5c24142f58c4a1c2c1cd802501b21b9c37187050a22169426382c905e91446385839b004a036437386e30e0a131c164905f23e2331a263c6e9004a1c343858099073719b41c281a513fa06a43719382870b1c2c0068625070a027c859438581b219b41c2810d023202cc31280250382011c2bb861d046627f21c2c625004a070402386e50dce32f406c870b0e1a1b8c3828b8105eb190c82f41c7999a35bc6298d831a4633ba012c0d90e160034373870d0dc61ba438286e50cda18940dd811d036e142c6108cbd2166320c2d5830d0bce062c14981c7092e0bd482f91f1013a078c53c8385049a099c012829920e6314a012ccd31976336c0128c40870b16ac26582650a860a646348c1502fa332217ac2930b5616b42d781bb01020b2416284cb024609941c28d70838f047414985ab037615b42b3809d23e2242416482c502460e342d685af26e20bd45708d8f19e630a46c58d950cf6071a0c5c5ab0dc6062c005911c81b31b9c37280d90637189432281b70aa9036637386e301b2491c385800d0e1a1ba43728625013e474c2f3831b036e0fa465e85ab00160a4c2628267098d0c6e37386e301b2491c385870d0dd21c14372866d0c4a0c6c1c08191195218ac02488fa86371b94373870b001a027c0e8866d0c7627f213cce6307363b4206cc70b001a1b9c37187050dca19b404f81d101b209e433686e50e0a1b8c385800d0a221894386809f0dce074406c831b036e01242fd93bf0c7623ea18dc6e92166013418d45118e1619b438286e30dca1b9c006870d0dd2027c0e880d923960e349c5862a81b3036405c82b881b30a0c06c82b888c716c40e890c088bf047418943e3837636ca1bfc1ff1b6504ae49e8e4a80f704ac7d5803700d6116c03d811d0212035c72b8d5d106a232c0a9845e80f71a143c9812b1f56116c02483e31f060a5c7fa807b170206ec5aa8e571d4203dc1bf407b806e01ac22d820909f213847f780d701fa118c469883b00f6357403b817d1cae014c75080a10a210f8e0248091037613842c48ea08257090c39181bb1eba04ac7fc87351cae015c01b8ea10af6050442490bb07c6089c7fb836305963f72095c34f068a3a840958fc48e6b015c08d804905922e047ee84e103760d8c15f8ea102fa19541138ff910f20d148498fc515ae24aa391c17d08bf06ec75043cd8d4a4aac361436f8d1a29dc22083cc8657061c39a83071ac20cfc4f5832b25061bf20c3c30706de149ca0a818686df0c1c1e9854b030f18640cb850b0fde18c46b089eb014a0244058804706b20d6c1b7818708be4e2c30186430352169c2d493710e451cd61de80a5060e0cfc4f587410122188c39a81b90376265c06a4741808e1cd61d0835a877b0c1c6b0436f86de0ef4391c33b0cd20a3a37ec52906251bc61838778882f18d44708603082e04c2377c3072569020601f80a101011bb627686ec854b0a9401a8e55167a3d6a36fcff3054a3d02360ce9d1ce63a8448b8ea28d5f3a4c74482a51cd119c627a804b012119ae0cb911b0a15195e7368e8305323a92320c61702f518be3b7915885bb09cc11a82750442239416e46299e72376a30ac05d005d17de27c871709e202dc31286390c6246ac0fc8fe30b6a40ac0db85a10b4e32f45009121166223144be82f10bee0da4309c7590d8117de3098f8c8bdb17b42fb8e148c270a547ed45f7a002128480245ed8bda384c25190028bdb127441540d591c218a2069cc131582322c64a829f19390026069800901a91786425921a8107020c39a45df986a0a8c61245cf85460a7473a45a3852a37ca2cfce81052a3a4a2cdd063221a426a2c4c17d0ca915ce18683cb052a222a297c52f1f810bde80b8b7f05ee16ec57445578fa62cc22a9c625123114be44c82a505423ec2007c783001d14765e386f914e114362d5857517610f3e38b800c86ff15ec51041af84c21ab4090875c803706bc20c8aff00360f3a0e6c2ef0a3a358419f8529039a0bbc2029318839b14bc5fc82ef0a3a14bc2a981b7067e358429485570fa643c41e981bd06fe029420d850d017a030425681cd0e46277c505833301d5155e177852f0aa602f428e8d61067e029429481f317f207342ab92e913bd155e177851d1ac20cfc294852f0aa62fe40e680a503e64ba4551452f8c7214bc4a188c48a5f0bbc28e8d61067e14a43e9938b0a5e13b485e452f85de14746b0833f037a14a420d81b70a5d154e177851d1ac20cfc0de8529036e472c20d852f8afe3592294c0a511c22cc49c5450f8a1e0a841518f2e8a3b27244f2450f9ff60a7c7a2450d88de2bca282c693046e249c86144ab860e12aa171c05b00be0b8c5de82ea8a030e5c19d44e38c7203d446244cf9f1637b42508f8e895b08241068d60892b13e4395448d9452432a241d08b0c8511162138ae109b10f4e55683d305460a7c79f436986d22de2074c0e9233e00ba21bc6e7190510ae1ed8bf2881339642718e5287eb03a426e433980922e02156c2ad18560ce2195c0a506550fb63e68b3087d306f485990d9097d0eee3a18613054a0a646f943b391a2) (ReplayFast.packedGroup 6 0x3fd4351825d048e3f4c7af81791cb201c47fe83df123a42ec15384d480e300e402182611fea09747e982471ebe05e472c80ab00b601c43518679069e3a8c1a28fc72342325c1b0935910f2220416a85032126230c7ef90d70c9e24ac21883f9150905e601c936f10f22204849890707be3ff41a78ea3068a3f1c1b08127064e19344a2410f8072095c12c825b04863f4c7068ff51ebe397402b850910fe220441c8907021e05e47f4867b09421b120bcc03900a21a7423c8ecd1d460d3c2aa410f8072096470682431ebe096c27084f5061501660be8390808b027400040399b0235f433c8059007201146b080a11de605e470684ad01020ae402d82d51fbe064c7af86a91e5a127c38d8fe90d12085c43588752176241c1538fd3031a043c24b84c113d23fd215cc03f037627c40db8529073a0f1c8d08dad26b214fc087417983263d7c02c80391e5a19e401a850902f221e40b2824d90da1002109d38b078e14a20c9c059008a0b446b0417980723cb428490dd0e81011679680451c1a00d401c80590cf20b147af850910f221b43a0840102cb13d409ec04b1701011602c82631fa60c1c16282c91ebe3f7c1b18b1b28c60df4197808080730934706803904c6093470680390b6201641268e0d00721cc46b082691e5a3fd433e84ad010200fc050805b0cf235f46c08e2f23fe125c93a8bf111f61384a0f862301aa0b541e693591fd204a48d083c7169100e602c824d1c1a3f4c02d8f2d0cf235f46c082b91d4600e416780ab027a05e4343821304323ff433a86891fd212ec9a18045236616142c1807102ca4a740c981b7112905e602c82d11ebe3cb443590bb0452135209ec2cf1e5a0ae4751803900b20934706805b1fe219e47fa867d0d464ac4438887506b6213c48386c3092e126c7f480450d3211ec8d980710af205e4092813c859f3cb415c8ea3007240cc02c824d1c1a3fc433c803f010204941678ff50cfa1a8c958887110ea0d6c42789070d86125c24d91ff1fd205e434c847b0af204f2167c2671ac10ae602c824d1c1a016c0dd8323091a3582109c2131e5909f601a827d10d6084a126c24d1f5a3fc402c82b9057e3cb402c82c51ebe00d47c280750e6a09947e940758a1221fc41c86e100ae01e403a853124890ae6796803512450936035805905de358412682d104dd093602c82ef1ac20bec7968ff101fa00d442d8497093a3fa4347804b0cca11ea02ccf2d1cb209347d68d6100b2383401a82b91fe2141c004923b1126223c84189050c924d5a004cfad1fe2396407b80a50e6235f46c080090e6a3f4c1678f5f10b647d4251849d0db63fd47f4828f258a13ec27783c0859f3eb47f88e590a0e03dc39886791afa360416785210bd617f42ff8b4909210b3e6738a1c80133fc428380f700aa1a1403a8f5f106620e441e8905112e002432782f907e60b3c7ef42b99cb209347d680591c1a03dc796803500aa358433c82b902f201d441a886d0e8219c4200d1e91fd10ae672c824d1f5a016470680f71e5a00d46b0867913ae0ae43388fe90d121cd47e9866b08011cd60be93488cd709347d68e5900b2383433c8d610ce212467f4873d04a63fd215ccfad25961d0202cc24d1e5a016415c849100a6017c7af894d10f221b433582171fd23b8c69b8ff48cd700fc6b080a50cf20acc5f8449180b200fc1268d61014a39647d684ad0e6200bc3ba825504d200047af8fd30cd610f4a0442b9849a1cc43bc8059807e09347d68e590e6219e402c8ff101f6141c50e90310a4650f415c849128fa025a02cc03f049a3eb4796805904aa017c1288ff51fa619f44908d61014a12b433c8d7d1b022fc447d8623059e08c487880d51fbe2c6c1e3835f1f8d01661268d611cb23cb433c8f5f00b2253443c886d0e6a085c7f48ee309ea12e48fb8ff51c723ff239ac6711a463fa2126c7351c1a3964796824d04ce3d7c7fa80590cfa327a39ac06b0e691d064128ff51dc6085c7f447359c1a396439a80f91fe23cb401a8741049e3b8c7af8d211fd11d067968e591c1a1cd407c8ef303763a8c7f8803500aa3fd433e874104963f4c0be8219150221c424b84a1109e3fa443b857927ad1d067968ff50cfa383401a84011cb11cd633c8307144d1c8e00081f91de51c3602c883e8d8f2c6c25191370d8e0e2c71845898d1a110223acff508ea3fa427a85888d0b015c41746799de6199e0fb80008ccb456400045b184a23d7a2d7c561000116260358ff5044a1a9423a8ced04e63fa4440909f120e125c1a585558d8619e47fe454fa236000223cc497094211e47f445118fa6185c71191850d2626fa263c41b27c626fa20ec41d0b5e16b44dc91dc821f016c0879478869b1a4c1a684c70a22150e01293ca8a23131c3f4834f09e206ec069448392da0a4c56a434d869a0834241434d869a120e1a783e2869b0d343748a0d090514362ba8293041a1ba4339434d898e1c5c3f587e9008e0d3c3498005069a1d843b5850d15aa404c2a78ac08a1b199c33085ad0aee0a4c28680a50cc90d36307834d069e1b3413644e58162034a263c34f07c6120e34986e90e5a13c424186632379120e0dd80a5069e29dc06943859e260a5427242f5852609ae9c58db2811f0c1c333874912a6023c17340dd8c4a1fc43cf87a5004a1d545068d19060e1b343bd40258c4a))))) (q (q (q (ReplayFast.packedGroup 6 0x40ac0ed849f044a098ca3c82e324da109a112c397084e0bcc2f68bb48447251c0f4420f8f921fa499b41e9893e253c0ed80050c4246143f987ef23961f343d387a520562714320923d016e03040628235145206ec0f1863d088a25241cb87bb02de1f7c30a827083b71c5c1de41b589f213c418d41af89f23582011c48f0045064e514849e830f1f1c18d4179841e0d620bbc78b06761e941a0824080c70dcc1bb835080531634014858f00524f340319283143e28ac5108619224e00440cb89e1142e283c26189f682b71f3c8da4145a39e1e243c38d8c80c718648938197078500a630c9127013a275c008819700c61fbc8c28b650f2605dc1568013142228644f189fb18fa2184364802880c705140318176828b00449e6810f8e9a294c18386aa81f71b748a840ab895a1de43ba80838da21592038c7ab237a2e8a027c145009d0026004800080871d34378402998ae0f0c5104009860e1d343ba86d325061dd4256838d0c32449c993819712ae202c2d389270f66190c0048c6d0052097c124804305ce06ec0248b8103d1010e31a867f051a105c06a81b506a900a66b081870cfd002699380090f1212a2004cda90c161eaa001c0031ff6010c3a6867900120004014804300c7004c5164029808600040048679005216340bb40298052010e0048679144d00a6001874d1ff50026000802900123eb40018ffb0cf2027430c80431cb203dc7068ef3007e06ec0318765032e449c7fa860b2482025c7f4805f0cf625147af406380c600247d680431cb23bcc0db80290c7a03dc706803f0c3202740018ffb0cf235f46c080710106025c2b3805d100643c2041c723013a18640218e59005200247d68ef30c7a06dc031807103c6000c7fd8d7d1b0215440ed88071fbe10d455180cf16f101c60048fad01ee383401f802900063fec33c8d7d1b0241540d786a10d721ad47fa8f5f00ba4dbc04b8881092e12e44838fe90cf61b0a031c0031ff635f46c0861900123eb40218e591de606dc82481e3005218f407b8e0d007e1c8c04e84ad0cf21d3c289854127221d6c3ac86031212025c02e878d0ce6088c6b08d6705ae25f47ef40438086078c77940438052000c7fd85170c32002425686791afa360416f8f5f01424dcc37680531de618f40db938b142a1ad4401878d20aa34643b28675193e3fd2014c72300123eb425680031ff619e46be8d811fe203ec07e8e591c1a3bcc050803f05c23f7c000809d036e06f40f191ff20924d642e982d90eb2146428d874f0eb6358413084c50d3a27344be400980123d7c0018ffb0cf20b047c28ef30052383402b80711fa6010c055825b00923fd403186a5170239640dd907d1d4621fc019817d107201e424b84a1010502ae0148e0d00e200247af8fd300063fec7968271006a0b2c1668fdf1cb20d8c07c83b11fe221e4771824c808700247af8fd300ae000c7fd82c11f0a0ac479680431fea02ac72c82c91fbe0d8c1138add10f102ae49a80f91fd23b8c7f8407184ca00a470682571e5a00d40048f5f198a3fd2031c0291c1a00247af80031ff613841668e59061603e427a8ff08087056c4124039813a29e2014c0031ff600247af82cb04c60b341338fdf1fa639647fa843306c620b2004c003058e3fea001c0390006002412181928013000c01c8243005200247d6402980c63032004c0631fe2000c01c8247048a09241188e0d1fa61b1c7fa40039ebe043c7d681930086383449980ab00063d7c08781930086383433c82d51f0a00a49014003808638347af810f0326018c7f880711cb247d438686e1000600247c240439ebe043c01c826104ba3fd47e9804302f23962021c73100c600e4130877703263eb433c8043087a280a0c9cfad00e2018c7f880390e6219e407d80fd05e2012472c8e0d1de6028419c805b04c2010c3bb8bcd28fa078c4e391fe821f064c0878e0d00c63fc401c825b1fea128c1128e5923ea1c3432580031d79089601c8193021e38340318ff104ae3f4c33c82bf0e6a3e144eb8075029a00cc7514193821e38340318ff1007203e472c8ef303760afc75182571f0a00cc7e9818d82fa01d2087c2590071020e84f8fe880e3214c01c40638072214c01c80631ebe09247fa80711c1a043c7d6808301ee396433c833902ca13847f48a690cf61284949406380e238340878fad010603dc72c80391de619e428488791096232c031833902ca06ec2708fe91d460c2c233825f1ffa3f4c1a285351f8d018e0878fad00e2383411d80711c1a043c7d6808301ee3964779818d039e142443c90a100720aac7c28c8707521b8405087230cf235f46c09203248a1fe4281842726e6018c03381930c7a16f421e83751fa5064e05081cf00c6104c1cf81bb093e411c2b2418d821e3eb40388e0d0a1242ec44783bf1fbd02ae21a8fde81071c8c0388e0d021e3eb401c8731010602ac12489331ebd02ae33c87751405020e0418fd3021e10f47d6408380e23834087803904be091423a8f5e80e31c8c03840438186010c10480a10672020ca0f9359081e07844424083a3fe07c40414071807202ac33c804300e201148ff4071807209847fa818d1ebe02ac0388f850dc219e424b84b91fd219ec1e6888d09c20ce20c6c247007102ae0878071007202ac1238f5e81571cc411282e680e300e40878fad04c2) (ReplayFast.packedGroup 6 0x5a42a5807f0d16065c0a8872c82d300142a5807f0ebe00ac0718029062e51ec076876d279a065c5f0891b0baa4adc19c8a870a6e2f540098a4b00e6005e2278017075d05463ca91e4815f186405740fb84c219ba057c54b00fe18fc2d291e50ebe021c345876d062e0b945ed8253049206ec1ad844106a1021e32386450b4a2c0a03fc30715a1014627e8009800a021c0048197197226a2004c307001213f42564009810e01fc383873f244a06cc028804b09ea0f4c05e800522ee065c00481c9034a2562028c00500fe1cfc38380870c0217fc37a81b3015e48948bb87f9032e014484d93eb034a068c47d80530466054458281ff00063bd407d8eb882a305a40a841b380fe19a4330865914b901fe04383530e261a7434c868f08e60ab419581b300fe4e121a9c0870c02249c6c6432f9c6a435218fc0051351021e18f869d0412021c27e84f5032e0c1c3be8323800a255c366892d13510c7e04384fd060e065c6b080a503962cc2043c4fd09de13d402584fb197a0c7c2d585770ae20c9c4a78323041a0294195802f247a021c97f4323863e0c8c193c5710016426a191c4fd13d6046c3c0431f800a13bc27d809f0c050c2e30c81e886130e5c1ad43038f1226ea17dc00505e6109c56142f9800a2b8a17ac65f04120c7a177c0050fde1e4c3b98b8485c717ac2fe87f285c301cc076410f99ca340c08742df800a2dba087c31110a625e46b040ed976a03b408782df0387446c008410f95522ed407682df22360b8c59a802905c24f345d3819701da043c5db85991741043e17093cd0386043c59142e185c22ee2167c72b07b60b3a171cbb505c24a0c5dc42e181da0b840098bb485c30b7c07641438c621772076c00516c5039e1b580ed1a36039c0a142df975e206440d81e900020b7c5dc8bb716660f5459a42df81c22ebc40c8bb885af02fc2f942cf8df2000a15cc15f0a664b5c90842b182c22a0a13bcee10c0a398a105cfa91bea12747d341cb800a1f4c3e689a882bb001407a806106d104c60d48130814709dc3498791239d0216002827713460cec158834d0d26473c0ae872d0dc6001405186010bfe17bc1a882931346082c9c581a3010a0ae402580b903960dfa15cc0050526268c10593bf270600ba158c27706760f8c1ac415d8d26473c39686e5086d018e031837706e60572156cb971ac108fe11f82e70d7a123c9b9423f892608fc35e42ab91f62f22148c1a911710a360028a4d23c2293a070d28303d1034607080d085073a246cf8127122901de6b08df500aa031c03b821b03763a246cf8ecd133d099e7bf80751eb1093604e80cd14c907d60af911e83d300140f48447239629240bcc005041208340bc41e983ea00140f487c7239507d60f486250fe200140fa89c503d2472c9938001049a18d414883d516a107d60f4862503ea1f1c99387f10d26150c00281e903ea18943e387f1264e2674126c9d10e3d089631a838d101642cc49341f5800a472a0f8c2d71ac107a6002844683c307a40be822483330a0c0d8415d869a0d4a09cc36306be3d4a064ce190fc63812002d329080a032400240c39df22bd2056c88b05460f2a006cd6113d60cfc37e4005860600141d0845103c207d40f8815d079e003453c8a27158e04e45fc4005a6320574002940d0d2e08240068623018606dc0cc8635015a2eec1c68726815b18d427c84f10e0e2f743bd8745100e02b20ccd40d07ce07840fa81f10002030c214819915b100161d082670606030c0ae800d09e213f414981af02ee00142288449037628ec9c5824d20660d5c4038a7e84cf42640ae424d89f213f400281bb14762c7c1ad415d860605720f7c1ef000639ec14b8e8884833de414b8fa0844b08942d18df8844b0a741518de683df173c2cf415d874211442248aef02ba07bc0f081f107ce10a4208819998b21ef43819459033231f41ff86b0844714d46308ecc82bb0c0c2568625230a07bc06184290fde47e43f982250f4a17f44968d6107420d3c0ae8451089246941f38223158e2fbc513936103322f7c19c8c8c844b189456280c283df2fe40f7822301862b64000422384121fbc31281f9a50a1e7c25586cd02fd07a60f4829d052a3e8a0f7c3a1000a0ef418380c308a227ac29441e99ed20a8c7bd41938c4224b40c9879f0fe1064e49688b7229105de0bc8005093e188405e80b7018207a40f7819303e207840dd81b706b640cc1a881f91ac2253c8c292150886121c0bb84d902de2b245448307144e04e456341f983d2064c0dd835106b606dc06080b702f2001424f870b09e21fa486c81d105262b9422181768327064c0bc81e915ca112c0608005093e188420586bb0e7206e43f4824121b107be0bc849f03f207bc51441e9874205e20edcfef1f2a0a6479e4179817a05e20c3c755130a0f544cc417982f207a438e870b03b6001424f862109f213c40c382230f8e1fc400082f5000a1f1c0e8850527aa131c1128d7103762b04120c309061908961318265074a419c0ff862b130a0f544e7422382f2076c8e5418782f2076c8e581e90f8e35640d1889082f3088c0f4871d000a127c31084f909e216d43228187063616840dd81b70f9a1fa40bc893706b608941328397084e0bcc2fb8f12844b088c0f484f90c4219140dd84f106361fa41ad85b50f9a175427e80b7030e)) (q (ReplayFast.packedGroup 6 0xa41dc80031f5238241e98eef052e06ec7c08e9f05b23fcc1688f5b00ae142443f88811072241c76687011f9e097c7f7406d87ca00a41dc800301da04f414b820b1c123e0403682d91fe60b4416a86dd1eb60e9c7ed420b80060f9409e829700520ee407e8531184a309c19282b31bd6372416c8e0f05a20b5436e8de11c0a1aa4635893921720e4c15383651bfe37ec12f821309de035a09ec02907723ea41058df50a7604f4039805114f202745fc43e587ca43fc00042418006117c0f7817d0481121e684800088bf37d414b8dea87cb16bc00084870aba03b405e811d07ca117a243c0bd023a000c271932708be110c12f90e688ff3dfc24e8f8088d3185c000444fa3a6418a200c9b1000103be17880ee87e73ebc7d286dd074d088e7448f9f04463e8219bc2f102d1035604f8a00810f0bc404381688063029406a852900610ace0018325052e51246f5408785e203d406b80870002381c0cb802b0ab600441c080ed26e6086c6db83370756111422e80cf07c5021e1598001010e0e8481580ed078701cc01c43a181ea0e045c08619013a011c53c845700e64dcc9c880ec810f0acc00080f705e2035c293821b18a6394c72b863d094203b48158911099610041ef847f278a134c04e81e311ce29e417a88df15ce509c043814307410ace07b82f101ea035c1598381000200ac2ad809d002203b41e1937300e60fcc729845d077d10b63e382a887cb427c1cdcdc91de21284776437187ca37d21b5cf8309423dfa17fc5d317150bf66f08e0f1c121eb46db42b99c1624346db42a3a2fe2d2a055c71501550a1e76181bb1cf509e635292d884ef16ac2b8926082db0074050816c834f44343979220834b24ec1cd93ca81b31a5427e893b012a03649e5419b9dde3bb424d8ef082173ea47d5849b1f4d00c602484ad0bde066c2fd85f50bfe18040d381a3034a06a447d8bbd051e03a43308d630062097c0858ee30c76121c01493bf00a2312423482d5085a29e407783df05ea2fe430382b8821706e40d381a90062097c02484ad11f608cc0298bbd021609e475b8ed71cc6371c76f894d006e21e4425921b02823b3c1a2827684033d3c7d7894d10f2212c90d81411f3e0d146cf410b8062097c6b1810b01da1b5c53c8dcf0546124a085c1a703520a3c32c803104be01246b185f5095a23ec11986610bfe06945de80e9034618042fd85ef092e08043fc836b1b9e0bf405e82ff0c760bac49f844f1292042c8b2828709c6158a143c561050d0bf601493bf05e229e417e81cf079e065c2ca837086d712b402485ef0bf617d430081a5035223ec0d38bbd051e19643308d630062097c10087f9092e0a8c248825f095a012447d8233034a069c05e82ff0b220bac49f8ba3089e252408591651dca39946e48ef702fa1472100c49706d60a8c248820109273b94732817d1b9112469df82b30db10dae0018dcf040200a49df82f114f20dac8bb84728403125c11982ff0c7624fc36c856110161fcc1434031834e01240d4828f0cb217d425688fb04661b6c0d28bbd00a6068c30085fb0bde080413983490696459401880bd05fe42242c882eb24de113c07687f909220a1415187971c5245446f2449188aa4544246ce0f1fd612847fb44559bc23d642508f5c806309cc1a5834904024efc248806705aa12342d390e308aa11cc84d803115bd115622a84cc892300a4239821a891b0b5457482f308e63baa100c397152d035e26480d701d9075e64a8c9d054632ba085c34526c5034605980b901a20834104893b021636ca0ccc55f01d9042e0d18d4d041a082405e80b91276323c08b811f021608042d485b903ae365c18382cb15f6148c0cc41ad8d9a19ca0b6c16d0359121e397859a88a30a4c3cc83430ae510760f6841d21c90fe62e980ec82c7465c076402982c600a4513416388a20fe45138b3302c50fe60b18001144e0fe41ea89f7202a114223dc30713810fce1f9807306ed051e8ef80ec811f051c0e04005800a023a23cc0051181061e0028186806300140184319800a0c621b4c00506d10eae00283aa874700141d1432d800a0cb223ac00517e911ce0028b0488db001438c42f3800a0bca17ec00505f91146002846c889f00143db444b800a25ba224c00512f9058e0028162888f00145654413800a104a222c0051531110e0029228888300145204437800a26f221ac005169d027e002809e885300144d04427800a263220bc00513391046002899483ff00140ff440f800a2c2a205c00516d110160028a9a880300145b643ff800a262a1fcc00514090fce00289fe87cf00145bd43e3800a2dd21efc00516f10f3e0028a4c879b001454e43cb800a2dda1dfc005149d0ef60028b84876300144c943af800a2df21d0c00517290e7e0028b8e873b00145cc437f800a2dc21bbc00514950dd60028a5486e7001452b4371800a29421b5c00514b10d860028b2c86af00145944353800a2a9218bc00515410bd60028aa2856f001454f41cf800a28c20e4c005084d06ce0028b9a833f00145844169800a2e4a0a8c005171903be0028b82815f00145c84087800a2caa03fc005160d00ae015830717ad00ae0d98619000a152c03f875f0056021c18b876d037605440b480ef015e073c8ac93cd0c7e16a417a82d7033e41941ad833306e2109a0d9c2b702a3) (q (ReplayFast.packedGroup 6 0x93c0b582c909b21ff490141378006262429e88c91c7e42ec162850902d500c60198f27015a000c3408f071bae002406b857d09421a8c07683471e021c0448e9097120a00c43708231058a0b0c58d8737062a13641fb8280815b00cc7938dd7001201dc05680d71e5613e4351806d0d263cc475581bb282639aa056c0ad00e23ca2056c68b006e04dc71f82c504ca3aac79081bb015904de07c8087005104ae7e78fcd1faa444c7aa40fd8a121a2467540df96be05dc41140c3860a0022037ceed1de226d475c4033825603b4061800901be03f418384f5005200cc0018001026e0b0415d82bf151a027409d86df1c123ca47ad8e5500de103209dc0ed0052275403982fc826f00a41e183ba825703f427a84fb0129049e77780f91c65030e07e80012056030c84d40fd801203f412b906312fe0c1c0048001000e11e207ec0090096037c048803300520eec5c0831501f206c45f880a7244606f40dd8ec5060e000c8ca857d0cee125c02a8001000e115c437873b01ee0ad4163816b18723afc78340f780061c043fe891d09b242ec161894d02d5037e02580df090e100423b40df8012047c333872f000102b67358f07031a3c0204ad197000101de18380088067179c27e8695001201b431780008013002401986950df613f40368095090e01da04ac009006600c437d40338002002401980ad010e1a4c04a80f50c72389446240ad8a9e00ca043c0bd034a025203cc61d078100ce0198077805201dc00086190c7e174c0768337027901de01483b9000201d60508197005600441c080f2806700a4004803300e2021c1b88fa701da00c400480711f563c446fa84f90e5600949e586931f6201d45f8804711aa3a2203ac00909f21cac01293cb0d263ec43ed80290142086c0dd8a3d1d1101c627c868b0ed601b69e580250e5500ce00484f900921a5c5f8809f00661dac9e5818b075900ce004809f09f201245f886970052021c1b88d3901da0eb4018c55b000100261f2800900ea027c0198031049201c4056837101da01e403b806d289101e60388075013e00cc0188249015a0dc4076800907ca01b419c407780e23dac095809b1bea01541f28029043608140568075013e00cc0188249037607bc06f80711bea01547b580ad1f4e00dc03a809f006600c412483711f5601dc03c817525da049c19e8f9e81bf37d47d3803708a63eac4198835103a232c141827e815b01c46fa807500120f94014816509ea19c410d812b213e418c2e381bb00aa125c25a9087068a088a038c075013e00cc018824900120f94014808702ca13d4338812b01ee0aca019c07507ca00a400184ad0b4217a42b885751a72177c005832705e2021c07681d704be1a440dd8073203217641df86cd02fe01c40564031806252040188075009200241f281bb037a06dc20180df006603f427a85c704e503f67d58f4f0006186c22f40338006117c06f8f4f00ae07bc0198075001212b4771825f0d22090418185f10401037e001845f03de00cc03a800907ca00a4256829701ee3d24095816506723dfc04384e104be1a4412083030be219547c394430a120d1443c85e11ee900c603a804900120f9401480a50ce25124270862309da00c450081a90806155c06f869114ee1b3423c40df810e04fa03ac3e50052000c1928d6100ea0a8407b8e3f05b20d9c2874075826e0f944f5833f1ac201d40a98e8901fa1acc00486711f4e0c940148003097a03b4039813b0656154c2978d9f01be2bac32a413b82a605041298350826f0f944f5833f1ac201d40a98e8901fa0c947888035001219c40148ba3026e21c4439884f21da07740a08f9f243601cc09d41418d6600a42c486f3042605020eece891f4e000c19585530a5e367c575846682a700a40dd814185a2086a09dcf11006a3a2409b8871109e094c0018f110d0600d418792ed02762a0209bc00327ee3c4207ec0031ac201d41698faf00120f943388f110d060c9401a8371106e032a03ac00907ca3584338807501da0dc41928f4f00ae00a400180fd0376086c16c82d507e503f601480ed00e63a2478880351ac2000c9fc886b10e242ec42781412436367c7cf868d0f160a242848fae80eb0c947a7805700063c44341803500120f946b086711f4e029424b807517e2011c74480fd02a6119429793f9150221ac439830f2176434c41c834100f23e7c09b800d07520ca4328822a81fb000c7888683006a43b4439821880eb0024036c551000100261f280290772082c1b281bb000600241928d6101fa0b647448f111f5e0b4401986831e9e0196675850880130f94014820b06ca06dc0de81bb00da125c00184ad0016027c153845f03de03f40198f6b0012097c1248fa104823d3c02b807504463b347d78345106a41247d888cb125e12dc1818b491f4d00261f2802904160d940de83b90672027c153800308be03f40dd806d001606dc24b84ad01ae11ac5a480092092019412286b9060619ca032cfab1e9e3b045df400981ae000c1f2802904160d941dc8339013e0a9c22f80fd1f5619dc00481bb00da507c7d792bd1e9e019412293730482077453c43659b9203f476942a780da0f9401483b906720b6416a81b705a2188c00584ad00620a2c1b2825f054e1b5c8708f9d16350d9606b832f123d0a9e01486d7066d082e036849707ca) (ReplayFast.packedGroup 6 0x1c5c0288559018a4522003c08b009d000e03b8007006e000c004803304b6035c08f8243005200c40228a79001e0004815916f08ae03b422a80731c0e382c02b8681193e014c9b9400f800e0d3c0038343001e06ec02a400f806e000c0078009000e00cc12d82431c0e383c6f08e0b1c2237ec22986811cba1b74101811280ab001c01884e1001200cc12d824300dd00c60038031069e0d0c02a4031801200cc003825b01ae047c007804917022fc4053905f013a00dc001824304ae015c01885b30d81015e01b80030012001c12d82430572378202ac009000e00cc12d80d7023e00dc024809104ae1adc1aa4037801200cc003825b01ae1a5c03b84f900d9003e0198009000e096c06b8769001e1a5c27c8b5e801f0024019800704b60b34160824300060e0c0078de1121a382a007c009000e00cc12d80d704861da4001825700620b2c56f800f068a0df409c8b1a801f00cc003800904b60b0412180032446095c018803700660024003825b04ae090c00182c1059a0e0c911805505962b7c007831d03760d52007c0330012001c12d82570486000c018800f1192234c85d883b19da11547a98ecd068639ca018c0311fa1003e00780379fce01ec7fc400f8006003c7ac8fc319da0d8c1a1887d0d8222b402c40319f9a245c7aa400f922e09fc7a9834310b9001e004800f058e002400782c100621d9c01b83bb02d6015c03281b1023e00a4003826505961b5447a84d901da0d8c039822710fa22b487d40658012003c16080310ece00dc1dd80330006085424e80ed2446046c36a80078012003c1608767006e0eec4a780030d5a00cc01482cd04ca0c5416588f501f213640d8922300ca13dc000863122de001c32e4065806e00640de80650866110a032c6ad02f500de34580de8063002400782c10066035c08f8769059a00a413882cb0062125427c8b610dc6037c0918afb0d2600dc3ae8513000240bc04e859d01da29e40398e05072e0bca01bc75b1c4a15a2018c0330012003c1608003077615f40b589170429003e004800f006e0afc018403780120aec0074031801200cc01880d7001e029401b807700ca125427c846907da4d2c3f84065801200cc03b82bd00062b7c0328003001200cc06b811f057a00a40528001031207cc106859d0c32027431880a514f21124039828b01da4b6ca3d92050ba640ac26584df0426110c1f085b7070e0fbc58d40659ade33bc48b8d76806f00cc7038dd71c1e37846918db6806b13dc2768213038100c600780330012093c0188e071bae383c6f0803d0d120afc09b40318012030c1278265001e00cc18382bd057e00c403880371e5e3fac72d900d1faa3d847f0803500aa0d8c6758226806f099412782bd006e3c847808f250a120d8c755887d037622b402c8e6a806f093c15f803100e2000c01b8eb90a1221e443693f8806f093c15f803100e2000c3418035006e01540e38b3d04ca01c400193f910e620e4438884f0376093c6788e731eaa05f476684970a5206f429a88771ea615e41e284ed244e050c2b64037806a394c07e8e42806300a409381bb006e000c374868b2796138403280f91c7e00c472d4065a6ea3f947948f5b1fe6348472a40378dee00dc7948407054a3fca01bc0f91c7e396c20480319ca6444c721400f806600c401b8077001e383c7f580650d161a2401a806d09c213e404a8ff280cb00cc0078feb006e01dc018800901ae123408f84f901da01b407b86930cae02b47ff400f806e01dc0188033001201947038deb0d121b8404980d71c16125408f84f90d46142c586806d0d263844095824b04620b0c1628dff1c0a048c6db833b013637ec1da835f001d04ae0328037001200cc018809301ae01dc27c806d0d26384408f8b0d092a381c01e86891bc209c40958137967a36da095c50b00121f6c0198e0705922e0409180471b7e269c2808dfa812700cc703803d0d120024132824f1bfe378459e82191b6e21ac16490bb04523812032c03700ee00c401980090126035c032868b006a0994127806d09c204ac7f280fd1eb504ae01a812b02fa099c01a8689012b12741e44065806e00cc04980d70062002409d8689049e019424e80ed0066035c345807700da13fc04a4065806a01947ad4093806e01dc0188033001213e4038806d0d26024c7f38137027730dc74e41379fda04d4343886b217633b47ac824b06b5024e018803709f201c403b806d0d2619d401a8137012602b441b8ff88127002403b811f0052125c0398039012504de0388033026e03b42508ea103760e6a09bc00900e201dc08f80f71d4213e40368675006a04dc71682c51ce633ac676413780ee002408f80f71cca0004a3d812583c641ca07bc4f90a160e0457d81bb008e00bc5c080a70bae417a056c6530d0d00de01880330012000c1dd82b50536000401b847f05fe03b201bc001023e00a401b80ed0ab615441d08001000e027453c80ed062a0154911903b03c60a1c39d817d01ee23d4132857c806f047c014807306d61dc401c4031806600246eb8f27199e33347978f0708a600dc3708205015a000c3408031026e06c408f802904ca093c47a816b00ae1aa44a6887910fa428448188ad0efe04ec18a82ed01360a0441083a90642049478f833b06ba0de41bd84af01da01cc1c8413b9e0e02b401880091bae)))) (q (q (ReplayFast.packedGroup 6 0x14e430492331106242c07688df0dae260c3779095075d013e02c805d072e10a401b8051063e07a40278a750cb208843698b97055a09bc389850b0109016601b800100b20d5c1ec841100ba0c7c0f4849f06221d3453a81ed0cb2196c055405980021f943f18037063e0cb4a18805d00520e2418f81e906ea172424f80550a7248b448588df09d2134426983e70e96231c21180ed00e6016201bc05d0052014418f87f903d20004183874d074a07fc01b842f0f3a306476f8dc700ae0f540ce849f10a6015475488ef10d62414031864e80af015c5ab4037863e07a48c383a5060e0dd41ce836100021f743f2805d00520e2418f83d9093e015401b9233033e463c1a9403783d2104418b807f02be067490e859710c60f2c42c8983006d018e2968af680bb24ec031800100ba0cb2031c05d0002015c5f9893a80bb038418f405585be34945e5405183d20154183831f0e9a4a0c083811900861dec84c825500a101661ce805902a1015e000881b07ae2d2a02ac389063e07a4134826304ba09441cb83a500aa07fc94186ef21321d34279405580aa00fc18f81e90dde0abc02b874d186201443bd80970a8e4dca02bc055063e00040f4915500ae10bc3ce84251da9015e014806b05be015c29c80590c120dcc8c1840e80b300043f2819f23060dd202bc03f063e10440724055863e001c07090991b650146183938c809f0c1c0f4404583be034201bd11f01d900ce3348709095500b630792f08037358437286e7024219a43368661006e25e400d8c3100660b5c2bb80550616180a00dc037127619b433086691ac21c3c4bc80250cb201140dc81bf003600b42bb804f0c6e42d2016c02d008a06ec0df866d0cc219a46b080370e1e24ec0dc80bf016a25e437286e7024203a40c88569195100b66b086e70dca01140df81b9197a06ec321401b8cd200b400d8045265e19b46b080370dca1b9c09082e705d21184560857704660b5a022c0451ac2186401b86610cda19a40284045806e02fc3368d61005a006c37286e70242196402281b700ae18c422b938b0aee017422c805905c901761748059844a072202bc0370cda19843348d6100a325e40f4404f803e15dc9b986332169011601b80bf0cda19843348d6112f2006c0e0813111f607a401b866d0cc219a46b0870f12f2009432c804500ce4e141ac87250f56174c0d38ee312e90116090823305cd00de6b086e50dce198432c8036806700fc61888fa805b00cc0168db280673584330866d0cd225e418586610cda3584016865905220ea437286e702421b6c8d1812d05ae027c6188ac1061a09ec4439083182223bc645402d83523584334866d0cc206f4019897900aa06a40de80330cc219b43348d6112f21b9c3728cbd005a0ea401281210db64e2c80d8577061a179c16b827b1862221c44490831176011410b88ef1859011666183dd199900ce6b086e50dce198432c850d12da180a016cd610dca198432c8623093e13f40d780bd09060704286896d1475006e6b080250cd2198432c866d13961b943738033008a006c311849f0a1a25b44d2938b0c89006e32c8d61008a048403680b5017e006c336802d02de0202016c0450cb23584036808700660094336835d0dca1b9c090804f005a007c2bb938b0c6e18cc9b9402d836e06f465e80bf05ae0fd422c8067005a41bc0c88d970c62406a016c1b7037a00b4238805100ab18c40f44051836e06f465e938b203633e46d085e715e21a246cc404f808a19646b0806d017e021c019866d024205bc16b83f508b2019c027802d1d8e3bf4757827d1d75013e83781910ba6069a022cd610dca1b9c33086590e1200de286896d04d500ce6b0812109f200dc384876b006604345c0803f276900de3368d61004a19643348661139611e2019cd6105ce018c174401b829e0b9a006cd610cfe001e6b080a503e6001c01a803713d6027c00d814d001a06a41cc8045037a07a419581cb00662d242d385bb18a206542ed834108dd0116006801b029a001c01a80371aa2490c0228e67065607a200dc00d095a358401b8035009e006c028841905ee06f420e4051806a0c7a00dc1a3014a030400d4007806a00dc6b080a5095a00fc00681a9000e013c00dca0b0832006c0758129078e04ca027c1ff0625001e0068d61014a12b400340358626358405281f3013e35844f58529051600dc01a804f00a211e40158197012212fc02587d51a021eac346877505a609ba028c04f006a027c6b080a513d614a414581b7095a106c672846f06de0d0416e404f806a0c9404f8d6113d61864294828b036e06ec04e8037005212b4195852f21d20d640e68335078e1abc5a48dab0af611e467286730d3e1b54076807314dd00d601b8d6113e2065c04f80a513d614a414581b7037612b40e6804f06b60d6419a8213066600d4046826909de0f4c07680cb093636aa027c0371ac227c40cb81cd007e27ac04f852903760274781902b1a0e03b404b905d2046081c9cf8dab01960d0424d846f07a6176c31e805c808b00cc1564037862602e405e89eb1ac20294256809f022a06ec29481bd03ee06dc084811d006e27f419981330b7607cc01940379ac20a2c4f584ad013e007c9c28233127e00cc81487cd0f4a1e7ca10828909b900ce313831e806306a41e8400f9bde0a7456d90088013) (q (ReplayFast.packedGroup 6 0x2834031825b0d9e0b841dd40638052018c03980ed0ba6484a031c0030776095c399843902d101760cb800080b33e54805829d1fdd015e12d81b0809f40ac000404d81c61524027404380ae016431881790a4e010c26b86131b6201740bb804d0442087c47d893680bb0b0415f85208087010c07683050052015c02c81970a622f7a02cc04301da0c14014853b060e2fe202bc001008603b418280290a6214dc02b802b1781015e02180ed060a00a429b8bd0806f030405b820904b600dc1fd869d09de015c245892d08c5015e01b869d04b2090c10484cd0b521fbc1a7834505561644166832f0325015612d844f099101469e5822f03b1013e24480332062147c4ec8b5e808700042939198806f096412d84c88067185c000402d8026000200dc67f0035005e0679255241602244768431108e040a006c011005200ac0cb91b701da46ac006915b0b9a4d3c0218037009e004c00b8abf152600b455c4017809e004c01b91ab001a010c0cb91b722b617349a780ed005202740158be50066005c539404f806e00340cb91b722b617349a785bf2356149c07680110c320274015804f00a201542139285094e234436682351c690156014805500660efa02ad25511d223642408395077901460768029056e111401683cc809f00dc006915b0b9a46ac8db80ed002200a430c809d00561cc43b487610fde32e43c981c1026a0a3402782b70e520f32027c07302be079c0c083e2806f46ac0068043032e00da021cb230ec20792006d04d001900de16f801317a9003600691b7032e4904076809d005629bc5358a63006700a422e802d8c1a01f4016400da36e03b40088029005601cc00681a1156a121455d402d860e3b5a006c00d0026065c0158029236e03b430c802d17aa190c2d48bc124160e241c593c9162100b60068013032e00ac0148011236e03b40399241013a00b46e5845d119a4d647768e37019e2f941d18be3031e0f5c5a0402d80562f6400bd1b701da12040f38ae7026a4aec5a3400d832e00448db924106a60ef48db809d002200ac0cb82df01da00a40398dcb08ba23349ac8e37019e0f9a004cdd11c763b82003c1c905e60e12000c00703d200044a587cd0012112c31290fd0eaa2d940d4920d0f261a4c37b87051a4e0ecc23a800d0052326407686cb013e1c148e180170a8e50842d0800b242612cc3b78292802f1b2c24593ff098a00fc2d08110801b18949068b6521fa1f34183834d094a0372004c00703d24054000c00703d200244ed8009000e07a4884800d0002261c4c74001800e1f1c31287f10f264c9c37b81e9060e51bc8bb800107aa263c104820d08220ffc1d884270a562a1c92981988013001c0f4802d0c4a4a140198411094e234400b8009091e2502004c007001a00b41b081e923f211d400b8009089600cc20880db062e067421a8625250a129c46880af0f8a0f2c68a886101660a3c9e88004802f005c0168033000e07a40068625250a104425388d10cc62e5c1838d19046a0b9a00bc02d0066005c00381e9001a18949428411094e234433180a1051e013c00381e90c4a4a1425388d1070203cc054895506da104c1c74017800e07a401683610c4a4a140198411094e234405787c50c5a47e423a856f0d4e1d1c247844b0c1a005c18b819d008602840f48007001a00b41b08625250a00cc20884a723f211d42b780af0c5a1f144688747091e1a9c225860d002e0c5c0ce8043067207a4003800d005a189401992850822129c14780368087001c0f491470a4a0c64268924f11b900de019802d002e0c5c21a800703d200340008625250a104425388d1060e0e1411681c8802f001c0f4800d005a189494280330822129c468848f0e8e1a9c01480e7197e0dd41478bf1007e012407891470a4a148c07682e300e61dbc00b4033800e0034016836103d247e423a92850c4a105c25388d10cc600cc1f38037005214cc93d890b11be010c225804f8e2e452419184aa808714cc30381e909a6139c274845d0dee03b436884aa806f06cc3e281e9082e001c8fc847501b600241a9844b033a07ea019c00703d200b43129285082e129c46891f908ea1a9c247844b12821d1c2e08607005214e4916890b11be23747d980ed05de117437b84ea805b003400083d5054500360f4830703d2001c5f092850c4a1fcc3e484ad06460c02003c1e9060e00dc18f81e9000e1c840279032800f01440f4831f0e9a001c01680330dce1ba40b8801b0ed60032019c23702b61d343398927091e363459d85fd05b605c43b58924805b0c7c0f4800700a208dc0ad874d05f206b43e890a709b615aa003c31f03d24a0c000847310a6001a006c051063e07a49418001001a00cc196842b000100360f4831f0e9a1dec27c81aa800f0c7c028823703d24a0c8c3815b0e9a0e3401b863526621eac027861f06a235c4098812f1a9a001c85990990ce62c540f4876b253a00b42e881090825001e0f4831f02b6001c17c8043001a127c49d808280a30c7c0f49283230e056c01b805126621a4c34682f880a307a4348869705f1013e0ad81591b5205143774037863e07a49418001009e015c1ea803700ba0c7c0f483110e9a109484e915d03da2c843d987d1145e164c055404f80b20e7c214805d00520e2418f81e9072e0e94207837502c2013c188849f00aa) (ReplayFast.packedGroup 6 0x125c23b400b801e002c0a58b1b0016003c563801901ea008c9f7857f20e5008e005809d14f2003c00c800d10c6216415880ed20562f44167818e8017027453c8619158e00640118b1b00162d441eb921d087e218c17888590562127c0768bd12722162a011cac700460fac5a84023958e027453c8b51033a0f5c3e190b710c222cc1db831d001e0e5c8f14019958e003460180010052342407681f70c3219144d8919b248215345ef8bef17a202ec261881480230f6c001400f88f200360b4800f16a22b1c000809d14f242dc431885911b221843648011001a271431c88c5000a47e41988bef10a62c5c8658b13003601ac24f86bf125e2f44076853704390046563800f001a2d44000809d14f22c6c1c589c502be42dc43188a323f22fbc008831d07e23012008c0010c72231404e8a79216e218c42c82b101da00141c5815f0c2e17140c18185026a01ac020879f0f4a1ed433090cb125e214c2f2400d80022714006400f8002003c3e693fd0a21003e000809d14f20014007838b082a2c6a007c00515da2b1c000809d14f2001458d88bf180a0014000831d07de057c49d802907e2229423e886703ea512c07680cf10f62f7a006c00512a1001e2ad80ec800b00140078007095a0094014803319721fcc8c287ef0f961f343e482ad04c20d3c34d834b068a28341238ac5000207040f182fb0f7608e411f8023123612ac3988527158e2f7c19b815680172c6c53c838b02d1001e0028025001e00cc003820d0966029484c86e90e3a13f427883ed0352002c130800d17d6027c4e68a010d661ab467e8ce91896330c6918d4e801b0014012800709661c5c01283370051002e0028025000e029484c81a909660fb444884f1006632f427c871d0e2e1ba4106803f0052002c178809f139a28040e8802304ee33f4455836907be0bd40678c5c801700140128007014a42640d484b309e200cc1f68cbd09fa13e400780d504ee00340764007800e013c00280070e2e05dc27c84fd09e2002c0078179048e027c13080ed0022042c0138fb71ea23eec33d8018806302740004019801e00644a28e4c804f03b40028025005214c429d8bf9013a01840ae83d5167d00460128029000a001c0bc871702ee13e427e84f1048e027c13082f100320044220809d02b90066002803f004a02048ff842d03a1004600c82951f26391c7a580111f2900667f78fe51caa3d6c008c67b128900362fd85f90019002e0028261004a00a400780330f9a06a401880d51a4e0d14005845101da03bc006cd3f1a86126c5f44007800a00fc012800f07022fc40538007001a1f34018801104ba03541a2800b08a200eca3c4011801e25b41498a00801b009400381bb000a00fc5f8850b001e00cc006896d0526404c3f48309041d0036002803f004a2fc400c8001013a457c4664007804a003c04c4005801a003c01980050fe6358405283ec800b0004006800500060094007803300222b140bb83810a162bec036868b0d26389401393b5000d009e22b81e303aa011c2d4816d005d0046000800500661f343f886930021006634b806c801b0824012800f0066003402480a528922b140f983ed09e243f40d4828b013e0d1450680371996010a006c209000a0094014800d0d2e01b427c84fd0e16064c5248663003203b40008613055229e47f18169180a2b1c178823d17bd00661048018801b00cc8c2800c803324bc2644011836a01b2006c0050006003c3f7834f069607bc15481e114f100160078033000a12b43f987ef0f961f343e482ad0d36009c25540058002027c38287110e2e0094015801900ea0ecc0068011036e00143e6816707d201c45b585ad0b564bf2002c7050e22426400240438d661ab403c4037801e00cc05286e907da1fc45068235180d009601b8024804f1a440d64025801e0094a408033096200960268003004a02f402193cb0d2a1a2c028800f004e03b41428059053e015a013c04d001e02f402a802716320fb48968051254a139202bcdc309423ab2026c02700aa2c6489683ed004a02f402193cb0d2a1a2c028800f0232034c058804d01da066c02b805909363b5c14f8eac80b33ac414f8eda80af3abc14f8ed880ab01440078db280a302f40129447008744f4000403783ee0002007c00f014a00dc02184f903e5010e01b800f014a0fb40f984f10636000201bc00f014a07cc007847b0dfe4262007c04300c600dc1838117017a003c012822f034a036434b8066801f00dc05e811700c6010c0d88057001e016201bc001013a01440318177006e03b4014804304b208446ed807301990146000809d00c60154032805105fe2422028c025045e018c02180670df6457c02840678006076c26480ed1bde0a6431440658d2e0c1c036405580c6010c0d8805700b20964007c05501da427c007800280c70004032811f00c61dbc27c81bb198e00cc08f80630ede019402381bb00de13e403686931c4a01c40a68bf117021a5434b8545207e03b4484806680df1694321406780060b2c0f582c7024609c41cb82f3099e0a6479a8f3309423762032c0630ede047c27c806d0d261a5c2858b0d06b60d641cb90fd0675018e00087ef060e047c032806309ea1baa032c09d023e0c1c12c803f02ee24245c085d70a8a049418a40638006027401987f30f961fbc0148a79030e))) (q (ReplayFast.packedGroup 5 0x432c0028003017e000430c8007209a01540008619016a46ac003809d010200ac01488530036002c00a803b270a2c5c010806300ca01843398d610092020c16a807d1dd5002e0008619000e0274014821b0086017c0298e33000246ac7768eb91d561a2401e8b3d04f23bd40378ef0800b00040228005003212b40054005808a000c00091ab01020014036806f00ce214c589804900b201f467b801c800b000c4298045000602fc0008619016a001c04e8029000a00cc157801f1862010a00fd307270a007a002c0050006011400d80bf0002186405a86430b52169c2d291ab04d2018c032806104a612b46b08673009a020c00f806905aa42ac000808100fa00743f183d701923ed4803823b1ec900760008081073a10ec03f4005806e000c022801b000200ac30c80b5093202fc321904d2356001c04e802908420014031806500c219cc6b0804d01060074933801f91f6023c017401d8b420274040802b0c6200a400a804304aa03ec00f82eb1582016c3c78980800b09d4136805f0085000e0008619000e02740148009000601140024009806e00fa002c037000218640038643000a00c41ce85a1013a00a43f083d900ba07040aa8041003a02840218009008e0d3c01a4031806e000430c86430b4200ac318802905e23b4c1ea842f087201c476a8ed1069201e46d94029800200c401480388047019c01187b300ed002e027800a800f001c00540298052002a016c02d0015008e011810f0015020e0ad800a804b009400540818386002a00cc019001501fe1d4846c80fb0ea4179407b8752111a03ccf73004501de924802280eb0ea421b4071a576008a037c765001501b63b0800a80cf1d3400540658d9a002a031c6d3001501863b5800a80bb06a4011405b8752072200ac05b0086005401d4059859607c202bcb6500450156025849f001d014627a804b116a003c34c841e809f185c00c81f9004900ae015800a809b340c011404983fa008a01fc03f008600740204047800a027c0514045860e002a01cd1ab000100de02e800a80671dd40054031806e0002009c0130015008e0008023152a070c5a8402380160d84011803116020e2c000802b1682051c9058032806300c48c3800a806700a401b91aa800f001c0b1403180020d84005801316b1008e0188a46801b008c005c001007205a4006800b0346078c22b81d51fc604d42d483f90a4e074c03980c701fe210c42c914102e62c6a006c033001700040b4800d0016300a021c0f507f9010607a8bf0807703d407940298ac200a201bc1f7005100ce0228028804f183403e402580321fba011c005166500660028be0801f) (q (ReplayFast.packedGroup 4 0x1c04e80810012003c2028ab1005a0034559400f8b8600a4298845d090a49440398793004a28d2004c0030376000430c8007001625d40028081001200b455f800d1579002e01b804b001e22d434c90e88013000c0dd80010c32001c04082b700164562002c037000606ec0008619000e02040158029000a01cc2e58009002a0f3420284850c220adc9ce8148802b00dc00480010c32001c014800500e6020401580150756102ca3b85310b02120442085e30a29005601480010c32001c002807300360004004802b07cd00260008619000e00a40028081005600b40048acf17ca00460398010801701444ba4009806e00a4000809d0c32001c00480050b9601cc00181bb010200ac0058aaf156a18442428149273a2aea005c037000200a4039802b00162f04008c5310b02120400885e31dd1002e000802900e600ac29b8017002a218c4328859108a002a00ac9b7216e008a008c07311d223b442c8847001707d421e8104800b000c0dd80010c32001c04e8081005600a400a802d0016007400280098012004200ec03714ce28dc536801ba4aa453c915400b80d600440054015806e0ddc0e783cf0c22495447388df275a116c22e8975077d002e00087db013a1134002c03700020274040802b005225a45358a3314c6166401140038006) (ReplayFast.packedGroup 3 0x1010200ac0028009000e000c1e68ab7005a003455c4007806e0024002800100562f0c205800d005a2f12001c009000200140158be3000218640038009000606ec0058975013a00ac00c800d004a015c3c98075001e0f3c1f1858718f9003e0068009000200ac0168be48013000c0dd80010c32001c0058975000a027401485310012033c007801b24aa01cc4768869108e04040138a71077e00640e28056801f00dc0048005000218640038029001e0934008837e801f00dc0148009019e000430c80070a62027400c800d00ae01eca26884128ee299c0098376801300dc00280010c32)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38279 : (runProg 6 (evenMask 217) (s38279,get4 s38279 0) p38279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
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
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h16 h56 h60 h64 h70 h78 h84 h87 h90 h94 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38279 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3237,Z7797,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4863,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1596 u23 23),(R (R Z5867 u60 60) u124 124),(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨(R u109 Z2327 109),Z6842,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z174,Z3506,Z174,Z174⟩,⟨(R Z1068 u23 23),(R (R Z5219 u60 60) u124 124),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u43 Z1789 43),Z6212,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),Z7223,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z3733,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R u87 Z1231 87),(R (R Z5660 u60 60) u124 124),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z1990,Z6388,Z1990,Z1990⟩,⟨Z2759,(R Z7402 u94 94),Z2759,Z2759⟩⟩,⟨⟨(R Z587 u16 16),Z4476,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1409,Z5774,Z1409,Z1409⟩,⟨Z2178,(R Z6588 u94 94),Z2178,Z2178⟩,⟨(R u49 Z2895 49),(R Z7599 u94 94),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3319,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 (R u84 Z924 84) 90),(R (R Z4891 u60 60) u124 124),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R u87 Z1616 87),Z5984,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2363 109),Z6870,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3559,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1108,Z5272,Z1108,Z1108⟩,⟨Z1853,(R Z6264 u16 16),Z1853,Z1853⟩,⟨Z2575,(R Z7260 u94 94),Z2575,Z2575⟩⟩,⟨⟨Z399,Z3795,Z399,Z399⟩,⟨Z1273,Z5708,Z1273,Z1273⟩,⟨Z2046,Z6430,Z2046,Z2046⟩,⟨Z2779,(R Z7444 u94 94),Z2779,Z2779⟩⟩,⟨⟨(R u45 Z638 45),Z4582,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R (R Z5793 u60 60) u124 124),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u107 Z2226 107),Z6662,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u90 Z2982 90),(R Z7643 u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3392,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z982,(R (R Z4999 u60 60) u124 124),Z982,Z982⟩,⟨Z1657,Z6110,Z1657,Z1657⟩,⟨Z2483,Z7078,Z2483,Z2483⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3610,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u87 Z1178 87),(R Z5303 u56 56),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1882,Z6300,Z1882,Z1882⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z7322 u16 16),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3837,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1337 90),(R (R Z5735 u60 60) u124 124),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2077,Z6468,Z2077,Z2077⟩,⟨Z2816,Z7476,Z2816,Z2816⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R Z4696 u56 56),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1506,(R (R Z5820 u60 60) u124 124),Z1506,Z1506⟩,⟨(R u43 Z2243 43),Z6758,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3108 45),Z7683,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3462,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1031 84),(R Z5032 u56 56),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1749,Z6152,Z1749,Z1749⟩,⟨(R u113 Z2511 113),(R Z7175 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3674,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1194 87),(R (R Z5478 u60 60) u124 124),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1943,Z6336,Z1943,Z1943⟩,⟨(R u49 Z2694 49),(R Z7341 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4037 u60 60) u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1362,(R Z5757 u56 56),Z1362,Z1362⟩,⟨Z2095,(R Z6536 u94 94),Z2095,Z2095⟩,⟨Z2869,(R Z7536 u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u78 Z806 78),(R (R Z4781 u60 60) u124 124),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5849 u56 56),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u45 Z2308 45),(R Z6797 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u64 Z3171 64),(R Z7773 u94 94),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3255,Z7819,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4867,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1602,(R (R Z5872 u60 60) u124 124),Z1602,Z1602⟩,⟨(R u45 Z2331 45),(R Z6850 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u84 Z179 84),Z3522,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u87 Z1082 87),Z5253,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u107 Z1815 107),Z6226,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2532 49),(R Z7229 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u70 Z381 70),Z3758,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R u87 Z1235 87),(R (R Z5669 u60 60) u124 124),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2012,Z6404,Z2012,Z2012⟩,⟨Z2764,Z7415,Z2764,Z2764⟩⟩,⟨⟨Z602,(R (R Z4544 u60 60) u124 124),Z602,Z602⟩,⟨Z1413,Z5778,Z1413,Z1413⟩,⟨Z2202,(R Z6596 u94 94),Z2202,Z2202⟩,⟨(R u113 Z2924 113),(R Z7603 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3324,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z958 u20 20) u23 23),(R Z4900 u56 56),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1625,Z5998,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6878,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3582,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1125,(R (R Z5282 u60 60) u124 124),Z1125,Z1125⟩,⟨Z1862,(R Z6272 u16 16),Z1862,Z1862⟩,⟨(R u49 Z2588 49),(R Z7295 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3810,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1279 u26 26),Z5712,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2050,Z6438,Z2050,Z2050⟩,⟨Z2783,(R Z7455 u94 94),Z2783,Z2783⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4604,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1466,(R Z5803 u56 56),Z1466,Z1466⟩,⟨(R u107 Z2230 107),Z6680,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u90 Z2992 90),(R Z7654 u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3412,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z1019 84),Z5012,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1673 u94 94) u128 128),Z6120,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u49 Z2490 49),Z7103,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z302,Z3632,Z302,Z302⟩,⟨(R u87 Z1182 87),(R Z5308 u56 56),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1886,Z6310,Z1886,Z1886⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z7327 u16 16),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u78 Z492 78),Z3848,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1347 90),(R Z5743 u56 56),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2082,Z6476,Z2082,Z2082⟩,⟨(R u87 Z2820 87),(R Z7492 u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4712 u56 56) u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1513 u94 94),(R Z5828 u56 56),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2249 43),(R (R Z6770 u16 16) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3137 109),Z7708,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z139,Z3467,Z139,Z139⟩,⟨(R u84 Z1035 84),(R Z5038 u56 56),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1768,Z6174,Z1768,Z1768⟩,⟨(R u113 Z2515 113),Z7190,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3683,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1198 87),Z5494,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z1967 u6 6),Z6354,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2714 113),(R Z7358 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4110 u60 60) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1383,Z5761,Z1383,Z1383⟩,⟨Z2099,Z6550,Z2099,Z2099⟩,⟨Z2876,Z7568,Z2876,Z2876⟩⟩,⟨⟨Z810,Z4838,Z810,Z810⟩,⟨Z1573,(R (R Z5854 u60 60) u124 124),Z1573,Z1573⟩,⟨(R u109 Z2314 109),Z6808,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3189,(R Z7778 u94 94),Z3189,Z3189⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3262 u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,Z4875,Z883,Z883⟩,⟨(R u87 Z1607 87),(R Z5966 u16 16),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2337 45),(R Z6854 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z185,Z3546,Z185,Z185⟩,⟨Z1095,Z5263,Z1095,Z1095⟩,⟨(R u107 Z1828 107),(R Z6242 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2552 113),Z7233,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z386,Z3763,Z386,Z386⟩,⟨(R u84 Z1240 84),(R (R Z5684 u60 60) u124 124),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2021,(R Z6414 u94 94),Z2021,Z2021⟩,⟨Z2771,(R Z7425 u94 94),Z2771,Z2771⟩⟩,⟨⟨Z613,Z4565,Z613,Z613⟩,⟨(R (R (R Z1437 u20 20) u26 26) u60 60),Z5782,(R (R (R Z1437 u20 20) u26 26) u60 60),(R (R (R Z1437 u20 20) u26 26) u60 60)⟩,⟨(R u43 Z2210 43),Z6612,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2942,Z7608,Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z35,Z3339,Z35,Z35⟩,⟨(R u87 (R u84 Z967 84) 87),Z4927,(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1630,Z6008,Z1630,Z1630⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7056 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3587,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u70 Z1133 70),Z5290,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1870,(R Z6280 u16 16),Z1870,Z1870⟩,⟨(R u113 Z2604 113),(R Z7302 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3816,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1284 90),Z5716,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2056,Z6450,Z2056,Z2056⟩,⟨Z2787,(R Z7459 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4612 u60 60) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1470,Z5809,Z1470,Z1470⟩,⟨(R u107 Z2235 107),Z6696,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3018 43),(R Z7658 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3418,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1023 84),Z5016,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1677 u94 94) u128 128),Z6132,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u49 Z2496 49),(R Z7137 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3639,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1186 87),(R Z5450 u56 56),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1890,Z6320,Z1890,Z1890⟩,⟨Z2666,(R Z7333 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R u90 Z499 90),Z3866,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R (R Z5747 u56 56) u60 60) u124 124),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2086,Z6484,Z2086,Z2086⟩,⟨(R u87 Z2828 87),Z7506,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z764,(R (R Z4728 u60 60) u124 124),Z764,Z764⟩,⟨(R Z1517 u94 94),(R (R (R Z5832 u56 56) u60 60) u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2272 107),(R Z6777 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3145 109),(R Z7736 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z156,Z3493,Z156,Z156⟩,⟨(R u84 Z1039 84),Z5045,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1774,Z6186,Z1774,Z1774⟩,⟨(R u113 Z2519 113),Z7203,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3707,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1215,(R (R (R Z5503 u56 56) u60 60) u124 124),Z1215,Z1215⟩,⟨(R u70 Z1979 70),(R Z6368 u94 94),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u113 Z2725 113),(R (R Z7365 u16 16) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4244 u60 60) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1388,Z5766,Z1388,Z1388⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6576 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2885,Z7573,Z2885,Z2885⟩⟩,⟨⟨(R u78 Z815 78),Z4848,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1579,(R Z5858 u56 56),Z1579,Z1579⟩,⟨(R u109 Z2318 109),Z6813,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z7783 u94 94),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3274 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z907 u20 20) u26 26),Z4882,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u87 Z1612 87),Z5976,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6859,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z194,Z3551,Z194,Z194⟩,⟨Z1100,Z5268,Z1100,Z1100⟩,⟨Z1841,(R Z6252 u16 16),Z1841,Z1841⟩,⟨(R u113 Z2556 113),(R Z7248 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u70 Z392 70),Z3769,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u84 Z1245 84),Z5701,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2038,Z6422,Z2038,Z2038⟩,⟨Z2775,Z7429,Z2775,Z2775⟩⟩,⟨⟨Z617,(R Z4574 u56 56),Z617,Z617⟩,⟨(R u90 Z1442 90),(R (R Z5786 u60 60) u124 124),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2218 43),Z6630,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2971 u26 26),Z7623,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3357,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z971 84),Z4960,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u64 Z1638 64),Z6020,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2435,(R Z7062 u16 16),Z2435,Z2435⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3601,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R Z1143 u94 94),Z5297,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1876,(R Z6288 u16 16),Z1876,Z1876⟩,⟨(R u113 Z2614 113),(R (R Z7311 u16 16) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z474,Z3821,Z474,Z474⟩,⟨Z1299,(R (R Z5729 u60 60) u124 124),Z1299,Z1299⟩,⟨Z2064,(R Z6458 u94 94),Z2064,Z2064⟩,⟨(R (R Z2810 u23 23) u56 56),Z7468,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4664 u60 60) u124 124),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1490,(R (R Z5815 u60 60) u124 124),Z1490,Z1490⟩,⟨(R u107 Z2239 107),Z6742,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3044 107),Z7669,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3434,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1027 84),Z5020,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6144,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2507 113),(R Z7141 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z330,Z3654,Z330,Z330⟩,⟨(R u87 Z1190 87),(R Z5460 u56 56),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 Z1924 109),Z6328,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2675 u124 124),(R Z7337 u16 16),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3885,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z5751 u60 60) u124 124),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2091,Z6508,Z2091,Z2091⟩,⟨(R u87 Z2832 87),(R Z7532 u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z775,Z4773,Z775,Z775⟩,⟨Z1528,(R (R Z5840 u60 60) u124 124),Z1528,Z1528⟩,⟨(R Z2294 u124 124),Z6785,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3153,(R Z7769 u94 94),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3500,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1063 u23 23),(R (R (R Z5051 u56 56) u60 60) u124 124),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1780,(R Z6200 u94 94),Z1780,Z1780⟩,⟨(R u49 Z2524 49),Z7217,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z360,Z3715,Z360,Z360⟩,⟨(R (R (R Z1226 u20 20) u23 23) u56 56),Z5653,(R (R (R Z1226 u20 20) u23 23) u56 56),(R (R (R Z1226 u20 20) u23 23) u56 56)⟩,⟨(R u70 Z1985 70),Z6378,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2754,(R Z7373 u16 16),Z2754,Z2754⟩⟩,⟨⟨Z565,(R (R Z4357 u60 60) u124 124),Z565,Z565⟩,⟨Z1398,(R Z5770 u56 56),Z1398,Z1398⟩,⟨Z2155,(R Z6584 u94 94),Z2155,Z2155⟩,⟨(R Z2890 u128 128),(R Z7588 u94 94),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u78 Z819 78),Z4857,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1588,(R (R (R Z5863 u56 56) u60 60) u124 124),Z1588,Z1588⟩,⟨(R u109 Z2323 109),Z6825,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3211,(R Z7789 u94 94),Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3248,Z7798,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4864 u56 56),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1599,(R (R (R Z5869 u56 56) u60 60) u124 124),Z1599,Z1599⟩,⟨(R u109 Z2328 109),Z6844,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3517,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u87 Z1070 87),Z5247,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u43 Z1792 43),Z6216,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2529 49),Z7224,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3735,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 (R u84 Z1232 84) 87),Z5662,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨Z1996,Z6392,Z1996,Z1996⟩,⟨(R Z2760 u56 56),Z7411,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4504 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1410,(R Z5775 u56 56),Z1410,Z1410⟩,⟨Z2195,(R Z6590 u94 94),Z2195,Z2195⟩,⟨(R u49 Z2902 49),(R Z7600 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3320,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z927 90),(R Z4894 u56 56),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1617,Z5990,Z1617,Z1617⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6871,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3575,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1110,(R Z5273 u56 56),Z1110,Z1110⟩,⟨Z1856,(R Z6266 u16 16),Z1856,Z1856⟩,⟨(R u49 Z2576 49),(R Z7261 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z404,Z3797,Z404,Z404⟩,⟨(R Z1275 u26 26),Z5709,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2047,Z6432,Z2047,Z2047⟩,⟨Z2780,Z7449,Z2780,Z2780⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4588,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 Z1451 90),Z5797,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2227 107),Z6666,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2989,Z7648,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3394,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1016 84),Z5002,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1659,Z6112,Z1659,Z1659⟩,⟨(R Z2484 u128 128),(R Z7086 u94 94),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3613,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u87 Z1179 87),(R (R Z5304 u60 60) u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1883,Z6302,Z1883,Z1883⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z7323 u16 16) u94 94),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u78 Z486 78),Z3842,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1341 90),Z5736,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2078,Z6470,Z2078,Z2078⟩,⟨(R u87 Z2817 87),Z7479,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z724,(R (R Z4700 u60 60) u124 124),Z724,Z724⟩,⟨Z1507,Z5821,Z1507,Z1507⟩,⟨(R u43 Z2244 43),(R Z6764 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3115 45),(R Z7698 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3463,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1032 84),(R (R Z5033 u60 60) u124 124),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1754,Z6160,Z1754,Z1754⟩,⟨(R u113 Z2512 113),(R Z7176 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3675,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1195 87),(R (R Z5485 u60 60) u124 124),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1955,Z6340,Z1955,Z1955⟩,⟨(R u113 Z2708 113),(R (R Z7344 u16 16) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4038 u60 60) u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1365,(R (R Z5758 u60 60) u124 124),Z1365,Z1365⟩,⟨Z2096,Z6540,Z2096,Z2096⟩,⟨Z2870,(R Z7537 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u78 Z807 78),Z4783,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R Z5850 u60 60) u124 124),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u45 Z2310 45),Z6800,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 Z3173 64),(R Z7774 u94 94),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3258 u128 128),Z7833,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4871,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1603 87),Z5906,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2332 45),(R Z6851 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3524,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u87 Z1083 87),(R (R Z5255 u60 60) u124 124),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u107 Z1818 107),(R Z6234 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2549 113),Z7230,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u70 Z382 70),Z3759,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u87 Z1236 87),Z5670,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2017,Z6406,Z2017,Z2017⟩,⟨Z2768,Z7417,Z2768,Z2768⟩⟩,⟨⟨Z605,Z4558,Z605,Z605⟩,⟨Z1419,(R Z5779 u56 56),Z1419,Z1419⟩,⟨Z2203,Z6602,Z2203,Z2203⟩,⟨(R u113 Z2928 113),Z7605,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3325,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z959 u20 20) u23 23),(R (R Z4901 u60 60) u124 124),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1626,Z6000,Z1626,Z1626⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7041,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3583,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u70 Z1127 70),Z5284,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1863,(R Z6274 u16 16),Z1863,Z1863⟩,⟨(R u49 Z2591 49),(R (R Z7298 u16 16) u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3811,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1280,(R Z5713 u56 56),Z1280,Z1280⟩,⟨Z2051,Z6440,Z2051,Z2051⟩,⟨Z2784,(R Z7456 u94 94),Z2784,Z2784⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4609 u60 60) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1467,(R (R Z5804 u60 60) u124 124),Z1467,Z1467⟩,⟨(R u107 Z2232 107),Z6684,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2993 u124 124),(R Z7655 u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3413,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z1020 84),Z5013,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1674 u94 94) u128 128),Z6122,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u49 Z2491 49),(R Z7109 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z304,Z3633,Z304,Z304⟩,⟨(R u87 Z1183 87),(R Z5309 u56 56),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1887,Z6312,Z1887,Z1887⟩,⟨Z2660,(R Z7328 u16 16),Z2660,Z2660⟩⟩,⟨⟨(R u78 Z496 78),Z3849,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1348 90),(R (R Z5744 u60 60) u124 124),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2083,Z6478,Z2083,Z2083⟩,⟨Z2821,Z7495,Z2821,Z2821⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4722 u60 60) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1514 u94 94),(R (R Z5829 u60 60) u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2251 43),(R Z6772 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3139 109),(R Z7733 u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z141,Z3488,Z141,Z141⟩,⟨(R u84 Z1036 84),(R (R Z5039 u60 60) u124 124),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1769,Z6176,Z1769,Z1769⟩,⟨(R u113 Z2516 113),(R Z7193 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3684,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1199 87),(R Z5495 u56 56),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z1969 u6 6),Z6356,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2718 113),(R (R Z7362 u16 16) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4112 u60 60) u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1385,Z5763,Z1385,Z1385⟩,⟨Z2100,Z6554,Z2100,Z2100⟩,⟨Z2878,(R Z7569 u94 94),Z2878,Z2878⟩⟩,⟨⟨Z812,Z4840,Z812,Z812⟩,⟨Z1575,Z5855,Z1575,Z1575⟩,⟨(R u109 Z2315 109),(R Z6809 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3201,(R Z7779 u94 94),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3263,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z904 u20 20) u26 26),Z4878,(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1608,(R Z5968 u16 16),Z1608,Z1608⟩,⟨(R u109 Z2356 109),Z6856,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u84 Z186 84),Z3547,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1096,(R Z5264 u56 56),Z1096,Z1096⟩,⟨(R u107 Z1830 107),(R Z6244 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2553 113),Z7234,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z388,Z3764,Z388,Z388⟩,⟨Z1241,(R (R Z5690 u60 60) u124 124),Z1241,Z1241⟩,⟨Z2025,(R Z6416 u94 94),Z2025,Z2025⟩,⟨Z2772,Z7426,Z2772,Z2772⟩⟩,⟨⟨Z614,Z4566,Z614,Z614⟩,⟨(R (R (R Z1439 u20 20) u26 26) u60 60),(R (R (R Z5783 u56 56) u60 60) u124 124),(R (R (R Z1439 u20 20) u26 26) u60 60),(R (R (R Z1439 u20 20) u26 26) u60 60)⟩,⟨(R u43 Z2212 43),Z6616,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2946,Z7612,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3351,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 (R u84 Z968 84) 87),(R (R Z4934 u60 60) u124 124),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨(R u64 Z1632 64),Z6012,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7059 u16 16) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3591,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1134,Z5291,Z1134,Z1134⟩,⟨Z1873,(R Z6282 u16 16),Z1873,Z1873⟩,⟨(R u113 Z2605 113),(R Z7303 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z455,Z3817,Z455,Z455⟩,⟨(R u90 Z1286 90),(R Z5721 u56 56),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2058,Z6452,Z2058,Z2058⟩,⟨Z2801,Z7461,Z2801,Z2801⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4638 u60 60) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1471,Z5810,Z1471,Z1471⟩,⟨(R u107 Z2236 107),(R Z6732 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3037 107),Z7660,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z88,Z3420,Z88,Z88⟩,⟨(R u84 Z1024 84),(R Z5017 u56 56),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6134 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2499 49),(R Z7138 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z324 u23 23),Z3641,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u87 Z1187 87),(R (R Z5451 u60 60) u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u45 Z1892 45),Z6322,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u84 Z2667 84),(R (R Z7334 u16 16) u94 94),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u90 Z501 90),Z3868,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5748 u56 56),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2087,Z6486,Z2087,Z2087⟩,⟨(R u87 Z2829 87),(R Z7513 u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z772,Z4746,Z772,Z772⟩,⟨Z1518,(R (R Z5835 u60 60) u124 124),Z1518,Z1518⟩,⟨(R u107 Z2273 107),Z6780,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3147 109),(R Z7737 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z159,Z3495,Z159,Z159⟩,⟨(R u84 Z1040 84),Z5046,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1776,Z6188,Z1776,Z1776⟩,⟨(R u113 Z2521 113),(R Z7206 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z348,Z3708,Z348,Z348⟩,⟨(R (R Z1222 u20 20) u23 23),(R Z5505 u56 56),(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨Z1981,Z6370,Z1981,Z1981⟩,⟨(R u113 Z2726 113),(R (R Z7366 u16 16) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4354 u56 56),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1391,Z5767,Z1391,Z1391⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6578 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2887 u128 128),Z7574,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u78 Z816 78),Z4849,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1582,(R (R Z5860 u60 60) u124 124),Z1582,Z1582⟩,⟨(R u109 Z2320 109),Z6814,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z7784 u94 94),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3280 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z908 u26 26),Z4884,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u87 Z1613 87),Z5978,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2360 109),Z6863,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3553,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1102,Z5269,Z1102,Z1102⟩,⟨Z1849,(R Z6256 u16 16),Z1849,Z1849⟩,⟨(R u113 Z2557 113),(R Z7257 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u70 Z393 70),Z3774,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨Z1247,(R (R (R Z5702 u56 56) u60 60) u124 124),Z1247,Z1247⟩,⟨Z2041,Z6424,Z2041,Z2041⟩,⟨Z2776,Z7430,Z2776,Z2776⟩⟩,⟨⟨Z618,(R Z4576 u56 56),Z618,Z618⟩,⟨(R u84 Z1444 84),(R (R Z5787 u60 60) u124 124),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u43 Z2222 43),Z6638,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z2972 u26 26) u60 60),Z7627,(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3359,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z979 87),Z4961,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u64 Z1640 64),Z6024,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R Z2457 u16 16),(R Z7066 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3602,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u87 Z1175 87),(R (R Z5300 u60 60) u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1879,Z6294,Z1879,Z1879⟩,⟨(R u113 Z2616 113),(R Z7314 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3823,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1306,Z5731,Z1306,Z1306⟩,⟨Z2067,(R Z6460 u94 94),Z2067,Z2067⟩,⟨(R (R Z2811 u23 23) u56 56),Z7470,(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4672,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1492,Z5816,Z1492,Z1492⟩,⟨(R u107 Z2240 107),Z6751,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3045 107),Z7673,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3437,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1028 84),Z5023,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1731,Z6145,Z1731,Z1731⟩,⟨(R u113 Z2508 113),(R Z7142 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z331,Z3656,Z331,Z331⟩,⟨(R u87 Z1191 87),(R (R Z5461 u60 60) u124 124),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 Z1930 109),Z6330,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2681,(R Z7338 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u90 Z505 90),Z3886,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5754,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2092,Z6518,Z2092,Z2092⟩,⟨(R u87 Z2833 87),(R Z7533 u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z776,Z4774,Z776,Z776⟩,⟨Z1534,(R Z5843 u56 56),Z1534,Z1534⟩,⟨(R u45 Z2298 45),Z6787,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3158,(R Z7770 u94 94),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3501,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1064 u23 23),(R Z5052 u56 56),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1781,Z6204,Z1781,Z1781⟩,⟨(R u49 Z2525 49),(R Z7218 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z363,Z3716,Z363,Z363⟩,⟨(R (R Z1227 u20 20) u56 56),Z5656,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u70 Z1987 70),Z6380,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R Z2755 u56 56),(R Z7379 u16 16),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z567,(R (R Z4358 u60 60) u124 124),Z567,Z567⟩,⟨Z1399,(R (R Z5771 u60 60) u124 124),Z1399,Z1399⟩,⟨Z2175,(R Z6585 u94 94),Z2175,Z2175⟩,⟨(R Z2891 u128 128),Z7593,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z821,Z4858,Z821,Z821⟩,⟨Z1591,(R Z5864 u56 56),Z1591,Z1591⟩,⟨(R u109 Z2324 109),(R Z6830 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3216 64),(R Z7791 u94 94),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3250,Z7803,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4865 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1600 87),(R (R (R Z5870 u56 56) u60 60) u124 124),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨Z2329,(R Z6848 u94 94),Z2329,Z2329⟩⟩,⟨⟨Z176,Z3519,Z176,Z176⟩,⟨(R u87 Z1071 87),Z5248,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u43 Z1793 43),Z6218,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2530 49),Z7227,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z3737,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R u87 (R u84 Z1233 84) 87),Z5663,(R u87 (R u84 Z1233 84) 87),(R u87 (R u84 Z1233 84) 87)⟩,⟨Z1997,Z6394,Z1997,Z1997⟩,⟨Z2762,Z7413,Z2762,Z2762⟩⟩,⟨⟨(R Z590 u16 16),(R Z4538 u56 56),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1411,(R (R Z5776 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2198,(R Z6592 u94 94),Z2198,Z2198⟩,⟨Z2916,(R Z7601 u94 94),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3322,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z936,(R (R Z4895 u60 60) u124 124),Z936,Z936⟩,⟨(R u87 Z1618 87),(R Z5994 u94 94),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6872,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3578,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1113,(R (R Z5274 u60 60) u124 124),Z1113,Z1113⟩,⟨Z1858,(R Z6268 u16 16),Z1858,Z1858⟩,⟨(R u49 Z2579 49),(R Z7262 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z406,Z3799,Z406,Z406⟩,⟨(R Z1276 u26 26),Z5710,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2048,Z6434,Z2048,Z2048⟩,⟨Z2781,(R Z7453 u94 94),Z2781,Z2781⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4592,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R Z5798 u56 56),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u107 Z2228 107),Z6674,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u90 Z2990 90),(R Z7652 u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3395,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1017 84),Z5003,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1668,Z6116,Z1668,Z1668⟩,⟨(R Z2485 u128 128),(R Z7098 u94 94),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u70 Z296 70),Z3614,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u87 Z1180 87),Z5306,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1884,Z6304,Z1884,Z1884⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7325 u16 16),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u90 Z488 90),Z3843,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1342 90),Z5737,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2080,Z6472,Z2080,Z2080⟩,⟨Z2818,Z7483,Z2818,Z2818⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4710 u56 56) u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1509,Z5822,Z1509,Z1509⟩,⟨(R u43 Z2246 43),(R Z6766 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u45 Z3121 45),(R Z7700 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3464,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1033 84),Z5034,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1755,(R Z6170 u16 16),Z1755,Z1755⟩,⟨(R u113 Z2513 113),(R (R Z7179 u16 16) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3680,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1196 87),(R Z5490 u56 56),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1964,Z6350,Z1964,Z1964⟩,⟨(R u113 Z2712 113),(R (R Z7353 u16 16) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4039 u60 60) u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1371,Z5759,Z1371,Z1371⟩,⟨Z2097,Z6546,Z2097,Z2097⟩,⟨Z2872,Z7542,Z2872,Z2872⟩⟩,⟨⟨Z808,(R Z4809 u56 56),Z808,Z808⟩,⟨(R (R Z1545 u14 14) u26 26),(R (R Z5851 u60 60) u124 124),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u45 Z2312 45),Z6802,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3174 64),(R Z7776 u94 94),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3260 u128 128),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4872 u56 56),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1605,Z5960,Z1605,Z1605⟩,⟨(R u45 Z2334 45),(R Z6852 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3525,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u87 Z1084 87),Z5257,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u107 Z1819 107),(R Z6236 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2550 113),Z7231,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u70 Z383 70),Z3760,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u87 Z1237 87),Z5671,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2018,Z6410,Z2018,Z2018⟩,⟨Z2769,Z7418,Z2769,Z2769⟩⟩,⟨⟨Z608,Z4562,Z608,Z608⟩,⟨(R (R Z1434 u20 20) u26 26),(R (R Z5780 u60 60) u124 124),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨Z2204,Z6604,Z2204,Z2204⟩,⟨(R u113 Z2930 113),Z7606,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3326,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z960 u20 20),(R (R Z4902 u60 60) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1627,Z6002,Z1627,Z1627⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7044 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3585,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1128,(R Z5288 u56 56),Z1128,Z1128⟩,⟨Z1864,(R Z6276 u16 16),Z1864,Z1864⟩,⟨(R u113 Z2602 113),(R Z7300 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3813,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1281 90),(R (R Z5714 u60 60) u124 124),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2053,Z6442,Z2053,Z2053⟩,⟨Z2785,(R Z7457 u94 94),Z2785,Z2785⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4610 u60 60) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1468,(R Z5807 u56 56),Z1468,Z1468⟩,⟨(R u107 Z2233 107),Z6692,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2999,(R Z7656 u94 94),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3415,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1021 84),Z5014,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1675 u94 94) u128 128),Z6124,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u49 Z2492 49),Z7112,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z305,Z3635,Z305,Z305⟩,⟨(R u87 Z1184 87),(R (R Z5310 u60 60) u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1888,(R Z6314 u94 94),Z1888,Z1888⟩,⟨(R u84 Z2661 84),(R Z7330 u16 16),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3854,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1349 90),Z5745,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2084,Z6480,Z2084,Z2084⟩,⟨(R u87 Z2822 87),Z7497,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z750,(R (R Z4724 u60 60) u124 124),Z750,Z750⟩,⟨(R Z1515 u94 94),Z5830,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2269 107),(R Z6773 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3141 109),(R Z7734 u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨Z148,Z3489,Z148,Z148⟩,⟨(R u84 Z1037 84),Z5041,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1770,Z6182,Z1770,Z1770⟩,⟨(R u113 Z2517 113),Z7199,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z344,Z3688,Z344,Z344⟩,⟨(R u87 Z1200 87),(R (R Z5496 u60 60) u124 124),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u70 Z1973 70),Z6364,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u113 Z2719 113),(R (R Z7363 u16 16) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4207,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1386,(R Z5764 u56 56),Z1386,Z1386⟩,⟨Z2101,(R Z6572 u94 94),Z2101,Z2101⟩,⟨Z2879,Z7570,Z2879,Z2879⟩⟩,⟨⟨Z813,Z4844,Z813,Z813⟩,⟨Z1576,Z5856,Z1576,Z1576⟩,⟨(R u109 Z2316 109),Z6810,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3205 u128 128),(R Z7780 u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3267 64),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z905 u20 20) u26 26),(R Z4879 u56 56),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨(R u87 Z1609 87),Z5970,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2357 109),Z6857,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3548,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1097,(R (R Z5265 u60 60) u124 124),Z1097,Z1097⟩,⟨Z1833,(R Z6246 u16 16),Z1833,Z1833⟩,⟨(R u113 Z2554 113),Z7235,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u70 Z390 70),Z3765,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1242,Z5692,Z1242,Z1242⟩,⟨Z2026,Z6418,Z2026,Z2026⟩,⟨Z2773,Z7427,Z2773,Z2773⟩⟩,⟨⟨Z615,Z4570,Z615,Z615⟩,⟨(R u90 Z1440 90),(R Z5784 u56 56),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2214 43),Z6618,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z2968 u26 26) u60 60),Z7618,(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 (R u84 Z969 84) 87),Z4935,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨(R u64 Z1634 64),Z6014,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7060 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3598,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u70 Z1137 70),(R (R Z5295 u60 60) u124 124),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1874,(R Z6284 u16 16),Z1874,Z1874⟩,⟨(R u113 Z2612 113),(R Z7307 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z459,Z3818,Z459,Z459⟩,⟨(R u90 Z1287 90),(R (R Z5722 u60 60) u124 124),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2060,Z6454,Z2060,Z2060⟩,⟨Z2804,Z7463,Z2804,Z2804⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4640 u60 60) u124 124),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1477,(R (R (R Z5811 u56 56) u60 60) u124 124),Z1477,Z1477⟩,⟨(R u107 Z2237 107),Z6735,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3041 107),Z7663,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3432,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1025 84),(R (R Z5018 u60 60) u124 124),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6136 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2505 49),(R Z7139 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z325 u23 23),Z3652,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u87 Z1188 87),Z5454,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 Z1904 45),Z6324,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u84 Z2670 84),(R Z7335 u16 16),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3875,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5749 u56 56),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2089,Z6488,Z2089,Z2089⟩,⟨Z2830,(R Z7522 u94 94),Z2830,Z2830⟩⟩,⟨⟨Z773,(R Z4747 u56 56),Z773,Z773⟩,⟨Z1521,(R (R Z5836 u60 60) u124 124),Z1521,Z1521⟩,⟨(R u107 Z2275 107),Z6781,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3150 109),(R Z7738 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3496,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1041 84),(R Z5047 u56 56),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1778,Z6194,Z1778,Z1778⟩,⟨Z2522,Z7215,Z2522,Z2522⟩⟩,⟨⟨Z353,Z3710,Z353,Z353⟩,⟨(R (R (R Z1223 u20 20) u23 23) u56 56),(R (R Z5506 u60 60) u124 124),(R (R (R Z1223 u20 20) u23 23) u56 56),(R (R (R Z1223 u20 20) u23 23) u56 56)⟩,⟨(R u70 Z1982 70),Z6372,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2731,(R (R Z7367 u16 16) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u107 Z558 107),(R Z4355 u56 56),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1393,Z5768,Z1393,Z1393⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6580 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2888 u128 128),(R Z7579 u94 94),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u78 Z817 78),Z4854,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1584,(R (R Z5861 u60 60) u124 124),Z1584,Z1584⟩,⟨(R u109 Z2321 109),(R Z6820 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3209 u94 94),(R Z7787 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 (R u84 Z920 84) 90),(R Z4885 u56 56),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1614,Z5980,Z1614,Z1614⟩,⟨(R u109 Z2361 109),Z6867,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u1 Z211 1),Z3555,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1104,Z5270,Z1104,Z1104⟩,⟨Z1850,(R (R Z6258 u16 16) u94 94),Z1850,Z1850⟩,⟨(R u113 Z2558 113),(R Z7258 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u70 Z394 70),Z3793,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1254,(R (R Z5705 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2043,Z6426,Z2043,Z2043⟩,⟨Z2777,Z7432,Z2777,Z2777⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4578 u60 60) u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1445,Z5788,Z1445,Z1445⟩,⟨(R u43 Z2223 43),Z6640,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2978,Z7628,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3382,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z980 87),(R (R Z4963 u60 60) u124 124),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u64 Z1643 64),Z6102,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2479,Z7069,Z2479,Z2479⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3608,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨(R u87 Z1176 87),Z5301,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1880,Z6296,Z1880,Z1880⟩,⟨Z2626,(R Z7320 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R Z483 u26 26),Z3825,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1335 90),Z5733,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2072 u56 56),Z6464,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R (R Z2812 u23 23) u56 56),Z7474,(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R (R Z4682 u60 60) u124 124),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1503,Z5818,Z1503,Z1503⟩,⟨(R u107 Z2241 107),Z6752,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3047 u124 124),Z7674,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3439,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1029 84),(R Z5025 u56 56),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1742,Z6146,Z1742,Z1742⟩,⟨(R u113 Z2509 113),(R Z7143 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3671,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1192 87),(R Z5469 u56 56),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 Z1931 109),Z6332,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2682 49),(R Z7339 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z512,Z4012,Z512,Z512⟩,⟨Z1360,Z5755,Z1360,Z1360⟩,⟨Z2093,Z6524,Z2093,Z2093⟩,⟨Z2834,(R Z7534 u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u78 Z804 78),Z4779,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R Z5844 u60 60) u124 124),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 Z2299 45),Z6789,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3162 64),(R Z7771 u94 94),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3503,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1065 u23 23),(R (R Z5054 u60 60) u124 124),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1782,Z6208,Z1782,Z1782⟩,⟨(R u49 Z2526 49),Z7220,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z372,Z3719,Z372,Z372⟩,⟨(R u87 (R u84 Z1228 84) 87),Z5657,(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨(R u70 Z1988 70),Z6384,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2756 u56 56),(R Z7385 u16 16),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z579,(R (R Z4359 u60 60) u124 124),Z579,Z579⟩,⟨Z1407,Z5772,Z1407,Z1407⟩,⟨Z2176,(R Z6586 u94 94),Z2176,Z2176⟩,⟨(R Z2892 u128 128),(R Z7597 u94 94),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z822,Z4859,Z822,Z822⟩,⟨(R Z1593 u23 23),(R Z5865 u56 56),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u109 Z2325 109),Z6833,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3220 64),(R Z7792 u94 94),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3252,Z7812,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4866,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1601,(R Z5871 u56 56),Z1601,Z1601⟩,⟨(R u45 Z2330 45),(R Z6849 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u84 Z177 84),Z3521,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u87 Z1072 87),Z5251,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u43 Z1802 43),Z6220,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2531 49),Z7228,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u70 Z380 70),Z3756,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u87 (R u84 Z1234 84) 87),Z5667,(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨Z2006,Z6402,Z2006,Z2006⟩,⟨Z2763,(R Z7414 u94 94),Z2763,Z2763⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4542 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1412,Z5777,Z1412,Z1412⟩,⟨Z2201,(R Z6594 u94 94),Z2201,Z2201⟩,⟨(R u113 Z2921 113),(R Z7602 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3323,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z957 u20 20) u23 23),(R (R (R Z4898 u56 56) u60 60) u124 124),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1621,(R Z5996 u94 94),Z1621,Z1621⟩,⟨Z2382,Z6874,Z2382,Z2382⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3581,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u70 Z1124 70),Z5276,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1859,(R Z6270 u16 16),Z1859,Z1859⟩,⟨(R u49 Z2587 49),(R Z7294 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3800,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1278 u26 26),Z5711,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2049,Z6436,Z2049,Z2049⟩,⟨Z2782,(R Z7454 u94 94),Z2782,Z2782⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4596,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u84 Z1456 84),(R (R Z5799 u60 60) u124 124),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u107 Z2229 107),Z6676,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u90 Z2991 90),(R Z7653 u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3399,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z1018 84),(R (R Z5009 u60 60) u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1672 u94 94),Z6118,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R Z2486 u128 128),Z7101,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z300,Z3620,Z300,Z300⟩,⟨(R u87 Z1181 87),(R (R (R Z5307 u56 56) u60 60) u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1885,Z6308,Z1885,Z1885⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z7326 u16 16),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3847,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1343 90),(R (R Z5740 u60 60) u124 124),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2081,Z6474,Z2081,Z2081⟩,⟨Z2819,Z7484,Z2819,Z2819⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4711 u56 56) u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1510,(R (R Z5825 u60 60) u124 124),Z1510,Z1510⟩,⟨(R u43 Z2247 43),(R Z6767 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3134 109),(R Z7701 u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3465,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1034 84),Z5035,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1756,(R Z6172 u16 16),Z1756,Z1756⟩,⟨(R u113 Z2514 113),(R Z7184 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z341,Z3682,Z341,Z341⟩,⟨(R u87 Z1197 87),(R (R Z5491 u60 60) u124 124),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z1965 u6 6),Z6352,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2713 113),(R Z7354 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4040 u60 60) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1378,Z5760,Z1378,Z1378⟩,⟨Z2098,Z6548,Z2098,Z2098⟩,⟨Z2873,Z7548,Z2873,Z2873⟩⟩,⟨⟨Z809,(R (R Z4810 u60 60) u124 124),Z809,Z809⟩,⟨Z1572,(R Z5853 u56 56),Z1572,Z1572⟩,⟨(R u109 Z2313 109),Z6806,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3176,(R Z7777 u94 94),Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3261 u128 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4873 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u87 Z1606 87),Z5964,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2335 45),(R Z6853 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u84 Z184 84),Z3545,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1093,Z5258,Z1093,Z1093⟩,⟨(R u107 Z1827 107),(R Z6240 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2551 113),Z7232,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z384,Z3761,Z384,Z384⟩,⟨(R u84 Z1238 84),(R (R Z5677 u60 60) u124 124),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2020,Z6412,Z2020,Z2020⟩,⟨Z2770,Z7419,Z2770,Z2770⟩⟩,⟨⟨Z612,Z4564,Z612,Z612⟩,⟨(R (R (R Z1435 u20 20) u26 26) u60 60),Z5781,(R (R (R Z1435 u20 20) u26 26) u60 60),(R (R (R Z1435 u20 20) u26 26) u60 60)⟩,⟨Z2206,Z6610,Z2206,Z2206⟩,⟨(R u113 Z2937 113),Z7607,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3328,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z962 u23 23),Z4903,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u64 Z1629 64),Z6006,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7055 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3586,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u70 Z1131 70),(R (R Z5289 u60 60) u124 124),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1869,(R Z6278 u16 16),Z1869,Z1869⟩,⟨(R u113 Z2603 113),(R Z7301 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3814,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1283 90),Z5715,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2054,Z6444,Z2054,Z2054⟩,⟨Z2786,(R Z7458 u94 94),Z2786,Z2786⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4611 u60 60) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1469,(R (R Z5808 u60 60) u124 124),Z1469,Z1469⟩,⟨(R u107 Z2234 107),Z6694,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3016 43),(R Z7657 u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3417,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1022 84),Z5015,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1676 u128 128),Z6130,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u49 Z2495 49),(R Z7128 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z309,Z3637,Z309,Z309⟩,⟨(R u87 Z1185 87),(R (R Z5311 u60 60) u124 124),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1889,(R Z6316 u94 94),Z1889,Z1889⟩,⟨(R u84 Z2664 84),(R Z7332 u16 16),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u78 Z498 78),Z3861,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1353 90),Z5746,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2085,Z6482,Z2085,Z2085⟩,⟨(R u87 Z2823 87),(R Z7503 u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z758,(R (R Z4726 u60 60) u124 124),Z758,Z758⟩,⟨(R Z1516 u94 94),Z5831,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2270 107),(R Z6775 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3143 109),(R Z7735 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z154,Z3491,Z154,Z154⟩,⟨(R u84 Z1038 84),(R (R Z5044 u60 60) u124 124),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1772,Z6184,Z1772,Z1772⟩,⟨(R u113 Z2518 113),Z7202,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3691,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1201,(R (R Z5500 u60 60) u124 124),Z1201,Z1201⟩,⟨(R u70 Z1976 70),(R Z6366 u94 94),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u113 Z2720 113),(R (R Z7364 u16 16) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4216,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1387,(R (R Z5765 u60 60) u124 124),Z1387,Z1387⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6574 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2882,Z7572,Z2882,Z2882⟩⟩,⟨⟨(R u78 Z814 78),(R (R Z4846 u60 60) u124 124),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1578,(R (R (R Z5857 u56 56) u60 60) u124 124),Z1578,Z1578⟩,⟨(R u109 Z2317 109),Z6812,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7782 u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3268 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z906 u20 20),(R (R Z4880 u60 60) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1611,Z5972,Z1611,Z1611⟩,⟨(R u109 Z2358 109),Z6858,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z189,Z3550,Z189,Z189⟩,⟨Z1099,Z5267,Z1099,Z1099⟩,⟨Z1837,(R Z6248 u16 16),Z1837,Z1837⟩,⟨(R u113 Z2555 113),(R Z7239 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u70 Z391 70),Z3767,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u84 Z1244 84),(R (R Z5699 u60 60) u124 124),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2032,Z6420,Z2032,Z2032⟩,⟨Z2774,Z7428,Z2774,Z2774⟩⟩,⟨⟨Z616,Z4572,Z616,Z616⟩,⟨(R u90 (R u84 Z1441 84) 90),(R Z5785 u56 56),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u43 Z2216 43),Z6620,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z2970 u26 26) u60 60),Z7619,(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3353,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z970 84),Z4936,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1636,Z6016,Z1636,Z1636⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7061 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3599,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u70 Z1140 70),Z5296,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1875,(R Z6286 u16 16),Z1875,Z1875⟩,⟨(R u113 Z2613 113),(R Z7308 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z463,Z3820,Z463,Z463⟩,⟨(R u90 Z1290 90),(R Z5728 u56 56),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2062,Z6456,Z2062,Z2062⟩,⟨(R (R Z2809 u23 23) u56 56),Z7464,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R (R Z4662 u60 60) u124 124),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1489,(R (R Z5814 u60 60) u124 124),Z1489,Z1489⟩,⟨(R u107 Z2238 107),(R Z6739 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3042 107),Z7667,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3433,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1026 84),Z5019,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6140,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2506 113),(R Z7140 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3653,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1189 87),Z5458,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 Z1918 109),Z6326,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u84 Z2673 84),(R Z7336 u16 16),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u78 Z503 78),Z3881,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1357 90),(R (R Z5750 u60 60) u124 124),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2090,(R Z6498 u94 94),Z2090,Z2090⟩,⟨(R u87 Z2831 87),(R Z7531 u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z774,(R (R Z4748 u60 60) u124 124),Z774,Z774⟩,⟨Z1523,Z5837,Z1523,Z1523⟩,⟨(R u107 Z2277 107),(R Z6784 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3151 109),Z7748,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3498,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1051,(R (R Z5048 u60 60) u124 124),Z1051,Z1051⟩,⟨Z1779,(R Z6198 u94 94),Z1779,Z1779⟩,⟨(R u49 Z2523 49),Z7216,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z359,Z3712,Z359,Z359⟩,⟨(R (R (R Z1224 u20 20) u23 23) u56 56),(R (R Z5507 u60 60) u124 124),(R (R (R Z1224 u20 20) u23 23) u56 56),(R (R (R Z1224 u20 20) u23 23) u56 56)⟩,⟨(R u70 Z1984 70),Z6376,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2734,(R (R Z7368 u16 16) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z559,(R Z4356 u56 56),Z559,Z559⟩,⟨Z1397,Z5769,Z1397,Z1397⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6582 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2889,Z7584,Z2889,Z2889⟩⟩,⟨⟨(R u78 Z818 78),(R (R Z4856 u60 60) u124 124),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1585,Z5862,Z1585,Z1585⟩,⟨(R u109 Z2322 109),Z6823,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3210 u94 94) u128 128),(R Z7788 u94 94),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 (R u84 Z923 84) 90),(R (R Z4886 u60 60) u124 124),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R u87 Z1615 87),Z5982,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6869,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3557,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1106,Z5271,Z1106,Z1106⟩,⟨Z1852,(R (R Z6260 u16 16) u94 94),Z1852,Z1852⟩,⟨Z2574,(R Z7259 u94 94),Z2574,Z2574⟩⟩,⟨⟨(R u70 Z395 70),Z3794,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1267,(R (R Z5706 u60 60) u124 124),Z1267,Z1267⟩,⟨Z2044,Z6428,Z2044,Z2044⟩,⟨Z2778,(R Z7435 u94 94),Z2778,Z2778⟩⟩,⟨⟨(R u45 Z637 45),(R (R Z4580 u60 60) u124 124),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u84 Z1447 84),(R Z5792 u56 56),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u43 Z2225 43),Z6648,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u90 Z2979 90),(R Z7634 u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3388,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u87 Z981 87),Z4993,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R Z1646 u16 16),(R Z6108 u16 16),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2482 u128 128),(R Z7073 u94 94),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3609,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u87 Z1177 87),Z5302,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1881,Z6298,Z1881,Z1881⟩,⟨Z2628,(R Z7321 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3830,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1336 90),(R Z5734 u56 56),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2076,Z6466,Z2076,Z2076⟩,⟨Z2815,Z7475,Z2815,Z2815⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R Z4684 u60 60) u124 124),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1505,(R Z5819 u56 56),Z1505,Z1505⟩,⟨Z2242,(R Z6755 u94 94),Z2242,Z2242⟩,⟨Z3105,Z7678,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3460,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1030 84),(R (R Z5026 u60 60) u124 124),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1748,Z6148,Z1748,Z1748⟩,⟨(R u113 Z2510 113),Z7152,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z333,Z3672,Z333,Z333⟩,⟨(R u87 Z1193 87),(R (R Z5470 u60 60) u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1939,Z6334,Z1939,Z1939⟩,⟨(R u49 Z2688 49),(R Z7340 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z519 43),Z4030,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1361,Z5756,Z1361,Z1361⟩,⟨Z2094,(R Z6534 u94 94),Z2094,Z2094⟩,⟨Z2867,(R Z7535 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u78 Z805 78),(R Z4780 u56 56),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R Z1541 u26 26),(R (R (R Z5847 u56 56) u60 60) u124 124),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u45 Z2301 45),Z6793,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 Z3169 64),(R Z7772 u94 94),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3505,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1067,(R (R Z5055 u60 60) u124 124),Z1067,Z1067⟩,⟨Z1784,Z6210,Z1784,Z1784⟩,⟨(R u49 Z2527 49),Z7221,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z3724,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨(R u87 Z1229 87),Z5658,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u70 Z1989 70),Z6386,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R Z2757 u56 56),(R Z7388 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4360 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1408,Z5773,Z1408,Z1408⟩,⟨Z2177,(R Z6587 u94 94),Z2177,Z2177⟩,⟨Z2893,(R Z7598 u94 94),Z2893,Z2893⟩⟩,⟨⟨Z828,Z4860,Z828,Z828⟩,⟨(R Z1594 u23 23),(R (R Z5866 u60 60) u124 124),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2326 109),(R Z6839 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3229,(R Z7794 u94 94),Z3229,Z3229⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38279 ok38279)
