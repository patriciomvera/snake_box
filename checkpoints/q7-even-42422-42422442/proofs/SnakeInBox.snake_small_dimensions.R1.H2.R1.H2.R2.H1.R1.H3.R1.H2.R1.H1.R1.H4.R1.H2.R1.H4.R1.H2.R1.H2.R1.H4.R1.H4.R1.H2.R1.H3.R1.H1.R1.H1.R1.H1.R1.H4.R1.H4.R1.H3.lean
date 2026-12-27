import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s27376 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3375473) (lf 90119) (lf 90119)) (node (lf 8412490009117514285188) (lf 10200776728) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928820162573) (lf 113261912113206) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846250155) (lf 801737501433020464) (lf 16846250155) (lf 16846250155))) (node (node (lf 756688309946753156) (lf 1144003925751349272) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 7315234829) (lf 8265069170114444247064) (lf 7315234829) (lf 7315234829)) (node (lf 1008921229322190992) (lf 9371954895824997842998) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712114405) (lf 8560226090190170095654) (lf 16712114405) (lf 16712114405))) (node (node (lf 79724190736521) (lf 16107724912) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653868811560468630) (lf 1008911876090232860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 76974940848136) (lf 680011) (lf 680011)) (lf 1148555360443678942)) (node (node (lf 1269787) (lf 9150269686876188377104) (lf 1269787) (lf 1269787)) (node (lf 140200551866527) (lf 8265069173412979130398) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892515) (lf 792710507479302156) (lf 1892515) (lf 1892515)) (lf 3309885))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 8855148807692109463576) (lf 26940786647049) (lf 26940786647049)) (node (lf 990906280989720716) (lf 116561118134336) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 140203907735787) (lf 1044949473497514064) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 42334217707533) (lf 116561319460892) (lf 42334217707533) (lf 42334217707533)) (node (lf 62126769446953) (lf 1008893184392282140) (lf 62126769446953) (lf 62126769446953)) (node (lf 134704470204565) (lf 9150539925943575281722) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130791) (lf 1044928579286925354) (lf 16712130791) (lf 16712130791))) (node (node (lf 97317584773257) (lf 1008908582051905594) (lf 97317584773257) (lf 97317584773257)) (node (lf 12953395353) (lf 1080980466318344220) (lf 12953395353) (lf 12953395353)) (node (lf 1728667) (lf 8560027915313891016712) (lf 1728667) (lf 1728667)) (lf 3293453)) (node (node (lf 10551960982613777399822) (lf 8855148803294062952464) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 581699) (lf 123156577386536) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 134149814779916) (lf 16443580645) (lf 16443580645)) (lf 3539273))) (node (node (node (lf 13221798021) (lf 878288798419763216) (lf 13221798021) (lf 13221798021)) (node (lf 15637815465) (lf 113259898847256) (lf 15637815465) (lf 15637815465)) (node (lf 1712209) (lf 131955623329876) (lf 1712209) (lf 1712209)) (node (lf 62129856946225) (lf 6494019616045590200356) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 918828891648401540) (lf 11275624488) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1080969475564863632) (lf 837764092583575580) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 2023641) (lf 9371873836529263165504) (lf 2023641) (lf 2023641)) (node (lf 136905775554793) (lf 1071953475720282160) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 46731190542357) (lf 1080969471201927232) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001260109995) (lf 94568603549726) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810645) (lf 8560226073697495678984) (lf 1810645) (lf 1810645)) (lf 3522845)) (node (node (lf 106113677910161) (lf 131951059927056) (lf 106113677910161) (lf 106113677910161)) (node (lf 8412670172895966150788) (lf 9371783751342576058408) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911047) (lf 747685509006147604) (lf 16040911047) (lf 16040911047)) (lf 3359063))) (node (node (node (lf 1677795333) (lf 10201096216) (lf 1677795333) (lf 1677795333)) (node (lf 59926672416811) (lf 7822257240352062128152) (lf 59926672416811) (lf 59926672416811)) (node (lf 62127843418129) (lf 7527136373262611120182) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507124957360) (lf 8560172045895129923620) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 927820697673220230) (lf 12214255651) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 2007205) (lf 918834384642424860) (lf 2007205) (lf 2007205)) (node (lf 8120967257) (lf 9371954912317672259668) (lf 8120967257) (lf 8120967257)) (node (lf 17114816699) (lf 1044949470007853136) (lf 17114816699) (lf 17114816699))) (node (node (lf 10671546515) (lf 1144030866671910996) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956091) (lf 9371765731446508404766) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709890896033) (lf 1044923083876270092) (lf 123709890896033) (lf 123709890896033)) (lf 3326247)) (node (node (lf 417827) (lf 8855301925681393827856) (lf 417827) (lf 417827)) (node (lf 12101460473105837752328) (lf 102266124582956) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 132506789388457) (lf 792723705108496420) (lf 132506789388457) (lf 132506789388457)) (lf 3539297)))) (node (node (node (node (lf 1335429) (lf 3506545) (lf 1335429) (lf 1335429)) (node (lf 819747502366670982) (lf 918817891967795224) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 100344827939109294114947084) (lf 136351656640566) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 1044931881311469616) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9597722763) (lf 107213658325020) (lf 9597722763) (lf 9597722763)) (node (lf 97318390243469) (lf 8855446045267516456984) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898653840) (lf 7822284280641524072506) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16443547861) (lf 792727000153718826) (lf 16443547861) (lf 16443547861))) (node (node (lf 88520417992841) (lf 878304194132918326) (lf 88520417992841) (lf 88520417992841)) (node (lf 2039991) (lf 927853678659469340) (lf 2039991) (lf 2039991)) (node (lf 614427) (lf 8781316786604770230280) (lf 614427) (lf 614427)) (lf 9408965512754617893054)) (node (node (lf 2080595979) (lf 9663905808) (lf 2080595979) (lf 2080595979)) (node (lf 1144019871287689374) (lf 8855446048566051340318) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1990851) (lf 104463000387596) (lf 1990851) (lf 1990851)) (lf 3408193))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 10920940892388331929608) (lf 6862945483724127797272) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 100949364644900102929465414) (lf 139650862661696) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735759) (lf 1071984265401319528) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 81000834017453136196747268) (lf 136350381572124) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 106114751766697) (lf 11274616860) (lf 106114751766697) (lf 106114751766697)) (node (lf 9003002017000365523092) (lf 9371954898024021098554) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783975) (lf 801737497943359536) (lf 17114783975) (lf 17114783975))) (node (node (lf 6493974569610265067656) (lf 1144021520219095098) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1531963) (lf 1117015860944044060) (lf 1531963) (lf 1531963)) (node (lf 9224371956932425629850) (lf 6567788562548890320904) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3457297)) (node (node (lf 88521357615247) (lf 7822176171160722800656) (lf 88521357615247) (lf 88521357615247)) (node (lf 1613893) (lf 7084369471799921393704) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 1071944681774759950) (lf 16443547813) (lf 16443547813)) (lf 3457357))) (node (node (node (lf 2617319431) (lf 13087408144) (lf 2617319431) (lf 2617319431)) (node (lf 10994736881380184383522) (lf 136349643374616) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 44535523155985) (lf 136354475212896) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129722695761) (lf 93469494558756) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 43432789794823) (lf 918841537642201128) (lf 43432789794823) (lf 43432789794823)) (node (lf 11289920815357025861650) (lf 12214255644) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728663) (lf 8855446067257749012544) (lf 1728663) (lf 1728663)) (node (lf 1121531563521933528) (lf 855781792983531570) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14295441557) (lf 927853686511222860) (lf 14295441557) (lf 14295441557)) (node (lf 1126004372998013082) (lf 116558836432926) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1040479) (lf 127552476479496) (lf 1040479) (lf 1040479)) (lf 3473695)) (node (node (lf 123705863905425) (lf 8264961079325340647440) (lf 123705863905425) (lf 123705863905425)) (node (lf 15503843527) (lf 8855301938875533361192) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 1044923084413141012) (lf 1908841) (lf 1908841)) (lf 3539287))) (node (node (node (lf 2751668233) (lf 878304192119652376) (lf 2751668233) (lf 2751668233)) (node (lf 3020251149) (lf 9371783742546483036184) (lf 3020251149) (lf 3020251149)) (node (lf 62128917192721) (lf 8855301946572114755638) (lf 62128917192721) (lf 62128917192721)) (node (lf 132506722107568) (lf 8781695104366632828964) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1187857) (lf 13087752250) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 1080963973643681820) (lf 1499191) (lf 1499191)) (node (lf 8120901657) (lf 9372063014101892137072) (lf 8120901657) (lf 8120901657)) (node (lf 2048244) (lf 1071971067906326608) (lf 2048244) (lf 2048244))) (node (node (lf 1253401) (lf 1144037463741677664) (lf 1253401) (lf 1253401)) (node (lf 34638576148511) (lf 8855274911780210950174) (lf 34638576148511) (lf 34638576148511)) (node (lf 1013431976714764448) (lf 6567779557548658819084) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3244337)) (node (node (lf 1466531) (lf 9371864802941729341456) (lf 1466531) (lf 1466531)) (node (lf 5302231115) (lf 116559775957036) (lf 5302231115) (lf 5302231115)) (node (lf 1080992019110461608) (lf 11007164452) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3260771)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 1080947480969052184) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510062301381) (lf 113262180548666) (lf 121510062301381) (lf 121510062301381)) (node (lf 13429720636300764741676) (lf 11812470832) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 11476787339) (lf 1597468) (lf 11476787339) (lf 11476787339)) (node (lf 96768634470540) (lf 9372026936926361485336) (lf 96768634470540) (lf 96768634470540)) (node (lf 1728707) (lf 9371810782835944980538) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 801734199408476202) (lf 2023543) (lf 2023543))) (node (node (lf 114909770817679) (lf 954870335600754742) (lf 114909770817679) (lf 114909770817679)) (node (lf 16711606441) (lf 1117004865827602460) (lf 16711606441) (lf 16711606441)) (node (lf 1810643) (lf 792721504474628104) (lf 1810643) (lf 1810643)) (lf 3285391)) (node (node (lf 12550660251) (lf 927820693310242832) (lf 12550660251) (lf 12550660251)) (node (lf 4362592305) (lf 9372062969021915398174) (lf 4362592305) (lf 4362592305)) (node (lf 7852597349) (lf 936825695555420172) (lf 7852597349) (lf 7852597349)) (lf 3522881))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (node (lf 15637749927) (lf 9150341748868272947224) (lf 15637749927) (lf 15637749927)) (node (lf 131405666967695) (lf 131955086458956) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144046262788374758) (lf 15973220462) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 95117487743109) (lf 819744752982736926) (lf 95117487743109) (lf 95117487743109)) (node (lf 132504104607917) (lf 918826688060915740) (lf 132504104607917) (lf 132504104607917)) (node (lf 680007) (lf 7600977398250670227520) (lf 680007) (lf 680007)) (node (lf 2039929) (lf 107763951239216) (lf 2039929) (lf 2039929))) (node (node (lf 7674638256168252833928) (lf 927847087293972544) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959840811) (lf 1144050653250650140) (lf 3959840811) (lf 3959840811)) (node (lf 6510321693) (lf 7231889363602151653384) (lf 6510321693) (lf 6510321693)) (lf 3408153)) (node (node (lf 8191075032088930599054) (lf 6862963493724590800912) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681115943859833552900) (lf 8855256902879259574312) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 7674728318260832927758) (lf 7047274535) (lf 7047274535)) (lf 3457359))) (node (node (node (lf 9597689991) (lf 954870333050617872) (lf 9597689991) (lf 9597689991)) (node (lf 837764100167843978) (lf 7527091320773662916632) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 62128917192783) (lf 139654620758136) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510795824) (lf 792723701618835492) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 87420906365067) (lf 1116985077504344104) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308986035) (lf 13825064988) (lf 16308986035) (lf 16308986035)) (node (lf 2023575) (lf 9372062987713613070400) (lf 2023575) (lf 2023575)) (node (lf 8523833403) (lf 114361960628286) (lf 8523833403) (lf 8523833403))) (node (node (lf 2080579607) (lf 1117004870861127756) (lf 2080579607) (lf 2080579607)) (node (lf 4362559517) (lf 139648580960286) (lf 4362559517) (lf 4362559517)) (node (lf 2089183) (lf 78074720927756) (lf 2089183) (lf 2089183)) (lf 3227941)) (node (node (lf 1008894837821472912) (lf 7527109330774125920272) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 7047012421) (lf 8265096200508301541416) (lf 7047012421) (lf 7047012421)) (node (lf 8121032805) (lf 104463537258516) (lf 8121032805) (lf 8121032805)) (lf 3539291))) (node (node (node (lf 84122371432581) (lf 954870333587488792) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941055082509) (lf 8265006119719660945432) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353743) (lf 9150512902146787754038) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007157) (lf 130852890460196) (lf 2007157) (lf 2007157))) (node (node (lf 26939175854089) (lf 13087801408) (lf 26939175854089) (lf 26939175854089)) (node (lf 11437512784544503578646) (lf 918836583665713180) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711950553) (lf 122607358967856) (lf 16711950553) (lf 16711950553)) (node (lf 1999068) (lf 15570141288) (lf 1999068) (lf 1999068))) (node (node (lf 1261056275853262868) (lf 5829855753602429288464) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 106115691405495) (lf 7600923336363444011038) (lf 106115691405495) (lf 106115691405495)) (node (lf 106994141370981130044981282) (lf 747674511205515276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277107)) (node (node (lf 88255274378863047984037892) (lf 9150593946049359642640) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15772278987) (lf 139649520484396) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 11141382182) (lf 1925227) (lf 1925227)) (lf 3178861)))) (node (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 86871619387416) (lf 57727112241189) (lf 57727112241189)) (node (lf 8117504253868195217548) (lf 136351925076026) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438324303) (lf 12751994942) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1155085) (lf 107215269134364) (lf 1155085) (lf 1155085)) (node (lf 35737416605737) (lf 837756396002066460) (lf 35737416605737) (lf 35737416605737)) (node (lf 64327135043605) (lf 7822347331036307374138) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147447) (lf 104465013653546) (lf 8121147447) (lf 8121147447))) (node (node (lf 114908697043081) (lf 1144021519950659638) (lf 114908697043081) (lf 114908697043081)) (node (lf 2040001) (lf 1080977167783411740) (lf 2040001) (lf 2040001)) (node (lf 2056415) (lf 10738532360) (lf 2056415) (lf 2056415)) (lf 3547567)) (node (node (lf 10478164980977407000588) (lf 1143993478645252112) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953460897) (lf 105564391079976) (lf 12953460897) (lf 12953460897)) (node (lf 7315693605) (lf 8781695091172493295628) (lf 7315693605) (lf 7315693605)) (lf 3408201))) (node (node (node (lf 11074117765) (lf 1597475) (lf 11074117765) (lf 11074117765)) (node (lf 11342749833) (lf 100065759117336) (lf 11342749833) (lf 11342749833)) (node (lf 8191291231262545068174) (lf 123159127523406) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144045712696983758) (lf 8560036937906308562980) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 774698310208405636) (lf 954870333990141982) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030800529) (lf 1116985074618007580) (lf 132503030800529) (lf 132503030800529)) (node (lf 974871) (lf 9371864829330008408128) (lf 974871) (lf 974871)) (node (lf 1693419988264583256) (lf 114361021104176) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 82814444134824463330082835) (lf 1008911880586788928) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105015911276715) (lf 8264898036627138740254) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305045) (lf 8560145008904202862600) (lf 15101305045) (lf 15101305045)) (lf 3522841)) (node (node (lf 8191210140077751713934) (lf 112159850332176) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026937276964839618) (lf 7822257249148155150376) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16577798375) (lf 8781695092272004923406) (lf 16577798375) (lf 16577798375)) (lf 3391829))) (node (node (node (lf 13356032135) (lf 107212584484888) (lf 13356032135) (lf 13356032135)) (node (lf 1053944578863022218) (lf 9371765728147973521432) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7583965261) (lf 7822257256844736544822) (lf 7583965261) (lf 7583965261)) (node (lf 132507192074417) (lf 801730900873592868) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 113810124955787) (lf 878304193461829676) (lf 113810124955787) (lf 113810124955787)) (node (lf 1466517) (lf 16643981340) (lf 1466517) (lf 1466517)) (node (lf 729173) (lf 9150539936938691559502) (lf 729173) (lf 729173)) (node (lf 2056427) (lf 1044942872938086468) (lf 2056427) (lf 2056427))) (node (node (lf 10268893331) (lf 954876383787122766) (lf 10268893331) (lf 10268893331)) (node (lf 173726729863196) (lf 7600878300367170224158) (lf 173726729863196) (lf 173726729863196)) (node (lf 12986944728738600517712) (lf 738678309214519308) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162407)) (node (node (lf 1008911880453030032) (lf 9150422809263519252496) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 5436383241) (lf 9371954888128416448552) (lf 5436383241) (lf 5436383241)) (node (lf 8121032745) (lf 127553281785876) (lf 8121032745) (lf 8121032745)) (lf 3440993))) (node (node (node (lf 684626317392527492) (lf 1080947480969109528) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59926672416781) (lf 7600977376260437671960) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085556881) (lf 9150539923744552026166) (lf 123709085556881) (lf 123709085556881)) (node (lf 1675403390463279188) (lf 96768163708966) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10035389073414974177288) (lf 15033172003) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12282388647) (lf 1116994970222805020) (lf 12282388647) (lf 12282388647)) (node (lf 761939) (lf 1826976) (lf 761939) (lf 761939)) (lf 14093884496544365527102)) (node (node (lf 10268876937) (lf 7526956208386795044880) (lf 10268876937) (lf 10268876937)) (node (lf 140200686117047) (lf 7822338308443889827870) (lf 140200686117047) (lf 140200686117047)) (node (lf 1876131) (lf 7674611223571009454092) (lf 1876131) (lf 1876131)) (lf 3506487)) (node (node (lf 95119098552453) (lf 9372062961325334003728) (lf 95119098552453) (lf 95119098552453)) (node (lf 59928551710789) (lf 8265096202707324796972) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960523) (lf 936842191719497770) (lf 7449960523) (lf 7449960523)) (lf 3342701))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 819738698689249304) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 116560447045686) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 855780696961564720) (lf 15772246187) (lf 15772246187))) (node (node (lf 1138699) (lf 1144021517937393688) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 8265096191712208519192) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080978823360118928) (lf 9372062982216054931510) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16712114389) (lf 8781695105466144456742) (lf 16712114389) (lf 16712114389))) (node (node (lf 88520417992845) (lf 16644333688) (lf 88520417992845) (lf 88520417992845)) (node (lf 1581239) (lf 1080969471201902620) (lf 1581239) (lf 1581239)) (node (lf 1007699) (lf 720654014831771656) (lf 1007699) (lf 1007699)) (lf 1148555360443547838)) (node (node (lf 2080612379) (lf 9371630615761105649680) (lf 2080612379) (lf 2080612379)) (node (lf 140200551833759) (lf 8265096195010743402526) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990891) (lf 96766418878476) (lf 1990891) (lf 1990891)) (lf 3326269))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128485) (lf 9150296712871999160344) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695823) (lf 123158187999296) (lf 1695823) (lf 1695823)) (node (lf 132507192090831) (lf 114359947591760) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 42334217805837) (lf 123156241842204) (lf 42334217805837) (lf 42334217805837)) (node (lf 62125695639569) (lf 1080950779503951900) (lf 62125695639569) (lf 62125695639569)) (node (lf 9003002018649834406084) (lf 9371900854828492554298) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130743) (lf 127554758180906) (lf 16712130743) (lf 16712130743))) (node (node (lf 114909770817673) (lf 1008913531397734458) (lf 114909770817673) (lf 114909770817673)) (node (lf 16711688345) (lf 1117009263874179100) (lf 16711688345) (lf 16711688345)) (node (lf 2056395) (lf 8781388844198808289288) (lf 2056395) (lf 2056395)) (lf 3162383)) (node (node (lf 10551960982613777367054) (lf 9150296708473952649232) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1614019) (lf 131952670539816) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 792721504877281294) (lf 15638241477) (lf 15638241477)) (lf 3375437))) (node (node (node (lf 7231862348606289805445) (lf 878296495001272336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104984289417) (lf 116558433779736) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465229) (lf 136353669906516) (lf 5436465229) (lf 5436465229)) (node (lf 62129856913489) (lf 6567806592340562624548) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1171471) (lf 11274838056) (lf 1171471) (lf 1171471)) (node (lf 1080969475564830864) (lf 918828887084204060) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1777815) (lf 8265096213702441074752) (lf 1777815) (lf 1777815)) (node (lf 136905641238745) (lf 11812044848) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10268876947) (lf 1080971125838446656) (lf 10268876947) (lf 10268876947)) (node (lf 855786745484361882) (lf 100066161770526) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810637) (lf 114358336749576) (lf 1810637) (lf 1810637)) (lf 3359007)) (node (node (lf 123705863954577) (lf 136349106503696) (lf 123705863954577) (lf 123705863954577)) (node (lf 1630279) (lf 7527136365566029725736) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 792721505279934484) (lf 16040911015) (lf 16040911015)) (lf 3424599))) (node (node (node (lf 22541666230281) (lf 13087473688) (lf 22541666230281) (lf 22541666230281)) (node (lf 3020251173) (lf 8264979098121896673304) (lf 3020251173) (lf 3020251173)) (node (lf 7584096337) (lf 7600923349557583544374) (lf 7584096337) (lf 7584096337)) (node (lf 1085498367650955440) (lf 8560226089090658467876) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 927828394321764490) (lf 12214362166) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 2007189) (lf 927841584031383580) (lf 2007189) (lf 2007189)) (node (lf 6510288921) (lf 9372026969911710318676) (lf 6510288921) (lf 6510288921)) (node (lf 16846315707) (lf 8781695128555888640080) (lf 16846315707) (lf 16846315707))) (node (node (lf 10671546503) (lf 1080987066810892384) (lf 10671546503) (lf 10671546503)) (node (lf 35738356211743) (lf 7084387480700872769566) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709622460577) (lf 10738565132) (lf 123709622460577) (lf 123709622460577)) (lf 3457321)) (node (node (lf 1351843) (lf 9371810759746200797200) (lf 1351843) (lf 1351843)) (node (lf 12101532535097922191368) (lf 105564659515436) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 136905372803241) (lf 936838893184614436) (lf 136905372803241) (lf 136905372803241)) (lf 3162467)))) (node (node (node (node (lf 1597573) (lf 3178869) (lf 1597573) (lf 1597573)) (node (lf 1035927981128999074) (lf 927825091356753944) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 100344827939107644646129676) (lf 139650191573046) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13429734148749317144620) (lf 96767761547312) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10403029131) (lf 107213926793244) (lf 10403029131) (lf 10403029131)) (node (lf 792728653582860428) (lf 9150593950447406153752) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 696403) (lf 8265006138411358617658) (lf 696403) (lf 696403)) (node (lf 2007269) (lf 96768432144426) (lf 2007269) (lf 2007269))) (node (node (lf 97316511015049) (lf 864791194952532022) (lf 97316511015049) (lf 97316511015049)) (node (lf 12953510057) (lf 954875276826345500) (lf 12953510057) (lf 12953510057)) (node (lf 1007643) (lf 738678308946083848) (lf 1007643) (lf 1007643)) (lf 3187075)) (node (node (lf 3959676955) (lf 819734300642738192) (lf 3959676955) (lf 3959676955)) (node (lf 1144019871287656606) (lf 9371954882630858309662) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990819) (lf 7674728317161321299980) (lf 1990819) (lf 1990819)) (lf 3440961))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 92919941079177) (lf 7822176175558769311768) (lf 92919941079177) (lf 92919941079177)) (node (lf 100948774286038799349235726) (lf 113263388508236) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203773485263) (lf 15570567272) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 95117487743115) (lf 136352529055772) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390276241) (lf 819747494782369820) (lf 97318390276241) (lf 97318390276241)) (node (lf 729159) (lf 9150666026733141884986) (lf 729159) (lf 729159)) (node (lf 17114783927) (lf 97868346441776) (lf 17114783927) (lf 17114783927))) (node (node (lf 7674638247921714299016) (lf 918839888039215168) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4228341811) (lf 1144037459110920220) (lf 4228341811) (lf 4228341811)) (node (lf 1810525) (lf 8560036922513145774088) (lf 1810525) (lf 1810525)) (lf 3522833)) (node (node (lf 105014166282395) (lf 8264898028930557345808) (lf 105014166282395) (lf 105014166282395)) (node (lf 5704884293) (lf 7527091329569755938856) (lf 5704884293) (lf 5704884293)) (node (lf 15369543845) (lf 10738581518) (lf 15369543845) (lf 15369543845)) (lf 3359055))) (node (node (node (lf 2617368583) (lf 878301992559493136) (lf 2617368583) (lf 2617368583)) (node (lf 10994736873683535806474) (lf 139648178307096) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6510223439) (lf 139653010145376) (lf 6510223439) (lf 6510223439)) (node (lf 62129722695729) (lf 6567833613938326896676) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 81605370651179753903570950) (lf 954870334661230632) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12550856883) (lf 12482723868) (lf 12550856883) (lf 12550856883)) (node (lf 1826967) (lf 9150593972437638709312) (lf 1826967) (lf 1826967)) (node (lf 2056315) (lf 8560226096787239862322) (lf 2056315) (lf 2056315))) (node (node (lf 14295408773) (lf 954875282128011340) (lf 14295408773) (lf 14295408773)) (node (lf 1126002723126591642) (lf 123155906297886) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778271) (lf 9127690248) (lf 778271) (lf 778271)) (lf 3490079)) (node (node (lf 123708011454617) (lf 9150404794865009737744) (lf 123708011454617) (lf 123708011454617)) (node (lf 13893165191) (lf 9371810772940340330536) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642343) (lf 10738630676) (lf 66528037642343) (lf 66528037642343)) (lf 3359067))) (node (node (node (lf 79790579942186610048679940) (lf 878307490654584856) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7315234859) (lf 7527136356769936703512) (lf 7315234859) (lf 7315234859)) (node (lf 123709085573325) (lf 9371810780636921724982) (lf 123709085573325) (lf 123709085573325)) (node (lf 7852679219) (lf 127554355527716) (lf 7852679219) (lf 7852679219))) (node (node (lf 9346855575561) (lf 12885426211) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638307680295) (lf 1116992771199516700) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272277) (lf 1044909887320645640) (lf 15101272277) (lf 15101272277)) (node (lf 16779215068) (lf 13959528528) (lf 16779215068) (lf 16779215068))) (node (node (lf 13745439023113) (lf 1117024662070427760) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823216705591) (lf 9150422816960100646942) (lf 69823216705591) (lf 69823216705591)) (node (lf 1013431976714698912) (lf 8560027917512914272268) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3326257)) (node (node (lf 1351717) (lf 8855364976076177129488) (lf 1351717) (lf 1351717)) (node (lf 13893214411) (lf 123156845821996) (lf 13893214411) (lf 13893214411)) (node (lf 1117020816129425576) (lf 792724804620124198) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3309923)))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 1116976278524887064) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 116560715481146) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429734148748914294828) (lf 1044932980823097394) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 13624270987) (lf 100066497314844) (lf 13624270987) (lf 13624270987)) (node (lf 95119165653132) (lf 9372062965723380514840) (lf 95119165653132) (lf 95119165653132)) (node (lf 1990867) (lf 8855355991966666555450) (lf 1990867) (lf 1990867)) (node (lf 8121147507) (lf 97867943788586) (lf 8121147507) (lf 8121147507))) (node (node (lf 114910844559503) (lf 1008913531129298998) (lf 114910844559503) (lf 114910844559503)) (node (lf 16711606425) (lf 1144026463994478620) (lf 16711606425) (lf 16711606425)) (node (lf 1810635) (lf 855771899257929736) (lf 1810635) (lf 1810635)) (lf 3293443)) (node (node (lf 12550627475) (lf 1008885487810871312) (lf 12550627475) (lf 12550627475)) (node (lf 175926223028272) (lf 94569274638376) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047258181) (lf 8781587004781436207116) (lf 7047258181) (lf 7047258181)) (lf 3547567))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (node (lf 11879653541) (lf 9371702677753190219800) (lf 11879653541) (lf 11879653541)) (node (lf 131405532717199) (lf 136353133035596) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080995317913796814) (lf 16375873652) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 112709673787525) (lf 878301993499017246) (lf 112709673787525) (lf 112709673787525)) (node (lf 132503030833297) (lf 954855485616750620) (lf 132503030833297) (lf 132503030833297)) (node (lf 778263) (lf 7822338327135587500096) (lf 778263) (lf 778263)) (node (lf 66528440393833) (lf 8560226095687728234544) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3422724115) (lf 927847081589628992) (lf 3422724115) (lf 3422724115)) (node (lf 3959840795) (lf 92369580261406) (lf 3959840795) (lf 3959840795)) (node (lf 6241820749) (lf 8560081958509419560968) (lf 6241820749) (lf 6241820749)) (lf 3424537)) (node (node (lf 8191210140627843104918) (lf 100065222246416) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377247941) (lf 9371765736944066543656) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927719) (lf 107761669537806) (lf 7449927719) (lf 7449927719)) (lf 3490127))) (node (node (node (lf 11208302727) (lf 1080971122617221136) (lf 11208302727) (lf 11208302727)) (node (lf 1053944578930204834) (lf 7822239225953552613400) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 53331750412305) (lf 7084387493895012302902) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488242360368) (lf 96768029491236) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 87420906365063) (lf 1144021519011135528) (lf 87420906365063) (lf 87420906365063)) (node (lf 102816619585683) (lf 14227767324) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002143725928598) (lf 8855365009061525962828) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 13946306040905086091322) (lf 12751568958) (lf 13946306040905086091322) (lf 13946306040905086091322))) (node (node (lf 1677910023) (lf 1144026463994478627) (lf 1677910023) (lf 1677910023)) (node (lf 3959791645) (lf 6863008537417445982238) (lf 3959791645) (lf 3959791645)) (node (lf 1826975) (lf 6567707499954620760076) (lf 1826975) (lf 1826975)) (lf 3260709)) (node (node (lf 1008911880453079192) (lf 7600896307069098344464) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7047094343) (lf 8855392010868080934952) (lf 7047094343) (lf 7047094343)) (node (lf 8121098345) (lf 107762072190996) (lf 8121098345) (lf 8121098345)) (lf 3318163))) (node (node (node (lf 92918464454789) (lf 1008889885857439768) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926672416805) (lf 8855301930079440338968) (lf 59926672416805) (lf 59926672416805)) (node (lf 123709085573265) (lf 9371873831031705026614) (lf 123709085573265) (lf 123709085573265)) (node (lf 66528306159701) (lf 7010528451209908797478) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 26939175837705) (lf 13691805772) (lf 26939175837705) (lf 26939175837705)) (node (lf 11437512780695877238806) (lf 927843783054671900) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272217) (lf 1310803) (lf 15101272217) (lf 15101272217)) (node (lf 2089087) (lf 130857453863016) (lf 2089087) (lf 2089087))) (node (node (lf 10330573011789929414664) (lf 83572547584016) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115691405471) (lf 7822284265248361283614) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892581) (lf 6494019602851450667020) (lf 1892581) (lf 1892581)) (lf 3326259)) (node (node (lf 10773348921001831055364) (lf 9371954874934276915216) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893197963) (lf 9371765739143089799212) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 792727003643379754) (lf 7449976939) (lf 7449976939)) (lf 3244397)))) (node (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 6862900447727854010392) (lf 26940786663433) (lf 26940786663433)) (node (lf 936861435992506508) (lf 139650460008506) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826438291535) (lf 936856485370658884) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 15944059559941) (lf 112161125400604) (lf 15944059559941) (lf 15944059559941)) (node (lf 35737416605713) (lf 918821190502694940) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726248130400632900) (lf 8855364999165921312826) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523800691) (lf 107763548586026) (lf 8523800691) (lf 8523800691))) (node (node (lf 97317584773261) (lf 864793393975787578) (lf 97317584773261) (lf 97317584773261)) (node (lf 1384601) (lf 1117005965339246620) (lf 1384601) (lf 1384601)) (node (lf 1826971) (lf 6125057697579801018376) (lf 1826971) (lf 1826971)) (lf 3227913)) (node (node (lf 1302559) (lf 86871082516496) (lf 1302559) (lf 1302559)) (node (lf 106115624206496) (lf 112161460944936) (lf 106115624206496) (lf 106115624206496)) (node (lf 7852564549) (lf 127552744914956) (lf 7852564549) (lf 7852564549)) (lf 3424585))) (node (node (node (lf 13221601413) (lf 139651063988259) (lf 13221601413) (lf 13221601413)) (node (lf 15637749925) (lf 102264782405656) (lf 15637749925) (lf 15637749925)) (node (lf 8781650092566125297806) (lf 136353267253326) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 747687705345048612) (lf 1974385) (lf 1974385))) (node (node (lf 918813498284261508) (lf 1080971123556745246) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 132504104607889) (lf 1144006672784883740) (lf 132504104607889) (lf 132504104607889)) (node (lf 103367511432038938879508502) (lf 7822347334334842257472) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13872496543863466164312) (lf 1044931877821808688) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7748434236364146507923) (lf 1008913531800387648) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 8855193846986918133790) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305037) (lf 104462731952136) (lf 15101305037) (lf 15101305037)) (lf 3375389)) (node (node (lf 88521357598865) (lf 113259361976336) (lf 88521357598865) (lf 88521357598865)) (node (lf 954875284410613892) (lf 8264979106917989695528) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15638257863) (lf 127552879132686) (lf 15638257863) (lf 15638257863)) (lf 3424597))) (node (node (node (lf 7305658333200028598407) (lf 878288798956634136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1417261) (lf 7084387477402337886232) (lf 1417261) (lf 1417261)) (node (lf 5436448785) (lf 8264979114614571089974) (lf 5436448785) (lf 5436448785)) (node (lf 132507191877809) (lf 8560145024297365651492) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 113810124955783) (lf 918841537910636588) (lf 113810124955783) (lf 113810124955783)) (node (lf 2007219) (lf 17046683676) (lf 2007219) (lf 2007219)) (node (lf 8120901717) (lf 9371900865823608832078) (lf 8120901717) (lf 8120901717)) (node (lf 2056379) (lf 127556503011396) (lf 2056379) (lf 2056379))) (node (node (lf 10671562903) (lf 1008922877850550356) (lf 10671562903) (lf 10671562903)) (node (lf 1564735) (lf 7822239229252087496734) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 747685508469276684) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211559)) (node (node (lf 303139) (lf 9371783738148436525072) (lf 303139) (lf 303139)) (node (lf 7046995977) (lf 9372026945722454507560) (lf 7046995977) (lf 7046995977)) (node (lf 108807751488355205487820840) (lf 130851816718356) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3473761))) (node (node (node (lf 756683911430455428) (lf 1080947480969371672) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3020201997) (lf 8265060162915189489688) (lf 3020201997) (lf 3020201997)) (node (lf 132505178579089) (lf 9371900852629469298742) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712114419) (lf 7674647266661679644710) (lf 16712114419) (lf 16712114419))) (node (node (lf 10035389090457605750796) (lf 15033720928) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12819292327) (lf 1144016568389681180) (lf 12819292327) (lf 12819292327)) (node (lf 761931) (lf 15972810835) (lf 761931) (lf 761931)) (lf 14093884494345342271550)) (node (node (lf 10805780617) (lf 7822104113566684741648) (lf 10805780617) (lf 10805780617)) (node (lf 140200686117023) (lf 8265060166213724373022) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925351) (lf 8560054939110678544396) (lf 1925351) (lf 1925351)) (lf 3178813)) (node (node (lf 125905692598437) (lf 711652306021744664) (lf 125905692598437) (lf 125905692598437)) (node (lf 42336231399437) (lf 102266795671606) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846282987) (lf 1044928582776586282) (lf 16846282987) (lf 16846282987)) (lf 3260783))))) (node (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 10847144904496058220550) (lf 837753097467166744) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100344827939109294114947140) (lf 123157516910646) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1126030764498567338) (lf 882802294725836848) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1006739467) (lf 107212987154460) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292621) (lf 8855392002071987912728) (lf 97318390292621) (lf 97318390292621)) (node (lf 8855446076609906966672) (lf 7527136375461634375738) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2040053) (lf 127554489745446) (lf 2040053) (lf 2040053))) (node (node (lf 97316511015053) (lf 16644595832) (lf 97316511015053) (lf 97316511015053)) (node (lf 1499305) (lf 1116998268757737500) (lf 1499305) (lf 1499305)) (node (lf 679963) (lf 78074452492296) (lf 679963) (lf 679963)) (lf 1148555359906676926)) (node (node (lf 3959660571) (lf 711647907975233552) (lf 3959660571) (lf 3959660571)) (node (lf 864796144299327646) (lf 8855392005370522796062) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1925315) (lf 801717706734059532) (lf 1925315) (lf 1925315)) (lf 3350935))) (node (node (node (lf 4630585349) (lf 3277179) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 9371657641756916432920) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028197556239) (lf 131954281152576) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735783) (lf 13959954512) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 80999653353768227677749252) (lf 123158389325852) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446929) (lf 1116979577059786780) (lf 62126769446929) (lf 62126769446929)) (node (lf 8117540287063797563540) (lf 8855446063959214129210) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114783987) (lf 11409391658) (lf 17114783987) (lf 17114783987))) (node (node (lf 114910844559497) (lf 1080966176089964602) (lf 114910844559497) (lf 114910844559497)) (node (lf 16711491737) (lf 1144030862041055260) (lf 16711491737) (lf 16711491737)) (node (lf 1663131) (lf 90169080578056) (lf 1663131) (lf 1663131)) (lf 3375377)) (node (node (lf 86441664369572064459407374) (lf 9371657637358869921808) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1630403) (lf 136350717116456) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 1044923084010487822) (lf 15638241445) (lf 15638241445)) (lf 3391821))) (node (node (node (lf 1105927) (lf 9663963152) (lf 1105927) (lf 1105927)) (node (lf 15637749897) (lf 123155503644696) (lf 15637749897) (lf 15637749897)) (node (lf 53331750412365) (lf 139652204838996) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913457) (lf 7010528450110397169700) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 43432789811215) (lf 878301994170105896) (lf 43432789811215) (lf 43432789811215)) (node (lf 1466419) (lf 954857684640038940) (lf 1466419) (lf 1466419)) (node (lf 1728711) (lf 8855392024062220468288) (lf 1728711) (lf 1728711)) (node (lf 16712114409) (lf 7674701316454277955634) (lf 16712114409) (lf 16712114409))) (node (node (lf 117108257235091) (lf 1144019869408149568) (lf 117108257235091) (lf 117108257235091)) (node (lf 1126004372998078634) (lf 102265185058846) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 794719) (lf 1044909887589253128) (lf 794719) (lf 794719)) (lf 3408159)) (node (node (lf 123708011454623) (lf 139647641436176) (lf 123708011454623) (lf 123708011454623)) (node (lf 647239) (lf 7600923341861002149928) (lf 647239) (lf 647239)) (node (lf 16577781927) (lf 882793497827508244) (lf 16577781927) (lf 16577781927)) (lf 3473751))) (node (node (node (lf 1677860873) (lf 878301993096364056) (lf 1677860873) (lf 1677860873)) (node (lf 24741897609229) (lf 8855274908481676066840) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223377) (lf 7822284278442500816950) (lf 6510223377) (lf 6510223377)) (node (lf 132507124760752) (lf 114360215797796) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 927828394321764486) (lf 13087719478) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16443023509) (lf 954863182198259740) (lf 16443023509) (lf 16443023509)) (node (lf 991321) (lf 9372026976508780085344) (lf 991321) (lf 991321)) (node (lf 16846250171) (lf 9003056057440805912656) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282224791) (lf 1080987068958376032) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956087) (lf 7822257243650597011486) (lf 69823350956087) (lf 69823350956087)) (node (lf 1013431976714764496) (lf 6272631652368769122316) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3162411)) (node (node (lf 1368227) (lf 7600977371862391160848) (lf 1368227) (lf 1368227)) (node (lf 12101532535098593296392) (lf 112161729380396) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 1117024664621465828) (lf 1044925284241702948) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3195235)))) (node (node (node (node (lf 1138823) (lf 3228021) (lf 1138823) (lf 1138823)) (node (lf 1035920284480454790) (lf 954846689523630104) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724082885) (lf 105565599039546) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016382146554406048989228) (lf 1071953479075741744) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476770955) (lf 286748) (lf 11476770955) (lf 11476770955)) (node (lf 96768634470564) (lf 9371954879332323426328) (lf 96768634470564) (lf 96768634470564)) (node (lf 679955) (lf 8855301948771138011194) (lf 679955) (lf 679955)) (node (lf 2007253) (lf 7674647268860702900266) (lf 2007253) (lf 2007253))) (node (node (lf 114908697059465) (lf 878307492667850806) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953510041) (lf 1008918473160097820) (lf 12953510041) (lf 12953510041)) (node (lf 104576584825608356753915930) (lf 747685508200841224) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3227907)) (node (node (lf 10671579283) (lf 837748699420655632) (lf 10671579283) (lf 10671579283)) (node (lf 1144019321196298398) (lf 9150666011339979096094) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 8929278100447367282850) (lf 107761535320076) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473729))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402149) (lf 8264898033328603856920) (lf 128104447402149) (lf 128104447402149)) (node (lf 100949364644900102929465358) (lf 116561923440716) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773452495) (lf 130852622024812) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 112709673787531) (lf 139651063988252) (lf 112709673787531) (lf 112709673787531)) (node (lf 132503030833321) (lf 837761893560287260) (lf 132503030833321) (lf 132503030833321)) (node (lf 974937) (lf 9372026955618059157562) (lf 974937) (lf 974937)) (node (lf 16577781943) (lf 855780693471903792) (lf 16577781943) (lf 16577781943))) (node (node (lf 7674638256168252850316) (lf 918841539252813888) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228341803) (lf 1117024657037197340) (lf 4228341803) (lf 4228341803)) (node (lf 6510321749) (lf 8781397851398063046664) (lf 6510321749) (lf 6510321749)) (lf 3358995)) (node (node (lf 105014166282391) (lf 9150341744470226436112) (lf 105014166282391) (lf 105014166282391)) (node (lf 6778626117) (lf 7822239234749645635624) (lf 6778626117) (lf 6778626117)) (node (lf 1892455) (lf 96766553096206) (lf 1892455) (lf 1892455)) (lf 3408207))) (node (node (node (lf 2617434119) (lf 878307490117713936) (lf 2617434119) (lf 2617434119)) (node (lf 102815948431499) (lf 6863008534118911098904) (lf 102815948431499) (lf 102815948431499)) (node (lf 7583965263) (lf 136355548954736) (lf 7583965263) (lf 7583965263)) (node (lf 62129722499121) (lf 7010555471708161441828) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9961593097067841052682) (lf 1008898686447255592) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16308953267) (lf 12885426204) (lf 16308953267) (lf 16308953267)) (node (lf 2023623) (lf 9371954901322555981888) (lf 2023623) (lf 2023623)) (node (lf 8523833459) (lf 127555295051826) (lf 8523833459) (lf 8523833459))) (node (node (lf 954846693886673028) (lf 954875284275494988) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227823600260169882) (lf 131951999451166) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 130851011411976) (lf 1843423) (lf 1843423)) (lf 3522847)) (node (node (lf 123708011454609) (lf 9371765723749927010320) (lf 123708011454609) (lf 123708011454609)) (node (lf 1035941177349128326) (lf 9150503887250951602216) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032807) (lf 6567788569145960087572) (lf 8121032807) (lf 8121032807)) (lf 3391835))) (node (node (node (lf 84122371432583) (lf 918841536568459288) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926403964941) (lf 7600923333064909127704) (lf 59926403964941) (lf 59926403964941)) (node (lf 132505178595533) (lf 8265060179407863906358) (lf 132505178595533) (lf 132505178595533)) (node (lf 8255332403) (lf 1071946878650515492) (lf 8255332403) (lf 8255332403))) (node (node (lf 26939175854093) (lf 12886237248) (lf 26939175854093) (lf 26939175854093)) (node (lf 11437260579116744491030) (lf 1144014369366392860) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16711885013) (lf 9127485448) (lf 16711885013) (lf 16711885013)) (node (lf 2048220) (lf 130855843250256) (lf 2048220) (lf 2048220))) (node (node (lf 1261021641035644936) (lf 1144046259834699888) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 69823216705567) (lf 9371783745845017919518) (lf 69823216705567) (lf 69823216705567)) (node (lf 1013431976446263456) (lf 90169349013516) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3162419)) (node (node (lf 10773096719422698307588) (lf 9371873810140984098832) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15772262603) (lf 131952938975276) (lf 15772262603) (lf 15772262603)) (node (lf 1117024664621465768) (lf 936839992696242214) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3342691)))) (node (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 1143997876691763224) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793800333) (lf 123157785346106) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 11946688562) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 107214597963804) (lf 11476885643) (lf 11476885643)) (node (lf 96768634421388) (lf 10603446300) (lf 96768634421388) (lf 96768634421388)) (node (lf 1728659) (lf 9150503897146556252218) (lf 1728659) (lf 1728659)) (node (lf 8523817079) (lf 8560145027595900534826) (lf 8523817079) (lf 8523817079))) (node (node (lf 88520417976457) (lf 1080971125167358006) (lf 88520417976457) (lf 88520417976457)) (node (lf 1581225) (lf 954876376337989660) (lf 1581225) (lf 1581225)) (node (lf 2056413) (lf 882793497022201864) (lf 2056413) (lf 2056413)) (lf 3350935)) (node (node (lf 837756402512576650) (lf 1080943082922541072) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575601) (lf 100066832859176) (lf 12953575601) (lf 12953575601)) (node (lf 7852630117) (lf 114358605185036) (lf 7852630117) (lf 7852630117)) (lf 3293509))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (node (lf 97318121808009) (lf 94568200896536) (lf 97318121808009) (lf 97318121808009)) (node (lf 131405532684431) (lf 139651667968076) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144046262788374734) (lf 6494001601647080685604) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 112711552868493) (lf 878307491057238046) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751733905) (lf 1008898681950502940) (lf 106114751733905) (lf 106114751733905)) (node (lf 974919) (lf 8265060184905422045248) (lf 974919) (lf 974919)) (node (lf 13872496543863466164312) (lf 936845486764720176) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3422740499) (lf 954868685058244672) (lf 3422740499) (lf 3422740499)) (node (lf 8254873651) (lf 6715371534432717832222) (lf 8254873651) (lf 8254873651)) (node (lf 6241820701) (lf 96766150443016) (lf 6241820701) (lf 6241820701)) (lf 3473689)) (node (node (lf 8191210140627843104910) (lf 102264245534736) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111747289221) (lf 7084387486198430908456) (lf 117111747289221) (lf 117111747289221)) (node (lf 6912794663) (lf 8560226076996030562318) (lf 6912794663) (lf 6912794663)) (lf 3539279))) (node (node (node (lf 11208351879) (lf 1144021517400522768) (lf 11208351879) (lf 11208351879)) (node (lf 1053936882281627786) (lf 8264961083723387158552) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62127843434513) (lf 7527109351664846848054) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312604388730732592) (lf 7010564478907416199204) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 113809185431687) (lf 11544059948) (lf 113809185431687) (lf 113809185431687)) (node (lf 8929061901273685835922) (lf 15033171996) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777753) (lf 9150539935839179931724) (lf 1777753) (lf 1777753)) (node (lf 2089211) (lf 8560226106682844512324) (lf 2089211) (lf 2089211))) (node (node (lf 3691192343) (lf 1144026468625399884) (lf 3691192343) (lf 3691192343)) (node (lf 4362444829) (lf 7084369466302363254814) (lf 4362444829) (lf 4362444829)) (node (lf 1843297) (lf 7674512144379207122956) (lf 1843297) (lf 1843297)) (lf 3309861)) (node (node (lf 1008911880453079184) (lf 8264979093723850162192) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7047012361) (lf 9150539916047970631720) (lf 7047012361) (lf 7047012361)) (node (lf 66528037642281) (lf 8560226080294565445652) (lf 66528037642281) (lf 66528037642281)) (lf 3375457))) (node (node (node (lf 92919001391241) (lf 1008889885857701912) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288702989) (lf 9150449835259330035736) (lf 3288702989) (lf 3288702989)) (node (lf 132505178595473) (lf 8265096208204882935862) (lf 132505178595473) (lf 132505178595473)) (node (lf 66528306045013) (lf 765703203366191142) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 44531361882121) (lf 13826023502) (lf 44531361882121) (lf 44531361882121)) (node (lf 11437512784544503480342) (lf 1008908577555300380) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16711884953) (lf 1728672) (lf 16711884953) (lf 16711884953)) (node (lf 14093884496544902529118) (lf 15972810860) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1261056275853262856) (lf 6715299469142098378768) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 140200686117051) (lf 8265006123018195828766) (lf 140200686117051) (lf 140200686117051)) (node (lf 1925349) (lf 6567806579146423091212) (lf 1925349) (lf 1925349)) (lf 3359031)) (node (node (lf 10773348923200854310916) (lf 9150666003643397701648) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8634004080183119200394) (lf 7527109346167288709164) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 855777398426681386) (lf 7315742763) (lf 7315742763)) (lf 3260781)))) (node (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 57727649128487) (lf 7822131139562495524888) (lf 57727649128487) (lf 57727649128487)) (node (lf 990906280989769868) (lf 112163071557696) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13503584177088541573222) (lf 107762877825092) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 24740957921293) (lf 112163272884252) (lf 24740957921293) (lf 24740957921293)) (node (lf 62126769446957) (lf 927828389891653660) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762089264516544363790356) (lf 8265096210403906191418) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523800631) (lf 936842188229836842) (lf 8523800631) (lf 8523800631))) (node (node (lf 114909770817677) (lf 918841538850160698) (lf 114909770817677) (lf 114909770817677)) (node (lf 2039977) (lf 1144027563506122780) (lf 2039977) (lf 2039977)) (node (lf 1728715) (lf 6493992579054663139336) (lf 1728715) (lf 1728715)) (lf 3178765)) (node (node (lf 10551960965571011592206) (lf 6715326490739862650896) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1597507) (lf 113260972589096) (lf 1597507) (lf 1597507)) (node (lf 7852564517) (lf 1071933684510982156) (lf 7852564517) (lf 7852564517)) (lf 3457353))) (node (node (node (lf 11074183301) (lf 878285499884830736) (lf 11074183301) (lf 11074183301)) (node (lf 128104447385737) (lf 105563317338136) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125265038) (lf 139651802185806) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946281) (lf 8781397866791225835556) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 918828891648401546) (lf 1144021518340046878) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 864788446778294416) (lf 11543085084) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1827033) (lf 8265069192104676802624) (lf 1827033) (lf 1827033)) (node (lf 1693419988264484952) (lf 8781695110963702595632) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1220629) (lf 1080969471201902627) (lf 1220629) (lf 1220629)) (node (lf 138001528610987) (lf 9150341752166807830558) (lf 138001528610987) (lf 138001528610987)) (node (lf 1843421) (lf 882780301003620360) (lf 1843421) (lf 1843421)) (lf 3391773)) (node (node (lf 106113677910169) (lf 116557896908816) (lf 106113677910169) (lf 106113677910169)) (node (lf 1026932878448541828) (lf 8855274917277769089064) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257831) (lf 130851414065166) (lf 15638257831) (lf 15638257831)) (lf 3473749))) (node (node (node (lf 1122313) (lf 878294296514854936) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 7527109335172172431384) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 9150422830154240180278) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506789224625) (lf 855774096402137124) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 711647915559436422) (lf 1008913530458210348) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16443138213) (lf 837769590141796380) (lf 16443138213) (lf 16443138213)) (node (lf 5973385241) (lf 9150593980134220103758) (lf 5973385241) (lf 5973385241)) (node (lf 17114816755) (lf 13154222148) (lf 17114816755) (lf 17114816755))) (node (node (lf 10268893319) (lf 1080980471888609364) (lf 10268893319) (lf 10268893319)) (node (lf 35738356244535) (lf 8264961087021922041886) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457348688) (lf 792721504743063564) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227943)) (node (node (lf 319523) (lf 7600923328666862616592) (lf 319523) (lf 319523)) (node (lf 7047094281) (lf 9372062974519473537064) (lf 7047094281) (lf 7047094281)) (node (lf 136905372803303) (lf 747687708834709540) (lf 136905372803303) (lf 136905372803303)) (lf 3490145))) (node (node (node (lf 756688309476966532) (lf 1080971123154092056) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7315234853) (lf 8855355973274968883224) (lf 7315234853) (lf 7315234853)) (node (lf 132506252353681) (lf 8855446061760190873654) (lf 132506252353681) (lf 132506252353681)) (node (lf 16443662549) (lf 8560090982201348735014) (lf 16443662549) (lf 16443662549))) (node (node (lf 10035389090457605750792) (lf 15033172035) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12819292311) (lf 918839882200645660) (lf 12819292311) (lf 12819292311)) (node (lf 1007709) (lf 720652915320127496) (lf 1007709) (lf 1007709)) (lf 115457101795695841518534718)) (node (node (lf 14563942553) (lf 8264825971336519286800) (lf 14563942553) (lf 14563942553)) (node (lf 105015911309471) (lf 9150503881753393463326) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990887) (lf 765688909715030028) (lf 1990887) (lf 1990887)) (lf 3244349)) (node (node (lf 11611185285) (lf 756688302966538264) (lf 11611185285) (lf 11611185285)) (node (lf 59928820162629) (lf 105565330604086) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 93469226663978) (lf 16040943819) (lf 16040943819)) (lf 3285391))))) (node (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 10847144912192639614982) (lf 864774695634042904) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100344237589254090412032012) (lf 131953610063926) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722662989) (lf 936845490254381104) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 2885787659) (lf 92369915805724) (lf 2885787659) (lf 2885787659)) (node (lf 95119232770189) (lf 9150539907251877609496) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898670224) (lf 7600923351756606799930) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16712114389) (lf 6567833617236861780010) (lf 16712114389) (lf 16712114389))) (node (node (lf 114908697059469) (lf 17047249022) (lf 114908697059469) (lf 114908697059469)) (node (lf 1499289) (lf 1144019866924613660) (lf 1499289) (lf 1499289)) (node (lf 1007691) (lf 720657313366704136) (lf 1007691) (lf 1007691)) (lf 1148553160883421374)) (node (node (lf 2080595987) (lf 756683904920027152) (lf 2080595987) (lf 2080595987)) (node (lf 1144019871287689398) (lf 9150539910550412492830) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1925283) (lf 855760902262603788) (lf 1925283) (lf 1925283)) (lf 3375425))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128457) (lf 92369177608216) (lf 57727649128457) (lf 57727649128457)) (node (lf 61028197523471) (lf 136352327729216) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192058063) (lf 127554087125096) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 81000834017446539126980612) (lf 131954482479132) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124826914660876304) (lf 1144001175226662940) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9003002018649834406036) (lf 9150593969139103825978) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880247) (lf 130853293113386) (lf 16577880247) (lf 16577880247))) (node (node (lf 114910844690577) (lf 1080971125435793466) (lf 114910844690577) (lf 114910844690577)) (node (lf 1116998272919339160) (lf 1080987063388209180) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 2056347) (lf 6494001586253917896712) (lf 2056347) (lf 2056347)) (lf 3440913)) (node (node (lf 88521357615255) (lf 92368640737296) (lf 88521357615255) (lf 88521357615255)) (node (lf 1663171) (lf 139649252048936) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 87970460565518) (lf 16443547845) (lf 16443547845)) (lf 3440973))) (node (node (node (lf 1006706695) (lf 9664225296) (lf 1006706695) (lf 1006706695)) (node (lf 8560081976655523119240) (lf 131951596797976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 62127843434573) (lf 131956428636256) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856716849) (lf 765702103854563364) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 43432789794827) (lf 864783498371137576) (lf 43432789794827) (lf 43432789794827)) (node (lf 11289920815357227327522) (lf 1116987273641295900) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 2023635) (lf 9371900858127027437632) (lf 2023635) (lf 2023635)) (node (lf 16712016089) (lf 8560145031993947045938) (lf 16712016089) (lf 16712016089))) (node (node (lf 10268876933) (lf 1144021520621748288) (lf 10268876933) (lf 10268876933)) (node (lf 1126004372998078618) (lf 105563719991326) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778319) (lf 8781695088973470040072) (lf 778319) (lf 778319)) (lf 3440927)) (node (node (lf 106113677861009) (lf 6863008529720864587792) (lf 106113677861009) (lf 106113677861009)) (node (lf 843847) (lf 8265006128515753967656) (lf 843847) (lf 843847)) (node (lf 15503777959) (lf 936836693356052500) (lf 15503777959) (lf 15503777959)) (lf 3490135))) (node (node (node (lf 2751602697) (lf 837759151089598488) (lf 2751602697) (lf 2751602697)) (node (lf 59926403964965) (lf 9150422813661565763608) (lf 59926403964965) (lf 59926403964965)) (node (lf 7583965201) (lf 8265006136212335362102) (lf 7583965201) (lf 7583965201)) (node (lf 1085498367650955440) (lf 1044925280752042020) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 927828394254614662) (lf 12483584058) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134152365310100) (lf 1008906378532012060) (lf 134152365310100) (lf 134152365310100)) (node (lf 729113) (lf 9372063005305799114848) (lf 729113) (lf 729113)) (node (lf 16779215068) (lf 127557308317776) (lf 16779215068) (lf 16779215068))) (node (node (lf 6715326495144419672198) (lf 1117015865977405536) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823350956063) (lf 8264979101420431556638) (lf 69823350956063) (lf 69823350956063)) (node (lf 8302034753247350751392) (lf 6493992581253686394892) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3178801)) (node (node (lf 1400995) (lf 8855355968876922372112) (lf 1400995) (lf 1400995)) (node (lf 12101532535098593280008) (lf 113261241024556) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 9150666052579048063144) (lf 90170691780644) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3228003)))) (node (node (node (node (lf 1204359) (lf 3342709) (lf 1204359) (lf 1204359)) (node (lf 8486322021408760414342) (lf 1008889885857382424) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 112713566560397) (lf 112162668904506) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429734148749316948012) (lf 1098975076840013872) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 10403045515) (lf 548892) (lf 10403045515) (lf 10403045515)) (node (lf 792728653582860428) (lf 9150666008041444212760) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1745107) (lf 9150449853951027707962) (lf 1745107) (lf 1745107)) (node (lf 16443547861) (lf 8560090984400371990570) (lf 16443547861) (lf 16443547861))) (node (node (lf 97317584773263) (lf 918841538581725238) (lf 97317584773263) (lf 97317584773263)) (node (lf 12282306713) (lf 1080976068271767580) (lf 12282306713) (lf 12282306713)) (node (lf 1827037) (lf 765699906710355976) (lf 1827037) (lf 1827037)) (lf 3252619)) (node (node (lf 10671579275) (lf 918813493921284112) (lf 10671579275) (lf 10671579275)) (node (lf 1581121) (lf 9372026940224896368670) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 8560226075896518934540) (lf 7315726437) (lf 7315726437)) (lf 3506497))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (node (lf 11342766217) (lf 8855193843688383250456) (lf 11342766217) (lf 11342766217)) (node (lf 100949364644900102929432590) (lf 123158993305676) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9372026984762366017742) (lf 1310828) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 112711552835723) (lf 13087522846) (lf 112711552835723) (lf 112711552835723)) (node (lf 106114751766673) (lf 864783491727163420) (lf 106114751766673) (lf 106114751766673)) (node (lf 729111) (lf 9372062984415078187066) (lf 729111) (lf 729111)) (node (lf 9372063017957968363702) (lf 104465416306736) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 7674638256168252850312) (lf 927847081589604387) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8254906427) (lf 1144046255204073500) (lf 8254906427) (lf 8254906427)) (node (lf 6510321741) (lf 91268592222216) (lf 6510321741) (lf 6510321741)) (lf 3375385)) (node (node (lf 105014166282383) (lf 94567664025616) (lf 105014166282383) (lf 105014166282383)) (node (lf 5167947781) (lf 8264961092519480180776) (lf 5167947781) (lf 5167947781)) (node (lf 7449944167) (lf 104463134605326) (lf 7449944167) (lf 7449944167)) (lf 3440975))) (node (node (node (lf 4765048839) (lf 918841536031588368) (lf 4765048839) (lf 4765048839)) (node (lf 129205167038635) (lf 7084369463003828371480) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465169) (lf 139654083887216) (lf 5436465169) (lf 5436465169)) (node (lf 62129454063665) (lf 8560081973902582349860) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9961593097067841052678) (lf 1080956280485314600) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 12550824083) (lf 13690830876) (lf 12550824083) (lf 12550824083)) (node (lf 1630359) (lf 9372026958916594040896) (lf 1630359) (lf 1630359)) (node (lf 8523833451) (lf 107764890763326) (lf 8523833451) (lf 8523833451))) (node (node (lf 1237015) (lf 1080976073842098252) (lf 1237015) (lf 1237015)) (node (lf 4362559533) (lf 136350046027806) (lf 4362559533) (lf 4362559533)) (node (lf 1827023) (lf 720654015100207116) (lf 1827023) (lf 1827023)) (lf 3178789)) (node (node (lf 864779649745617040) (lf 7084387473004291375120) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 5436399685) (lf 8855364989270316662824) (lf 5436399685) (lf 5436399685)) (node (lf 7584161893) (lf 93468420816916) (lf 7584161893) (lf 7584161893)) (lf 3440987))) (node (node (node (lf 92918464454791) (lf 927848735823216664) (lf 92918464454791) (lf 92918464454791)) (node (lf 3288703013) (lf 7822284261949826400280) (lf 3288703013) (lf 3288703013)) (node (lf 114912858316945) (lf 8265069186607118663734) (lf 114912858316945) (lf 114912858316945)) (node (lf 9224480056519836713138) (lf 11006738468) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44531361898509) (lf 12885450816) (lf 44531361898509) (lf 44531361898509)) (node (lf 11437512784544503578662) (lf 864793387331960860) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564368537) (lf 116010289201200) (lf 14564368537) (lf 14564368537)) (node (lf 16779215068) (lf 1071984262045859944) (lf 16779215068) (lf 16779215068))) (node (node (lf 10330573011789929414664) (lf 684626310076760080) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216672799) (lf 7527136360068471586846) (lf 69823216672799) (lf 69823216672799)) (node (lf 876645) (lf 6272640659568023879692) (lf 876645) (lf 876645)) (lf 3195187)) (node (node (lf 10773348923201055662114) (lf 8855446040869469945872) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 13758980235) (lf 136350985551916) (lf 13758980235) (lf 13758980235)) (node (lf 1117024664621449384) (lf 1044926383753330726) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3211625)))) (node (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 6198817661073102192664) (lf 22542605918217) (lf 22542605918217)) (node (lf 990906280989769924) (lf 131953878499386) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 69826572574799) (lf 1044939577892864062) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13624500363) (lf 107214866432028) (lf 13624500363) (lf 13624500363)) (node (lf 1450033) (lf 819741997224149020) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 9371864826031473524794) (lf 1744981) (lf 1744981)) (node (lf 8121147495) (lf 855777394937020458) (lf 8121147495) (lf 8121147495))) (node (node (lf 97316510998665) (lf 1116999922186387510) (lf 97316510998665) (lf 97316510998665)) (node (lf 1581209) (lf 1008919572671741980) (lf 1581209) (lf 1581209)) (node (lf 1810587) (lf 1044923083607834632) (lf 1810587) (lf 1810587)) (lf 3514795)) (node (node (lf 1946329101) (lf 1116971880478375952) (lf 1946329101) (lf 1946329101)) (node (lf 12953575585) (lf 102265856147496) (lf 12953575585) (lf 12953575585)) (node (lf 7315693637) (lf 1044912086612508684) (lf 7315693637) (lf 7315693637)) (lf 3375433))) (node (node (node (lf 10000375941) (lf 107213658325027) (lf 10000375941) (lf 10000375941)) (node (lf 128104984289445) (lf 8264916047727113371672) (lf 128104984289445) (lf 128104984289445)) (node (lf 8781650092566125297862) (lf 116562057658446) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144046262788341966) (lf 7674593222366639472676) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 112711552835717) (lf 918841536971112478) (lf 112711552835717) (lf 112711552835717)) (node (lf 132504104607913) (lf 1080956277062172700) (lf 132504104607913) (lf 132504104607913)) (node (lf 581655) (lf 8855355995265201438784) (lf 581655) (lf 581655)) (node (lf 1693419988264583272) (lf 8781587024572645507120) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3422773267) (lf 954870336271843392) (lf 3422773267) (lf 3422773267)) (node (lf 34638576115755) (lf 7822176178857304195102) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241755165) (lf 8560090965708674318344) (lf 6241755165) (lf 6241755165)) (lf 3490073)) (node (node (lf 8191210140627843072142) (lf 105562780467216) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125907840311429) (lf 7527109343968265453608) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040927463) (lf 114358739402766) (lf 16040927463) (lf 16040927463)) (lf 3375445))) (node (node (node (lf 13355835527) (lf 89620398440472) (lf 13355835527) (lf 13355835527)) (node (lf 8633913990596238000266) (lf 9150404799263056248856) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6510223437) (lf 7600896327959819272246) (lf 6510223437) (lf 6510223437)) (node (lf 132507192074449) (lf 7674647265562168016932) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 113810124972175) (lf 837764099630121004) (lf 113810124972175) (lf 113810124972175)) (node (lf 1466533) (lf 16107044892) (lf 1466533) (lf 1466533)) (node (lf 6510288981) (lf 8855392031758801862734) (lf 6510288981) (lf 6510288981)) (node (lf 2056435) (lf 114362363281476) (lf 2056435) (lf 2056435))) (node (node (lf 3691241495) (lf 954876381639639118) (lf 3691241495) (lf 3691241495)) (node (lf 173727132631084) (lf 7527091324072197799966) (lf 173727132631084) (lf 173727132631084)) (node (lf 12986944728738600517712) (lf 81373255860236) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326245)) (node (node (lf 8265006124671624741008) (lf 8855274904083629555728) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7047094341) (lf 8855446054063609479208) (lf 7047094341) (lf 7047094341)) (node (lf 7584161833) (lf 114359142055956) (lf 7584161833) (lf 7584161833)) (lf 3408225))) (node (node (node (lf 6198790635083801870468) (lf 1008913529116033048) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7315267629) (lf 9371810764144247308312) (lf 7315267629) (lf 7315267629)) (node (lf 132506252353741) (lf 8855392018564662329398) (lf 132506252353741) (lf 132506252353741)) (node (lf 1675405039932162148) (lf 8560081975002093977638) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 44533509398537) (lf 14228676692) (lf 44533509398537) (lf 44533509398537)) (node (lf 12819292339) (lf 1080966172666970140) (lf 12819292339) (lf 12819292339)) (node (lf 1117015867454554264) (lf 1310815) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 14093884496544902398014) (lf 134156391448686) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1261056275853246472) (lf 6862873421732043227152) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 106115691372703) (lf 9371810767442782191646) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876163) (lf 7010528436916257636364) (lf 1876163) (lf 1876163)) (lf 3424567)) (node (node (lf 11611218085) (lf 9372026932528314974224) (lf 11611218085) (lf 11611218085)) (node (lf 1679437) (lf 8264979109117012951084) (lf 1679437) (lf 1679437)) (node (lf 8255299691) (lf 882798996190953514) (lf 8255299691) (lf 8255299691)) (lf 3309933)))) (node (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 8264852997332330070040) (lf 57727112241161) (lf 57727112241161)) (node (lf 990904631520952460) (lf 113262583201856) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13503584176538450182222) (lf 13154648132) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 42333143965709) (lf 116559171977244) (lf 42333143965709) (lf 42333143965709)) (node (lf 35737416572945) (lf 954849988058529820) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726248130400632852) (lf 8855392020763685584954) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114800375) (lf 114360618450986) (lf 17114800375) (lf 17114800375))) (node (node (lf 114910844559501) (lf 954870335869190202) (lf 114910844559501) (lf 114910844559501)) (node (lf 2039961) (lf 1008922871206674460) (lf 2039961) (lf 2039961)) (node (lf 2056403) (lf 7231862342004387381256) (lf 2056403) (lf 2056403)) (lf 3244301)) (node (node (lf 10551960982613777399830) (lf 6862900443329807499280) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 565315) (lf 116559507521576) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 9396125708) (lf 6778560549) (lf 6778560549)) (lf 3490121))) (node (node (node (lf 13221666949) (lf 107212047613968) (lf 13221666949) (lf 13221666949)) (node (lf 11879653513) (lf 112160387203096) (lf 11879653513) (lf 11879653513)) (node (lf 8781650092016033906830) (lf 123159530176596) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946257) (lf 91270471270436) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 918828891447050372) (lf 11274616867) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1080961228892078224) (lf 819749693805658140) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1777863) (lf 8855365002464456196160) (lf 1777863) (lf 1777863)) (node (lf 1693419988130267224) (lf 127555160834096) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 15944596496403) (lf 1080969474624847936) (lf 15944596496403) (lf 15944596496403)) (node (lf 102816351084699) (lf 9371702681051725103134) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832804045) (lf 107761266884616) (lf 14832804045) (lf 14832804045)) (lf 3440925)) (node (node (lf 123705863954585) (lf 123154966773776) (lf 123705863954585) (lf 123705863954585)) (node (lf 1026937276495052932) (lf 9150422822457658785832) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577847527) (lf 738678309751390228) (lf 16577847527) (lf 16577847527)) (lf 3539285))) (node (node (node (lf 1677795335) (lf 10200834072) (lf 1677795335) (lf 1677795335)) (node (lf 3288703019) (lf 7600896311467144855576) (lf 3288703019) (lf 3288703019)) (node (lf 53331750395921) (lf 9371783759039157452854) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507124957392) (lf 104464611000356) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 7600770206283894702214) (lf 1144008871808172067) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1351829) (lf 864791188308672540) (lf 1351829) (lf 1351829)) (node (lf 794713) (lf 9150593983432754987092) (lf 794713) (lf 794713)) (node (lf 17114816747) (lf 130855037943876) (lf 17114816747) (lf 17114816747))) (node (node (lf 12282175639) (lf 1117009268907638868) (lf 12282175639) (lf 12282175639)) (node (lf 35738356244511) (lf 9150404802561591132190) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457315920) (lf 936836692819181580) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3260711)) (node (node (lf 352291) (lf 8265006115321614434320) (lf 352291) (lf 352291)) (node (lf 12101532535098593296452) (lf 100067101294636) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 132506789404841) (lf 765702107344224292) (lf 132506789404841) (lf 132506789404841)) (lf 3514795))) (node (node (node (lf 756688309946753158) (lf 1116999920173121560) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 59926403915789) (lf 9150503878454858579992) (lf 59926403915789) (lf 59926403915789)) (node (lf 1080987069898670284) (lf 9150593966940080570422) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2007283) (lf 107763280150566) (lf 2007283) (lf 2007283))) (node (node (lf 10035389090457605734408) (lf 15033983072) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105015642841255) (lf 954868679756480540) (lf 105015642841255) (lf 105015642841255)) (node (lf 761883) (lf 7231754255613330292744) (lf 761883) (lf 761883)) (lf 140204310388927)) (node (node (lf 7969714099905612644488) (lf 8855121781696298680336) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140200551866551) (lf 7822347315643144585246) (lf 140200551866551) (lf 140200551866551)) (node (lf 1892547) (lf 93467883945996) (lf 1892547) (lf 1892547)) (lf 3277117)) (node (node (lf 15369347237) (lf 774702701744455704) (lf 15369347237) (lf 15369347237)) (node (lf 44535388872717) (lf 112162400469046) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 11409817642) (lf 16040943787) (lf 16040943787)) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p27376 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dce5f7831f17be152451a81551fb204f40a086851ee62fa2822d04517e14126415878710261cbc1c986bd044e05d23f6c571026a1fb43c28772a08f404480050458a921a545c98beb09c240043ee87df103a410e2ec86bca0830554179821f02e93d2e370837f03223d2c818503f8da240f61b68f138a923c4a81dc16f207314dc04f8f218e663c840cc503780e21ae281ac6710dd540ce09e816ea063154c0b28191037140be04f8198a05b19c4374502b87d614a2814c09901f1409e3a18829033e142c37b50258a6a05040a88f8e9fdf3fbc35a4f139e26067a811c6ab2013154480450218a2a145c1a3501f8ba6194a7cdc5531f353dbe1bf8f6e9ef3067c7bc8392a03b15347fe40719e4a2052036c07100da007a80dc48b0756126a80cc82b0ee9405e7d38812a02b0f143e0c82b0f8212ea809c6a50d521632808cfab07253e762858f9c894f13bc253500f8ce21ae23c8c7930f21403641887b1900e1ec2805c47b0839402636a8702a00f01940ba4f638d1a3d8a802c14102e1400e04f8d62a0031384298855a9fff151434c86d106d61bdc7d4855a9ffb11f42b54f4b9e960d2209ac2ef05ea04d41644ffb8aa60e047834ff98292129a7fbc4e51feb174c35e455789be118c2ab4ff3892614a27f8c47508793fbe25a83e49fdb14ec23b85649fd701940b74fe78aa63f9a7f4c4df08ca15627f3c3731e0d3dce2478f729fcb15042534fe3905620a47cf4fe18a623e627b3c48f1ecd3f7e7cc81510fc2067c3a6c7930e993f7629d84790acd3f6e29386ea8eef20643bb4fd98a62138c7cc81711faf1f647eac8190e653e2e4158f8a9fa714f478d4fd189761cbc41587c09f9f1e1c3c7882b0fbe1d0c3ee819f09fe156a7bbcf771051203633b877d102220327e6c55106f606cc29387029f673ecc3a14fcb8dbe1b742c64fc989261b743374fc78aa21b841c087089f8b123c29f84a69f87123c2534fc1891e128a7dfc7df0fb93ef639e87309f6f3c540b8408182a23e5a03fc07f000a0202340c53d0dd519ee34f85510cf61a0436a8fb69f770b2c1a14fb985960d1a7dbc7011f6b1884312858c9f5f15247d74fb390561f527c5c5491f153ec62a9837702ca06ca7d7c55b0faa20ac7c5c74310523e2a7d6c18f01a206c27c7c4dd09163e3a7d5c7dd0fbe1e3a7d4c7d51f4f20ac4144fa581d606627d1c6db1f43150c3764f9f8a921a741b286f69f3b152434e836f0ded3e6e1be81651e0d3e66271855a9f0f15347c34f978a960d7c0c5819e9f2b027c0328cfc9f270f9c3dcc7b90f33209c3cc47bb90321eea7c8c48b09ae127c7938f009f1f127c0b88f8d8f72209c3984f8b833e12e437b4f898f72209c3a24f8789e23dfa7c2c5b70e013e0e06280fc9f0319ec340858c8e971f7c3a5473d904e1cf27bfc53d0ad13df635c8f7b8fba1f7c40e4f798e863dde41587869eeb056c7834f478a9a3d1a7b9c54109da129a0f8c02d03e13dc627481748b8f02347a445c58b8e17142694f6f8dc23db635587029ed720747acc7df0e6d030604680b8812b025429440bd817a001c06047519eb21d427b4c19b07093cf625f84c11e791dfe3fe877e9ecf14e42534f65812209527b1c5410dd51e563e987949ec317d430846f18c7a1bc27afc1e90af6160c108800f05a93d760f4800d002a08442be82d4901f076c2ce81ee8e2b1c544074f5b8a861baa7acc8110ef91fe630085288edb20843b6473982ea1c6638c87388fe3148c20e46f18be616bc30585710fe220843f146e98dd2145437843c187460f023b8c05909a51d762db85e8810f17d40ef8086849701541064087810e100c125470b8ae21d6c41187e4849718343f8870b04951d6638a87f88e1f20843ac45c18e1e1d7221ac5710e2a1fb202bc3a500ae10d42e083cc8ecf1d6441087668e231c443b84f57874601042d583bc8fef0e8c02085ab077d1d9641087648edf1d6c210c8230edd106e210851308351c861f7841c815302a43fb87d30e41092e3b2824a9eab078c02085ab04013d4e3f98f5190221d427a7c599005607d27a6c603012e095a3f3c70f0fce15c27a5c0911e9317fc12a4f478a7213ac2b34f458e4a334e415874281cb12ec3a388190f85038e071800d01c9279666989e508b2110c4f54cd388ce116c2278cd293cb279422689e69e8701242d882049e831a5435e8f3f8726205c40c878a9e7b15342b187010a4610da79dc4b702e52cee403879c8bdf17bc59e85d3167517be2eb85d9171917b62f785730bd93ce61528a469e6f087410a8d209e6b153427885689e67153423583eb08713cc6046828501713cbe2ff86329e5b180412a4f2b8bfa18ba371c6e50dc61632788cf1103723ca60c7801e8bfb17f42fd85289e4f1f5c792c8270f713c8e29a849d03321eec790c8190e7d3c7e29881990ab21cf441387d68f670fa420343f387e610fa38bc7170f6512ce25c84b30ded3c7637087049e371b6c3774f1987d6105a31bc5ff04b118d631b857b0c693c5e0ba8f158e8620ac3974f138dee0d163a587df10650d0e1a2852706853c460b0818d03713c3e31580e09e1b16842f24f0b854a118404f80fa9e13152c0c18f029e0f06440d94f0589d21ae2781c3631dfd3c062a284d70a5a156a77fc157033d3bf6297845f080d3bee2a2846909c6157a77cc4e30aad) (ReplayFast.packedGroup 6 0xe7c1d841ef83b607ba0fac1db03e910ae2a3842a893f122c24f449b8916126a2aec5450ab91bde2a486f6834b152c0d2419d8a9606720d1c54b03451be62a486f88deb152437a46fd8a921bf2217c547085d10a62a38428885b151c21641f383b607ca0f6c1db03d91c363ef870c8f3f1f7c3cf40039022000a38dc8110e351f2e41187ca8f53201c3d44729900e1ca23b1c8070ec51cb640c872c8fa3206440b47c5904e1f123d2c8270f491f1e41587c6827320ac09c47858f0a1ffa369c7fd0da51f3e41087ce8e47208439146d3904a1b4a2b8c7e90ae11f3e3f185708f9b1fac2b847cb8fca15c2286c7d10a191f263e7850c8f8f1f2c28647c58f9a143225dc7c509751f0e3e484ba8e5b1f0c25d470d8f8e12ea09cc72d0271000e3868002a19f1a5481ec6d1031640f22abc5450aad43360ab819f8a96067a865c4e30ab315142ac50c982b606ca37dc5490df5431e34c8f049e07152c7814f858aa23e127eec54d1fb93dd62a98f749eff15447bf4f6583ce3d92125c1e50495171e0f385c6a18b170c7974f2d83ce3cb278ec5511e390fce2a783f28c6f079c31b43b987460ee21dfc3a3077d19be249866e8277125409d420183c60802107c1e5041d08460f2821084a3079c128456b8a9a15aa2b4c54d0ad1159e2a685668acb15342b2420d83ca0832105c1e5041508260f282088953123c25444a5891e12921fac3a707e90eee1d183ba877b0e8c1de44398a9e10e22b6c54d0ad90f361d283cc84b3079c12c425383ce094a12bc1e704ad09560f382548877153c21d44378a9e10da21ec54f087910fe2a7843e8e13154438447018aa21c02382c5510e090b560f482d4836f154c0db41b18aa606c2783c5531e0d06ce2a981b2836b154c0da47038aa21c0a383c5510e0d40c61be9030a08b1b54822502386f2408a7e4c6a51f913d360f38f4ca18705640bf508388b6420a0dcc553037143060ce8509085542fe0aa8ef989c615140ba8fd71df142f61f5841c8e731ce43f050b5805e01da84cc15505e93e163548f849fdb1a2433e8fb49fc31b547b644a38bb2128a7d6c5b90bd53e662a98fac9ee715147b947dd8a9a3fb23ccc3c50f660f843cc87a48f3b1ee41ef47338a8a3e643ee87d90fbe206440e873321311cde2a28fe08947123c03484e9216a12e425a81750e6a1cdc40387df0f3a20741f186bf075219c425150bb80e21aea068c0d101a6007a84cc4e900d2176484c50b982b63fea2adc5450ab542de34c86b8a16b123c27485d921661af425b881b103a201c3ef879d0e6e0f8c0b683a9027a1292859c4e900d217640ba90b19ed61af2857c3eb0a7611ac20b50ad837e3e6a855c54b02a2067a854c5d50e85429e09e816c9eef3ddc1c950a5827a3f0a851c4af0e85428636c86d70b193f6e28b8fda8f3720643cd509f9fae05b284ec4e702e9426e84083de8f271b547d047418f261d027fec53d1ff9426683c81748eeb1dd45f1909786a22f8284ac6bd102620a6415854910521bda849c54d1efd42467bd86bca11f027c680508d8da215241b5869d0ded422e29886d1030a0db47d7cfaf095e12b47894ffd8a9a070c7fe504780ce411a844c5510c521c0438286ab0709421e27086d106da3eba842c6990d79420e2ec806707560f9a7a4c4ef1e913db62a983831ed93fc62a9862901ae1c042668ff0a1031eac3cb449d8916127283fc53520fb05047c7507b8a7a41627bcc54b1ef11d0e2a583930f0e1e2c41588190e86205c0cf907989721af283bc5d51d7d411e82380fd20eb1e6c40c87268eeb1dd4839c53d20e31b6c376506f87563b6a836c3c507c941ae3d58724a05f14dc81750698e8620ac833c8130d793f962768fe4a0cb150482c47758eea412634286e8a08741845ef502785420e4a7fcc3ab07bd1dd63ba8bea8fa70d9c34a854b02a213a482490268e27000c3e987128eeb1dd45f74fdf8a62060c7b7c54b1fbd3d263468ff899f3079c7a44bf382a205c2253c48f0a82129a3bac77517c6066c5f981d3060e152c80087d510561d0c7848bde97e71dd42a590010fba1f7c40e87d510561d0c2708cf917e60c9c7b790431c320d9c5f8506380c605d2821c54b20021f54415874303060d6c0cf815114692fce3ba8f090eea1b6c67c8b932086060c2a5869109721a540cf835b0e060c1c5f94eff8a960dbc77f50618aa23dba82fc4cf02fd41761f28d2d96761cd23bac7751a5a2d0282dc5ed1c55415605e809f1b051cae3c9872a9a5b14f482c90549a47351c69182191a591eae41587aaa0b31b6c82bc6850dd54156829819120aa0c9c7dcc6db1f714156829837d064d414e29e81778a9a06fc279856882db05dc257816c9fcb123c7f25051813e112407d50478bb2139403383c5089e0f92402c80710091a8635085dd0d913dce0aa8fd88eeb3dcc3ba8b40a0831514823477597d61b6c1c08191068e07a47a583490eea1b6c8228bee8eeb0b14828854520021f6440c87330fba1f7c40e87d510561dd45c984e117be28d434c90410d7941460f4855103220e040ad81b9012209542ff8f1ca08b154434f87029e971aac7a58fc69ee72fc48228f731681412e1c88e189fcb1a0c7f24f73a0963dcc827c6db03223ee27b9cf7317d5412e8258beaa09b1e1c1c9500589ba4012825c37d1ee53fe624785411ff1)) (q (ReplayFast.packedGroup 6 0x13a40329110a4470eac70f4fb782ae3edc8665145878a45126b3cf510e3d35966b2826f04c609ec6b94d659aca359c1348e409acb097c13a8d64a443302460c8369169d487e0a88fb72155487634e8a56a02f405c35e514580ca451290dc4fd0ab5486637d8fa90ab1485e0ab8155144516e62dd85b909a54856296849ea42713642728a8709c6337a908c5a10dd1483e34e91e9a3d21562906c6950d322732905c15502e148261d5849ca40f0dbc60152058d2a1a6463d52038d723dee7bd8558a4031a5434c8a58a3ff1a5434c8c80a3fb13a43e88fd50d7a12e40b851fb818a03ca8fcc00704a947de238856aa3eb13fc27e8f12a3e711dc2b54da3a18e353e80b908c9a070f6c70f40f39a9e340c0798da2a3c347845f451f18e061c143528fb523df1a2c374512f8a7a11dc8978fa0a3db17646a451eb86e20b2c810503f8d2a05440c1903ea3c3478451a51e990521f528f3cfb323814796031816ca3c7150c20b51e1957a2f8c18191e102aa2f7a8f0c1410a6a40b47c74fa59e2a456a3a0c151030613740a085352282127c3db87bf19a61d047d2819ca3bf0eac40c51dd9e2a467a8a4c3c52291476e01c80b8a3b3024400f51d78fae3c94816849ea3ab05047b951d382a247460a08824a39f44dc21751cd8a2615928e5c7d1218d47260468254a38f3e743ea51c588da10ea8e1c3a70a5146d68da855aa38314b42ac51bf8c5210da8decfb31e0146ee3388f1a868b0d1437d51b989a206e28dbc0650ba6448a8dac36903161f5466990cca367180c04b8254a3631de43bb874b1ecb20bc7b251af8d2a1ae2563d0c7158d46b67bd90c6a3571b841a35159818a456421651a9a23e05d28d3c0c501f14696062819ca29b062c8a6462d80c642fa315c62d0c5616328d1c6990d7546862e984e50d2a0fa41e28617085246543d7519f83063bfa8cec183033d43b60ab90eca33714cc3d990fd0935466685d849aa32f1f1c3d1512d8f5e20bc89651958fa21af2386c70d1039464e34e91918e5a20ba8afd15f0339463e8288641081146363f3877ca317169c1dc51898e9a207a8c3c81d230b3efc2ad51838fa21ae28c0c6e10e1145fe2838408a1971f443cd90caa2fb0fa43e3517b898213440bf517980760eea8bbc525083945d601d85a7077d45ce06281a0a2e30f147ff516f8a5a135c22b83ab21f14406880849ea2db0154108516b8bb242128b4d13d0ddd3c662368f189fdf019c2ec8feea2cf3ecc2ac51658daa458e34f87009b17027c6c54ded8b560f026f1ce211bda08646f151618f621f6a8afc4b7085545762228ffea2b70da40c590cca2b314240ce515786b618543845155875219c47e04ff19fae3fc28a9c1552009454629186eea29f1ec441886fa9f270eac2998f93093940de81b849ea29b0db4855514b8ce2127a8a4c54902aa1a7438688330de9451e214900d0de945160a880c502de44667ea9118a28713440d95141a1ae127a79dc3e707ca126479d513f89ce19c425483a9222f445c1f0513d8a46107a807d00f1f8543b60c590eca2671a548994f1182a20314788513b870244e63708702a26f1ec43a4513589721ae2899c6170de944c61d48416a25f148c20e841700760efa353c5370e7a1e940cc8509080d19be7c6816c859b1a9c166866ea25b10a4895c5070de944a628586f69f3b334c7d38f659f3a3bfa25dc4bb16760f9278fc4eb1e3d188e1f88623086d1b960c882cb20620d1c1a186e51ec9449e2e48662a24b1a5437a4341868214a2891d1111ed64212890c1910371447e38c8834a23b0f9c3dcc7b90935446e0488cf8a2331d1c3d78f10a22f12dc0ba51158da2444e34a86f6a14b19c485245fd8bfa10cc1fa46a18d424284375511182aa05d23f7c3c50855176e2ed87cb0fdd443e2e98feea21b13c42b6510b89e21592884c15103060672793cf270935441e298855b030644163ea8cd30339440e7d4855aa2033c943eb855aa1ff0eac24e840521fb1ea43de50fb8406091a87cc49d1e4a43de3eb85588f3b14cc1d5879d09391c5e38b8808a1eb058400f50f3836206441c350f189c60b22877c5a7077901c6038849aa1db1b441b48f12a1d70fa421550e98a1210aa873c5591e4e127a872c1610275438e2fe8632a0bb41740ba4335866a1f1a870c6d50e093e4629b8141200a0eac7c847cd8e261f3286fc6ab0e0543762d183bca1b718f421450d99faa1f4427490792009435e7c6816ea197432c35a50d5884a1f1a860c5d307cd420e3e8908321820ea433884a8a1a717fc12b508982ea3f5484450d19ef60b22865c4b507bd43062e986bea1131f64164508799a61f5416450838f361f442e9907787be411e25a86bca0031b543804fff87d210a27f8c53121953fa67e08fc302960ef27ecc03f07793f3e1f584389f233e3424e4f4f8c2e10a27a1c5a307713cde0c390aa9e4700c401a84a49e3f14e42b24f118a8e4302415c44f208d209e7f89088904b15147ec48238a8a3f3a410c5531e2120662458f22902f151478f48118316421a403c4d921051ffe15090768ffb14b47c847eb89c23ffa043c26d010d1fa62a28fe883e3167c0f847e58a8a40023f1c21b1e6d1f7e10f8f428abf076c7a741a18a960682164c5450abd0b1e0f082c684930784164420583ba0812103c1dd040d077e0ef82488763) (ReplayFast.packedGroup 6 0xafe73e82171a6d0ad6018807c83bf47bc0ef41ef83de392413d8d7e83df09a41318d6c83bf0ad404e90090d521a9436a8705208a404c3158fb50be217fc37686e9201e150429e8543062a179c16d82e1071e0afc49289ab1d9a077c3b2858f13621fcc7a887830abe07bc1718dcc8f0739541968e4283df08640f747659d920cb474841df86ae1dec3c187650eb226c40ef8e909363163c324860a93573b1472b8e7b1d963a3410c832d172d249624282af1be90afe12d8261057e046c70a48d984d635e215ad0090d52408c15a48d788ba05547f842bf817a0afc6b24609800a003c0a642b5862a082a04ec2b50daa3d8c4d582c520121a94382904520461bb4374853d0a8640843458609017a027449289b11582235c46c8bf517ee18ac7da845f090a3652492c9ab0daa1bb481190090e0a0ad437482c520421a2c6f18bb71c9902764d586d50dda150c811904520121c147b182b50dd214f416290210d16182405e8de31aee2494195809c924b26ac36a86ed0a86408c82290090e0a3d8c15a86e90a7a0b14810868b0c1202f46f18925176f0c546c349259ae209ac6b746099bc61aa435283151b0e39346fa8c9b0c12188415d926f05c2359472280bf002e3ed2304c5e7124a18245db8c950baa3a1264dce3b1ce924966498c9f15ee249c4928cab194a136c051862b1936396e22290f69c7709ac13182e11c753936198832b1ce5361e354820a856b1b541629023056a1bb481082eb06562fea047c1a9011e037215acd8713561b5437685411bea402436a870513560b1437690210dd21a2c6f185430d521a948228d77017a391415a80bf002e3ed418a8e870402396a15acd7720121aa435286d50e0a411400480391f6a393415a8e871cb73a541318e5a9c8b006400580be9bc7079c2ff8de304ad37d61c7831723c1361e4d582c50daa1c1437686e90a8640846b48df5017a35dc05e8d8915820cc418a82e1172608647224ac193622b0404f8bf49aef35dc74b82691b0d35de13582811aed37d636a870513563ab416286ed204235a437482b5217637d41708e5d04d6391285dcb9304320b8472f4df584f6098c6bb811b1be93ab64d5838f0daa0c5c37686e90a820b848f08e4d9c9a09bc13b8e5c9c9b393413e8eac93571b544d586ec9e1f086410e8e4c918b231448a8911122e243c43285d50a6642ec0a08894935726ac4f2c2e10dd126ae16292752042150c29e85410a56145c80486a90d4a1a4426886d50e0a411481186e90ce21a2c4f28005000e002c9378fb50c5617fc146821105520abc7438f0f1355279616290210daa1c144f2828d052a17fc0468258a1cf231448a8265122d37e6488891f22b622e24f2c6e90d160b1493a90210daa1c1480482a905620abc4f282930bfe18dc6f1c0192025279681190090d52082c8228e870dd21a2c2a185410ce20b14810853d0a56145c352869109a21b543828f3101760064044862b135706e424289e513552ce626b90e693570e6418b8df91bc626ac55a8a2d17a21d0459c4df99bf2484c9014df99bf2378c1988bbea4eb150c00b800903c6079c1468293055e02ea939c45f1bc549c639587e0a3cf135c8f350d3813e03fa7bdc53104c93aa623585649cb3072c849409d9cb2028c04e89d09d0f48442f34e59931a02845784e4b811a434a71acd6d04f239ba6c2cd631c5e09b46ff4337866e37fa6bacf7b0d7935a62ff825284e7087c71a426589c21754848855a84c30984139826704ca3612139ce5904da35a2130ce911c8609fc6ba425d84e60984754825d1cb1098613082671c9509ce7488e8704e6390a937c0090016404a8b6c5c322d948763799201243925e64bc845f08d229f24bcc97f08ba25e2936c4e10ab549ae36a8f62a4d3150434486e6a4cf14bc2ac52658a5e11742ac40d981b6036400f52638076022405d526189c6119403282c91fae444201ec03d0082129292fc57f0b0a18ca92ec5b70bca15d4319421184221aa42e18708a3eb055c34c84e106de47d48e3d1c70ab5496e7f68664a4b33ae408e8d82a14b1f447ea90a4a1a3138423190d11fe90bce0ee81e105e514063a487b10e8e152c06283c50e5a1404215417189d205c292bc4eb0a7215a28dbc4e9236d429627490a5218d49562838428a14b42940b8500f8a2a145c1a44fb78d3213a48ad818b0e8e3edc3e8813d201d0d161b78345233d494e2e28210a4a30e5c7084037806e00ec252524f8ba63bca068d23d01a23ca691e81b7036a058c794524da0261c1a925c07300de007a7f8cff120094926271855aa48f07041b9839aa1ef0eac29687b30f4a43da922ce01066237ca921c523082d49060978129082645e291fc191036946f68de90cc81ab0f2c06a8438a1f7172487d523d831a05840d951018a5a4402872c18d21c948ee0a78824a3af475c2ac4f7d8ce23df291cc44523070fa421650ffa3061d1a87ac16321e93d3e22c83e9078a3d3a86dc45907d2436c87f52278a76489a91bc14109ba060c7db523588e615aa919c15502a22a5a8a1c6990d2a2bb27e6d1430ad213042618fcc8e1b1c3435e51438a2e14541bd914306f61c0a918c5490a8e27b2917c4c10e0548b62a39014a3e714ec8f944bb8a8e0f1425d50bb89b642ec24f522b8ba638aa83ec53502aa41f2914c1832155489e23c856aa44b))) (q (q (ReplayFast.packedGroup 6 0x4a7e1b08f7723c54a761af81511af23c547b8529b99a63e9c0d0850b22254a6627486bca5070fa41e29282a52f39441318e88a52b1a6434a8c6aa5270e9424884d28ecb17643b252918a5e155a947c0ab0162007a861c4ef028a430a946c44308ae2c5a038c4db00e14a2e167813a82b315d42bd85ea8277056409d52898b521b9a82fc4bf20bd49e61af9278a50f122c29987c4913f227c450801e91272254449801e8f731ee41ef52858cea19cc12491838e2215c235bc6b7095a1afa806c6950c2e1bec8069182916714cc26d85d3075601c603886be916322c4459801ea5071a543688617228d4a061b0835d15d949fe2a48fa70f82140c889527d88e6159c25f84c3087214940d8527b8a6648220b9c1550d3213a43e88fd50eee44440b982f50b92017410181f7048d49e61ae836116c11d9e10e8766a4ef14c48e352758d320992939c4e920c53fd626f8ff4a24713a48914f9389b23e4a3cec4d90f3949be27491a296c70d945b14b398a5a2ce2888c4e92109123627491108273123409c44f58aa213d2250c5a709413aa629d8ea8817f023405f504f812209420f8c37d209d076e0ed81f0a1f3135c29690f88d4b056c3524e8d89d63a3272cc4f31cb13f360e28fcca3cf14f488551e38da20d848894fc98db63d8a168c2d11f913f2e30b92550df11a960de8fe68bfb1aa43528fcb1f6a1c12049c529012617f28e0c1910aa61b6c2a18528a37f06440d851a787d2235a27ac491074a13d434f84d2a2e7039c0964e3d89d614e47e04d23874e16141d2857f08e645ca3f1c7e31a46087c1128e3c9dc713c429d85689dc33b8475986411dc545ce3188436a1ef18c421f4e83818601740944e4f8a4e1bb271cc5d310fd351e4808d2b8c2e241a3f1cd471d06085c734427384e6393c3f18e39044234aa876c36d0dee436e25c819ea17711ec766433b867614a2843c25d0519057e355815e9fe31b6c2944fb786da45ca7b7c46d1d99252622b844b12913b361d183a723c53b2e23a8e769d930e8c1d38543083d39de1d383a5237d393e1398d331c9e085c73b4ec7846e37d2762c4ed09493ab627a8491074a1a8c0afc15f09a53a5e8f3819e9d2b24b41d589369d2325541d589609d1f0f1429b84e70756050424e879d0f6e1eac86d4e8d8a721292250c4a1077d17ee2db85fb0b1939f62798f7e9cb7396c5f34e7b86d23f7a73ac3691f6d39ce39b8fa92119396e06289ae9caf421c0d14e5589fa142c7b74d4f89d2353c8424e4d877e105a721c9db06d2273271dc1e903ce0d2a3efc1dd0fbd38d62ba82009c5b02341284df58b4a00e41004de38d2a43b26e6c5bd1b0f0bec1054d79831642aa6bbc4e51cb535c62d2823d006608026b7c2cb0715359e013808517272e4c0fa4b7793622dda69bc36d18a5021e2cb8086841f014c1074d298b86082a693c61715a1347616b83469a3701541044c9b8be6183264ac36706de2ff2198c33115952fde029820c97eb014c1044bb78b7a083219ac69d21d90cce199833496a70d9c1b2836116a52e4e6b380a496c70dbc1b58b62958301244ad49b186d232424d5c5c3041925ae07480e292cf03a405d45c18b8208124adc5b30409256602585b10409254604886369297060c29881989227074418b81d491cf135c8e0450f8a32143c37648dd8b86092a177c4f30ad10bb617784b905d91d9e02585b1054e1d9c10248db89e607247ee48d7878a112c21548d5929a252c00f48d189da1504467c6831f81233631383c9086d231630a843e914b168c01a83be911311248d3487789be112c2ac486f89be0b22378c58f0de1217623a82b30cc5210e02a821084c3185c7a7869d229d09761298259011a0a520efce2d1c1a192c71440bf850e00e405f409d8ba6229a00dd0230daa1c1404e801b03be004c37686e90a8214f42a1885d062a0844005801905b60b8418b90210c6e097432c865b07320ac415d80bf04c2236c5c988dd24e6210a12ec38f04ba0a348f0485da0124114374801b03be1b5437685410ce2150c29e852b0d22408c18a831710ee2314428886f04ca232c44491d510b921de48b887f12be25444b588ab11ae259a437c91310ee229483e895a90a3257448a887d20fa229a415c8cb117221442c389588f07217442d886f107a161e062882a87eb20143ed42bf8a82150c1e0401b83ce078c0f28579013a40243548691208a0afc00d83f5055e0a2c1cd81cd022a179412389ab04e6234446690d1119d0fd646a81e703d2078c04e86d504c21bb400480170a8602fa00dc1e703d20d0c2c381e30036005c04e9009098e1b543828551071e3e8431482bb07ea0e6c0e381c1032a14a42a0927504ba478215fc1e703c607a404e90090d521b543829045057e1e0c74386ed0cb2150412e828d1be91e0e0f381e903c60274473878304c2235215fc315057d239e0f381e305520a323c1c009002e02e215fc09d03ce07a41a181e311820afc3c188e6857f00240f281e900220afc18b80769357079c0f483431d8e3a3c19688e6924b169c37447658ba62ada139c273044608741138d1a84e709cc11282191a4d077e8f781de8be317c43b2427384e634723b2ce5304f6360a2f8c26f1c69077e80486d50e0a077c93589e5013a404c2ff86e9051a37d416d825c8bcf270404f8c30857f0afc11282191a51) (ReplayFast.packedGroup 6 0x1f943ec8ab1177a28a42e9815121b220945dc813d0a824d1a558c5310e6628ea1bfc1830daa1ac419386ab0e061c041ad82fb0c4a37c41bf8ab115e30d445dd4ab189ca1ac42ec8e2b0e8617ac10a85a51bd10dfe7ef833186a228ea17bc2f709ca4cfc1bf82cb20422aa45008f1b02a219c47b542f785ee2bc49c387651562150c1988aad26fa428a198d38909460cc27d9d2ed14b90cc639980690a5a4a7460942f795e21ac436a832720c2209c67a86d50aa20c9c35587030e020bf417b862509a638541e6800d0c6e0cc46ff4af18d6249ac27b4ab195e227f45588aad24f20d7c7d98d7895e34e2439980690a5e4a745785389940a431c5085387941e2bd455a806925394e1615092aaa70734646f482171be1064e0a18192a7030d9c605537b89c24dea9bfc36715b54df655482a115ad4dee3c3878f24373e9c7df921aa6f33ecc784537786c62fea5b6c36716d94dd615085d525550fd61fa8652a03b14f480e52ff86b60d7c9b892fea6e71a347b353719efe13048045329a65246647b2818316554a9e9538f7903062bd29b7d36f06a232941508bbaa6df2c9c1508ab4a6db0a84523529b99a64a6c0d081831429449e34a86fb0d7a1854893536b86aa28d29b4c305144d4d9e2ea82a10ca54d3e0f481e7068546669a78f02879f136c24586b52332204c40e87c11f7e0f3c2ac5365832e358a9b1c2b305294d861e2844307c14d7e18d8b98a6bb34b4836535b8f6a1d340ce53598fa24442386c4e90d321c327e7c46f1f9d4d5e02e8174a6ab17b471593538ba617645e44bb5976a1ccc52d528b905e1f4435a520982a23c5c0ce479d82a232148678cb8878f1ccc5cc413388b21e72038c53309b6122c0ab86990a961764038916b25ca1c344098815078e40647d38f2505e2444c90486cf026545ae272916aa3bf027c8ef521ba436444a0c9c19325154d461b181571ef14d3e9948746a69b11e47a3534b8f9e202a71ac039011a0a1c71a82548edf09243b78204a653054499453498e5e3dc297ad2f5070a38629a3c463210547f609e91fca65713cc9954fb783163eda7b5c0690bb23daa9a2c1a30726030c14b812e83eb167c0fa53438c2a4c7a9a0c36315914cfe3588326a67b05c43a3528587564a148b84f3d9e7a18a423885130a2a10dc2668700a2e3110c8b8533b89c20d9c34a815125463954999c7d526663c4a99cc46b0acd4cd61c886528ef31a640ab82f10ef23efc3a59334a66f42dc409881d19a63efc99acf03266713fc2ad520389c2480a992c15726491c5e3298717085d44d62579134a6630314608532f8d320d8c0ab82f50d7a0e4c3b381a2a65b384468c82211bd13ce679c89728d7f174c27287d10d7e12d47fb532b88fa15b287fcf090d3243fa994c69906c605c2991c29f07254bde34a8264a1d711148754d3786de34da942d2f7264504ce0999284a64f0eac9915325878a1c32991c4db0a66126a990c29f17414c7e355837f23014c7636a83850e051a2e345867f0b194c6e2388f1ea6333e142f2519989b6466298bc6710d6d4c569868a6ea627175435b4f3f9e7e1ae2988c36714954c3e22487b2a61b0eac7a1530b8ba644427b3c4eb1ecd4c261ea872c8f3b14cc2e992090f3a3c9425a88151fed4c1e34a8cc6a60b4284376515590263fda35fc7d10f361afc8aa83dea60705c4980c78b072544a6274869506ce44a297fc36718353d0e70d8f431c413cf6314847123ee3cf42b244b18a9612c2954c6ab0e0112c61f480c508924aa40ce84b125fb1f143a24f6b82ea3dac35b50c78542175485147df87d24a1a0b8c7d11faa1ddc88890c702e23dc417882f50cd604cc3ef52f586be4bd297dcc4705422e823efc2490ede1f7a6b7c367189510863ad842104910d2e1a58d6f06914be61b18c04a543334c7d392a0a5ef1ec43de52f586c6316a979cc2306be3052978c06902e91abe2bf85890d5e4a4a87bc5770afe179281bc57f074a16141d390f69457136c81b497b9456019c4bd4ded9f4e1bea020c0411bd94bbe2ec80671a914bb61d58a60a5d7019468c52e987d20f1439687c8a5cf24941dc52e58d2a1b441b690949d0f3e1474352e3a5a2316a970d1b106de0bc2894c6b91026334c7d391292155405e34a91130baa405a96fd15b1765025e04b8258a5bb09bc73752db83c6079c14552d99f4e444a96bd2d706da0da464052d799520dbc62d52d5a18e4b4e8c4915aa5a3018c967c5d522454b3634a815121654b2e062842a9c87390c1b6836f138d01de0288076a5931a6434a8bb2950b136c2748a848783169c01d83c0a58f05448d252c58d561c1a961c44524cd460e17882f5049216d48c14f658e8e3d92960c3cb087d3e967d29272a57f1b5437652bd851a1b6412e52bb8d2a40f295cc45b078a4aa2038c5d90a660eac03852b78d2a42ca95ac1fd05294ace1b69114a5633a7c1358eeaa55f0eac76b4f2788ae0eac7938558a55b395437b52798a5e492281ec151207946562e9919496db0d8c1af8c5e96a72d4c93c8b6ca5570d9c41484af1e81428e0c5835f21464a9a954c3e9018a067489b842aa547334c7d392a282e707dc0aa86990fa21ddc0b990c705e204f433882c505cd4a9e0c5835f1ef14a9633882e6a2ff13f48bf48298d2a0d9c1c98f790f0e142c41452a386ce4a86889850b2155)) (q (ReplayFast.packedGroup 6 0x434101823b0ba61d0c14b824114961a5417b8ff71026205440d8cd31f4e4a6c3d28b3b033e1bec06184b70c2e191c32083e500ba04bc094847908e602648bf8a788483060c2728271243e04f40a09373188908ee101901d148e060c2728271243e04f40a0937319c5080e1b38363060a302a086c045021a174c715863b04261ac41208231048a08ec7088df11a3237a414e8049004648440f685e50e9e16b43878204821b0afc0b980250306011427280e90942174490086ff14aa2a244398875151a055c78491b126a20ae47b28f1306aa1d3417a87d10d9a28dc41a82030d7a07dc37d85c90ece449c3788247021a369a37fc7e50dcf1f5466986979e1228e22e8cfdf04e20d449948c8089430d8c9c041738d621b540b9863b0ba6128429e8e2b0b9b3e1478686e689430afc0b986d5004a12841a885cd0ec629522e6c18323323012250d0d10d22174c0c184e50fca118c3ed8697100a0d6c3848615266905ce272802502e6128429e937106b6495c80e86d50306291c37590ab243e05043388747239631da250d37106b6495c80e818320c2291c1a8921f0282327a0b9c0250306128415f835102e631f48cc8a8882e71b54012804505724be470c84e51f423da47e492e71c3e0d540b98a7b07562a0a0b9c1832156487c3a3814118ea05cc5fc44a1804a1f943ea8cd31e120afc6038025008a0ae470887e50faa334c3ec87d103060e440cf902d22690afe1828044804b011418d8024807f00fc25040259402009456d827182a213942a5869506ce4a8c5dc88130e5e141428582710d790ad634a92a322a9062623184e50a82420a02fc463057d009601280450b9a0ad419483050dfe055c34c83630ba2174c7fb8813103e334c80c879105e60e4c14e83590f0228040ab854b2246017c03090ab0a0a06240c3870d07421c4a2e8cb2724ae489c9738b2124462c3a15ac5cd060a0ad45088a051406456c34c875e856b0ad42a581510ba2174c37f912322220174409881f19a61e446bc90ab268a2bd428284730e1a0f1457946ff95ce495c91392e71c3e1a4e57283ab15c1174636a8b2715ee2ba429e903525a917361828ad721a21a64564459f88c60b2227bc5431e350f3625f843885fb204c90d881c804b011418d802484e33dc488983d5232100960128271203a2b5215fc7d510dd09c656d933b140108a63bf87f480af1e143b04025808a0ae431d80e90daa38447d0805706523f249738e1f004a38ac1eb83db04e23892012c213048a08ec68c8de9004a09bc2cf81f30ea20d6202bc6d500ae011415c901d0336209c98e82290b920afa138cd19045e08e408681191be237a46d58d6304e21d9a15fc2b51c321bfc330422983364c7434884e50d7a20747df92f50daa3e8427282c9251a112c5844057808a1b542a8901d0d62066c83086ab104e1c04381862505fa08a4715926b19ea0ae427b84d3079a015c03792411a063462114c6d50e0233d42a882b9203a178412286571a3204c4712812f07b2022402b80e71c3e134c002801100260afc27b925b0dcd01162e68693030608a402284e50a96174438a877325921da42e98bb117b62f5c0ab83631e1214f427985671e261d3423985030f860f145e74773860e01123b4c6b10b9a416a38ac5d104521c5402247638d323c243afd1891fed1c5673e8ba08ba3011418386930fca1f546698f0904522e522e6c5cd203a08a45d045cd808a08a434987150fca1f546698f090ebe18ec0748ba70a62060c27283671f5e0dfc82086cf0d9a17442e68355054e1da445f88c30fcd129625290ef1f851d7e36d90611e923e845d692e724462eaa38ac2290d260d445cb469384522aa2163c3c510de1f543d5915c84531ac42ec905b09ca176411482c70306011480e86930d2e1f941838c048d2f1f543ec8cd30fa241e40cf469384520e441aa87750566384233cc351183508a633c82290bb22b6c9be92aa8cf308a480e8ad526fe1764272837f15b50f8e8c2878e86ff1a5417b86bd09fa461a17bc69521290b1e7849189210908a62ec86b104510ad61af836315b908a636a8e2b1f0a081e90885ea808b0114513804506fe407417b84e50bb2081c0c1931126da1d0a103c37f203a176402282f714224e1450a404585ee0114103818317722e9a103c04506fe407417b8abb0d2a4a8c4098ff7156d01160a886b106fe40742f6853d05ee13942ec87d300d242cc7b5929d02ea448c34884b50d2e1a4c193872f0e6a334c3b18b3b07ca0f8c2208567098601140c190ab06b64bfc16583010722080c11440458b36345c60d82cb1c260b1c3b9876d0e221c543bd875f0cf20d6424c82991b9208a415a8045040d0dfe5178a27145e29142ec8a2f06fe0bdc27287e50fb21f4435e8695149528be1bf818317720bdc5178af117b12ee60a884e50a961a5495183671e26204c39790ab0a061af47b893090e8d2bc617b837f145e05440c184e500d205d43978cd31ade067a517c53126761ccc5d3437f94020bdc1bf8ab526762aea1bfc7d300d24a7457d8b2b09ca05447b586710e6614ac78d42f789ca1ac417b901d26e217b492b835b06fe060c71585d30bb22f4c5178ab18282487a1bfc6b10bda1d9471542f78d620bdc830832685ef0bdc1bf8ab115e22ee453190c715112ee60a8936f25e64a9a558c4e506a2) (ReplayFast.packedGroup 6 0x1dbe26b876e926701a485f492f8b4e105a461c01300320e9406e8438917f1eac66980c50346068425b90e890eb05440d142fd89c20bf2439ce5502a2138434a92a12665209e063861b0f99208e1d590c08feb03ac69d4299818648e2025c04b05311f9e1528c168efb12448e1477988d20b223b7c671242917066f687d48b63119422589dc89f3119423189e087a70fac21d404b89c2055c1b1882307261a64150829d0096156c16484ff0c9e41a4781404b8d32055c3ea87d919a640643e8915b03460bd435e8359009616c42e0877c8533138499b83630ef219ac0ab88230d32152c14c855b059213fc27c8f030e8e1f4439683d30d790a661b183930d32055c3ea87d919a640643e8915b1e06068c99782f50d7a061c02582990b621dba3e1c52d09350d7e1af93768f3b0fac8e247858a9e40aa3c0c46500ca42223bdc07f0bda09ca3b9c4e10ba6167c23187d923fa420a381c70308a6456238ac0c50e290de61bc8a388ea301948874715a2b21c0e25b842e81fb019407e44a38b1a1b8c7f944a187d203148af43cf823a046c33442cd8a86402a15fc4630941080e6a08e63042e3a02038c18900e2236c10180250e2a01c43c9929509ca150c15f802503123d240388aff0a5a1c5456f81570f262c1c94a84e50a86152c18d8aaf0bb24b941e791bb15dd0afe29884a30ab63df478d40718312009415f84e500e232d429e84f31cfa40742b38cb9196e1104239869519620f1430b9195225901c60c4870309e639f429e8567088211cc0128715203a1dcc03882cd06361dea166c5d3059a468465d892f18c624cc3a842cda52a13942a58cc718d63304245932480e31c0c29e818909e6159c23980250e2a39f480e84e50ee6152c6628ccf18d2250449e836f02ae01c418d82cc8ef713942a58ba902ae0b323b9cf4903110f261e484d28ebf185c8a78ffe8e17256c2d9870a8ea30dbc038470384060afe2728189004a1c0c298855b0fb21f4415f8743a2d64d7a15fc7030a6213942ad87d90f361f440c48f49004a1c54630845706362ea42ec9047057d1c5618381888e0713940c4802506361c0c57e845724ce1f643e8916b155d1c0e1838ade89471384298855b0faa334c251927722b63242251cc6b2116314a24fc35317c509062ea90848407009461141898482080c91381888407009461182030db63e840c4423b8282127a101c4a3040600947ef823b004a080c2518531060a1d42251c0251846080c39b87d71e4a14c438186d509d206242518f5b0282452a381c1890d1a174636a8f5a8947009461042718a6249d20c4c025031214f480e827114d629cc22c85d3094629dc2e88a6d08e63d1c98a45d18d2a13942e9845907d20f1430b8f4f228e1ebc36587d1206a1ad2251c53d203a29cc36a925714de40d44594271804a307401282030312407413884a309d205442a585d1184a11642e987030d2a1c34182871508e63d0c1d58c6526b23d9238ac4e91f2232ea381c459198e0eac7478f4308e633022e8c70309d21ac42f685d1059a11642e984731c411c0e27490b31f224c1a2e8c4e91f223312254c4e90baa42c480244a38406062413881510a7a00942518cb9219e12a464244a38312080c29e84a309531a3478d44a39e8e11cc275827109d2054480e853d004a152c2e884a909464a543868c911cea31aa254ccc1219e321a251c025203a0544138854b09d23d1c23984eb0a7a128c18282cd97962f245e286950e1909c60a8853d0306009436a8f7f26e2495c2b584c106b611cc38090ab0c2a1d143a387491e4a3f543d88271200a32ca138c4e922e232ec0a0927a8483009451e4189804a28f4101802504e209040c48743184506260128c231f921a340c181510e6e1f54669819d01861f647ea87d70e7a150427480250f3a1c0c0c4813d09520ea438a935705991c56667908b19190b3622b87370fae1e942988025057204a4097809908ea1ecc606908b1981090613884e902a2080c0c1802504821c5465a8cc302820eac93d88190f6e1efc04c80a319a61c645f1819d02de0aac74142419f9200943af8cb5059a13a40c18240859b1a342a084e9030604f47e184a909820ea497990ab0e8e1f443cd82cd1992174c22c9076859b066c166931c831304f40c447698daa49a42fe475f9f92060c0a887370faa334c0ce80c30fb23f543eb873d09d200943818fdf06b61d7a381c15102de0174381475f8d1a150436a813d245e3f0a381c94b013204a41558be306a6028c64243c782823082138c1510406009438182710a6e0f1c5e392b719990f1e01283c68ea32ed4399908b17951d0e1018715804a1c52389c671235d1c3e0a0916e8e071b5410180250e261c0c387471389d2054438985d30e862f1c65a90b300d2116425a905c8e8714c41e3471399921b543898fde8e2b05448e88c208e1f1c3c389c35b21be4cfa387c151030642ac7ef874719863f548024703a67e0b3636a92690d561c0c380835b1fbe24ec49c8fed059a3ed2386c4591e9e185c1f483c50f5e451c281872c8dff3d5c25445fd8bfa1c0a2e8cccf219e32322d6c69122ad12862258cbe857f3fe4632427199722f0c9668a6a84834bcc90f423b9a6e26c46354203804a2b320b9cdff04d638ba086cde9042a37c2022c671216d0096022831b004a13940c1804502e6)))) (q (q (q (ReplayFast.packedGroup 6 0x13c45f682c1054a1c341fb846b17ce0f143b1872701fe026c3cb81db0f421c647ab41db97d20f1483683e10b9e175c1d483b11c7a3a343ca82e50eaa076c7294797878a151c273848b028214d45e1816f0ce21cbc39a87c116761a4483685c90d911d8e273879b1faa0f840b783a9027a05047628be88ac70ad45f7876302d215a41c791e11e3e2af40e28b41030605440e689af09ce01942b1846b20762f923b1c169071e478409e875f8d0e3d9a2b1c9af00ca139c72d9208856b05a415a838f23c23c7c2b18cc517bd158e2b481cd135e019455e81c51682060c27492091cb611c48db8bec856b2f8c55e9097056a2fc42b184a59b4e0d261c081910dc20d2215ac5690ac6070c4d78abd056a2f8c274869506a22f843af8be91e3e14e4275847708e22f9405e8be70a6e027c0328d010f3212941d482e31c791d7e0a08535145619c47e94563957a0ad45f184e902d215a45a081cf06a2060c23e8be123323c7c5ef8be920c205045f88367243d0ad62b18be317da15a455e870d03860ad2386cabd17ca2fb45f189af05820a9482a456397c62fb4358853b0ba6158c2b28479135e0b0403282a51d7e34d412285ec8ac72f8c5f685690ac61c340e18abd056b2d0415a83510ec62fc48218be08e1b2fb45f189af0582119c1528eb88ad33da451a870d0a76139c6638bed244e15a42b589af09e21104235806517de2f9c2e983c520da1e5c66987ab1e222d046718be305820a94708470d8ebe2f947b48a3517da3e1c5f7870d135e118492b8be90ba601945ec8f929ed7030c0db4f698a7a0bba78bc06309ba3c5c6bc418f831e06c2743c69525164aca5e3c6d51d0d0dd61ba801a82f3116c1d58bc6821706ec85c4077837e356a018c179006208fc08580769ebf1b54791c53d0dd937067ff84b50de936fe29d933898d33c0c0c1804a8e130c14384405980b208324d4c4e12206478a497c4770a7a1bb4374912f0a4624ba252cf2309492376222926718d21f52384c7090d562374180449f86a2127a125c5bd049525ee4bd80691351356e279856c8abf09f42af4d59a1e60e2a363c00d000e01ea2cec59d1b8636fc10a8dc08b3b16740cb8d588b3b065c6ae82151ab507ce36385ec8057167401581f29ebb07241774f5789ce401a7a1c36f04c13cee1bd801a9e2706340d84f0d83960bba337c66f067112863d58cd3030612823e1c4730f853c1e0ae81bb01a606c2747c69d25c10cde70c83371c2939e61338f60802b085c1108e78801f003c00a80e09d07111c8064b0b8a5a14bc2988b0a9d03060c882855c9ceb422c5ee4e6384363522710c28d0dde3c6c36c82589aeb13846ba4e1389c2441a6f6cc7d1b9349c407d4da78702064489c8f1d09a2446c0dc41a58316055c1b481a499eb024412c44af800e0382049c09323710f9625784b707c9210e888822709190846108884302c606e2671cfcd038a2fc46718cc717d9338e92b8be909b6424c2618fe70ba62f84368830317be33361b582f6998f47cc3af4cc586062f8a1b8cbeb17be2fbc1b88b4084af180412b4cc399823ea48f14cc189c20b22216c7ab1f4e10b265fc62922c9029e04280a699671b543404c918d3a0bd2646c60104a531f6297845f0ab931a62a3852f22f92f5e8359050836f06fc0ad90f3036d03f623280fc97570e3c03847098d561c22216c42f085a12d489547c381ae1f0c0e185130a2e10e426781b096db1f547d391e30fb21a540aa836502e11c5622987150faa2eac5b6419d87d211240628537013e060c0ce8ba90e8a1d243d28729231d06de0ad81bf036d1c0637087008ebf40744d78be5157a02f4801470d8a7a2fb463e8bf117ca11642e98bd7146a1c345f3847318d11c3627284590d2a152494183c50e1a2f843af814f02a20d6c7838b4097af13cc5eb856708e62f9a63ecbed17ca3dfc36a853d24ae1394260856b17d21c0422084730ba60eac30a8be722e20f1484d4c77a0fa2f7a634cbe51e8e4c345f44bf988fa44321b8cabd23ea2fc40c184e100361b541ad83711ec628d45588be886e305a46348b41157a14c45fc8be106e20dd45ef91f517e12fe62708bf9236a2f7a634c6a506ee0dec5f08bdf17e22af4632c5310fd5318e298855a97f30c1c51a4bd982822af20d1c3671f4e334c0d147158f56334c38a4bad801a09625b6c55d059213ec5d648bf88a612ae45f87d509552d4e5b68b528f87070c93e460389ae1f0a19cc4d924f5025e301809685ff0bfc19c8f5d1ebe09625ebc44723412f4e2738f3a979f13947f74501889e14025e4c4e521952f1e26c911c978b13747c84bc389ba45023ccc4430f312eee2238e8e976b12d437e4bb183163e9c66986d121d92ba61b38617156d25060ab8940895703142298ae9059213fc27d84ab034244dc9654bad895e2ea25d5c4ff0ab92ea6062935b08591c0e062845315d215741ad87d50e12334c3d586150e052abe7ce8aae96430d9c7c541a38342068c28584b295e311944374ae988a6157445f87d4956f334c7d386f90df6142c86d4aaf8faa15724d4c065135129e67eb816e94e74d2c33b4a6f8df612d47e54a6b989a185c61d495b8e5e3f5466987d912b528de1f592c0945f11a431649b19f7e1d2c4add24909fe42aa4a5c4e302a20dbc34e91c71caa13fc78949418d3a3c4a49ec4ed1f89) (ReplayFast.packedGroup 6 0xf141d583e926c2420421547a98f52101a4ddc9b3138a26244b989bd137248c44dd81550da21a740c2848b0a6a4ba240cc18509ce0eac04f81411031427e0338065144d30f61cb8c3c946b0d4c51a4c3d86e60c6461e8c151832427c1bd837318360d6c2a08acb0a6249b43ea8fa72226428e36586eca13f0dcc60c837717f6304c2968acb24da1f647ea915321370c5c51d4c3d862e30f284bc6d122263ea49364c779472425c525484398162b6c4218c50987b0c6421a837306ee0dec61e8c7718162b6c6288a4b10870e5418a8843174d31de63b8a39212f28046328a48a12b26cc4c48c65138531de1ca83150dd219c4346909518ee2b4c1a98be898ef14b463b8ad911122b2263bc35318ed4256170828d04ba41462ff815982b2198261ec35b180a312c4df8c49148a1b440aa8315174249cc96c872e8d431a8451fc3a311a120c618c8c42886b28fc21a81c106f620c462587c31b5a3ff461e84eb189e489c6228c3517762b6a418c43503820dcc1bd8831182a1f0c7fe8c110c6a305c7a7c6171c6120c618c86d1147e10d40e0837706b620c46028c49072a055484684e9105e0bdc3bb8c91062a2e8410e8e1090633ff43e186d1147e07041bb835b14d6444c418882d1e4a36b42759227188230c48288ad694d70dec31a8377181230ec5358dad19f613548a4483186b6444c41788310fa21ec49138c011e9e4c2c5ff4c01a616300251fc435062e07041b9837b1476292c52287c314823e1c7fe853d1492291c913856b147e110494146a189da1a8221ac435062e07041b9837b06b60c641ca83152136138484a909715962b6c55486d10bb20bda84bc531212e210c5cb87eb174d425e29884e10d3228ec52586d105ee47a42e484410cd1210e39b87d91c221f447ea8842a12b138434c909f212a14c484b87370fb21fac70887d11faa210c5d35097a12e289a84fcc17172e3dec565509595b62b5c84a8aa8a137292460c8c511ce62b6284bca3b1496291c84ac6d1202d10d61bb843521130c646044435862e0ddc51c837b18160dcc5fd86d106b6444c4198fbf0e6e2b220eec1dd0b6610d27f6c5430f090d1e0c886db06e63fb41a34fe79b5a130c7f350838ba60bda5f0c15517c141e61b281551eae49fc3974be180ca139c5f08174a09b0a941b289af209941de0aa869906ca4a7c98145cd8daa1732835c3c5089a185c92a9124a0d301942e984671fee206c40e8b3b1eb23e12831d2a110264a62539c23b093a166c539505d8ce208ea82dc1411fd529be0ab91b1192126be7d387ab0c2e115453744a1889212820cec0c5054a067425b89ae8367056c1c381b2a0ab0d9c558505182820ce25fcc1c317f1411e23e91e6a08714143964feb89ce3faa81dc383258940ae3e087b7264d4036062844f078a054488c8f569e2b3c547ab4bc582a22f12805c53b1e19401e2aa809a8f7313641d58443078a1ee27ffc5431e313ef67de90048c0b18843024def80d242723ccc3ab0f3137766ee82231bdd2ac60c184dd15613fce2718fef82aa418a350c8d10d06150449286a09fdb0b6c374420b841634a435490008413082c68d82090afe00147944fcb803200740ca877c9f8b19c46594f9380d205047c94dfb872e006a0bcc53302f137de0e692349bbf11dc78f479780ca1e5a6c2c183243d140627285009a1f10e431c46c78a521b54795426784d6099c6ef8fc50466099c6ef825b0d8e37ec6fa8d848d8f1b1c68782671bbe096c7aa83db1bed1b1e3638fc584ee37ca363c2671bbe096c01982351b0a045c36380b884cf099c6ff4faf9bbe09ac6f34f9784fa098c6fe4f9184b602f27c5c1c900e13e161f28f569efb070c7cd4f6982aa4292788c367156d12ce41687450da212cc7cb4ec583b207540ad912091af0d8c91b44fb89c2112c27d88d70f561ec43ea88310ab213f488944fb89c21a5428384fb23d122268d6926c893b050424e418983a606222e0c3671fbd05be2e0873682a7011c0a9816e8683073479a433f867e0d0211dc5350475128604f84a10e4a222272dc02f00f2003405d4e378a6a05040cc4dad838a424a6d3c537013e4c3a6a8d0a7227d338e2a08528998f334c8ce4bf183923e1a5f5c19102b606ec0d94be782b606ec8df4be59b921572288c51109a520a60a8882897c33f5498046c98b461b225ecc54322d12f5e2099262972710c431a4b41a01e41c2101cb411c6e087c1014b4183d6089410149af87d22f5c21547958d2a1bea3b1c38120891d5684f855a8e4f1a34374470d81d605ba2e7c13d1ecd15a60c193508ac707a40f3834c87c3101431e83de8763056c0d8435f854a270a172cd5d01d6344215ac35f16860d745a2415f8aa2057a0edc27f0b322e4a071cc0d168e0da45fe409b97d6026c51a84f301c6072e29e856481c715a40e581bf039213cc55e8b41135e0ad40718e5b05ca1f745f280bd03b50b965f189af17da0b041528dac856b11c4235870c83b7027c6a8409b97d62af415a8bef03b6158c5f185690136070c5a082b517de13c40c183631e0648dc3a38be91faa14e43438fc3027a139c905409b856a2fbc04d815503b70c245ef409b856a2fbc8f389af056a2fbc278844109ce019404d847708e22f945f38537013e1e5c3cc8be90752234204dc9af056a2fbc2b1856900ca139c2b0844117c6)) (q (ReplayFast.packedGroup 6 0x23d42b088988d8f497c8b245618746112c46885608b131f549614561926e138c1d181850282205c87c8b3901323a543388bd88a1b459c8ce442f8746234445c41a58a8e33b468290d51a9906567cb88f5032a15840d28bf1109906960d288b5037e3e1a0d2c54d1d5a243419485470746066c0c580c5034a1d34468853d23ce22647e5893708821b2c36a848b0a6a251c286842f07d2250c84a892c8ac30c8c0cacf0d11ee23d43a48f970b12065436383e907ee002c786801d029a153419485470032122c2998f87038a073444280bb108206140a08449013e40bc6aa873b0ac21f1c3658fca8d8f13c46d6885a832b23d47cb87490b123c343cb819510da1b1c42d479791722534363c1c51dc5065647a87491f2e16247868797001600740a6854d06520e9c24880190afe004c46a853b212a3cd403c81c5032a22144208fcb1176050436a80650d8e22f430b8d0891ab13c46d688b68f2f13c42a3800b003a006400981cd06823f7428b88b711aa3ec47e6848b09ba0f14487908912a9162627888b510d6303c7868899121a24dc2c4892d0f2e21340e18fdc8f2f055484a894308aa13c43cb458986523c3449b848b10d622640a08535030a13c4607801d0b120b54005814d0a8e00641fb83e91752213405d809f205e354c199873a97532fe45dd47499f2e23d41d1874911a2479c2208fa910d624dc5d4884d08fa22645ddcbbb12852ea61d188d1126e14cc0a883e9031612c45d486cb0da218548b189469f533e1c29e83a311a2062c0cd854d065207347e586cb0daa1ec45da8fa9137a14dc2584bb587d2062c2a38533250e12c43a2914d10a91ec61f4818b0a8e21c441e8883250e1d147db44b182a212c23a4cf971f0e479c3a487b108f20c6442647b1925a07344274749a3ce11041d188d111ea002c00e801900261d2443688d509ba22740a091448e93062c23b909f02a246943a38fd50e92426c7f58141114d1d268f384410a7a15340c58151234a1d1c7ea80c503360ca47e586cb0daa10bc456905b1f5d10be3a688350e921ec430b836d176a10ba84fc477018a479c220853d03361534194887d078a3f2c36a88830c2e473c7db44f582b613d284dc3a311a225720d6c69f035a31da84ac4f10fb9340e6818e2aa11305548c9908c9f5f0e8c46889609f530e8c005801d0032004c468889e9f2f0d4444841ada08a06b47c34f0d87461a1c71e4efb8db6393a23bc4771d99393e2a981910ef937267e68cfd8daa3f2a63bc54d09e24a4a61ecf971f5d303e351855302ca4a4a535cdc90ab1210e36d90210dd920962a08fc0886b047405e43778a62099425c882486430e5c007c819001e0dcc1bb837b14d60c846238c07182e313c6328ad686430c8440c8a6b086a0dcc1bb837b1e921ac4607884318ee28ea421c6b106b633f461e884299fb26d48db8bfa987b1ac488a8c3d2129303e60289bf236e2912535c32114d6206421a837306ee0dec18c8c191892270c6048c51211a20cc7df8efb1e922922535c00f181d0c8640c800f06e60ddc1bd8321188e301c60b8c4114d6303e18c8c4c94d714b43f58c4e8643206421a837706f60c8460589c51896311423484d70632314447387d90fa20904418c315174d0c861908a6b086a0dcc1bb8c0f10624222607c4690632270a418c831211a0c6460c483190663efc473883094d70c8440c831918910c8640c837306b6303c1908a6b182a1b4417b85d5062a2e82535c43506e60d6c5358c13137a445461ecfa91df529ae34a86b1086a0ddc1ad852d14d61b448f48469212929ae1b9837717f605548e88aca86432064607837306ee29ac5fd8c15182628ec296927506422e5a607c4e109b630fa535c35b222a20cc7df8819086a29ac61f8779137929ae1ad9115105e1f4421a837714d626cc4b9824118030c6c4d34a6b86b644544198fbf105e1f4440c83771802239c535853515a930062348c05148a090418d8ba094d70d6c88a88331f7e20642ac8823862e291240ccc0f086a0dec67e8823138a29ac6288f3515b614ec61a88190646292a535c37b104610d44e28cfd181e29ac61a8e591496206456d4a6b86f6208c29d8a6b1e1a292a535c37706f6208c605800f189e10d48db89c4904733f4607800f086a0ddc1ad8a6b180e26cc23384d91f0e396429e8c09147215ac88a85d300ca20bc3e8879b104641b45ff846b180129ae607800f086a42344178fd514d627047c38e59187a3132535cc0f211a20bc3e8869d1c9e3fdc4168f25181e1b4467e84d9001e3e1c29e8a6b0ad611ac61983ab0a66127456c4e4f981e423441787d10d3a3fdc72c8f87149133f692b8c0f001e0ddc1bd8c411806311434e908d105e1f447fb8f87188530f69128a46981f0dcc1bb8bfb001e305c21a89b5212613cc2788a3b236e3062007c315001e0dcc5cb909b086a0dcc00789b5187a07140339257182647cc607837717f6055467e84d921ae0ce267ec1411595003e61e81c5001e26ee29e91f6801f003c304c5171c9d12be0768cfc801f30f40e2800f0362130c849400f987a0c540e28435062e01fc92b91f306ee0dec4dd800f095e001c04483bb213d12be85280e0801f003c30484af0299429692b8005077601fc30480bb1376427e68a8cfd1a0e065c840cacf07562b4a4ddd09f12f625cc26e89ba8857) (ReplayFast.packedGroup 6 0x31c222852f0a8e0b1c27181550ab247a43ea850320290b1e26f84450a5e15643ea87ab234e030c5f38862830f0c2447240c786120d6c0c388e506ca031a0c3c4450a5e48fc7ba88630186138c2ac87d50f56469a063c1c111e101860ca88f3120a065403086c7120216142bf862f120e23d430b855511ea111423f8eec80c322bc47a800f120a06544a48551058e0c6447484ed00c2241c0ca894910de1f547ce88e480c313b431d839d0dea138c0a888f1018e084c483861b0c320d9c72a82c91362256c3ea87d70fb220cc0d18b210f4a1e6c95680c9084e109427f81870d3620e447981750bb601841ef83ad104d031e0a880c712aa234c29780691df1031e0a884e3073a186c30c83671caa0b244d8895b0faa1f5c3ec883303462c843d2879b255a03240638427084a13fc0c3869b25e2232441b85db02ea01843e683ad07bd1e0e02e85c920d91bd618988628b130c8c43142c7858e23ca2a8c8f3129223d430a82c6890b137c8b887ab0b1110be0ca8905090a10ba276c69f0e0110be009801901be21242aa88f509020e8c229842f018a36c41d188d111ee0eac479442f8746002c00c88b7085e0eac05d8d8b11091216482831911e224140ca8551034a23d442484530aaa0e8c0058585003215fc4688b0b017613b437a84850c5e1e0c2ae87d50f62253c4878365135d1ec62298891013e351c6c947838016006405d845312aa25b4456809f1a56364a37ac9050aa2241c4828555032a069427683a311a22c2c42488f508a615743ea8fa70dea239434e83650df51bd60ca8905034a0e8c4688b0b11ea2124229855d0fc21e443eb87a50faa3e9c31d855509da186c30c86f511ca0d947cf93230a0e1b34479839d1072176a37ac00b0032065405d88f51092114c2aa801d00261bd44878893013e12046ca46f591ea065448283a311a22c2c42484530aba1f843c88365264606544798905001600640ca80bb0746234447a884908a6155437a85e309024abc46546f59b36027c44845db8bb6164c2c784048aa31d8c0d244ed8aa63e6c75681d8832b065448242b780ca05046834195832a069600788e8832b150c82c409d874613b429f88ce801f0654482889111ea0ca4496800f09c214c404e84510ab21f543ec8cd31f4e3f540d2878310c60adc2a89153109e408c47242b7801e24b429888f50652138404e84510ab21f547d381a50a820adc483455192c23cec8118df8856f154437a41a58da244ca04ec1a51201003e47f892d1cb2069404e88a7125a0ca4005801d10fa33b43d8895d029a25b40a0903f11760714181800f180e0dac6e8409d91ea24b404e81a51cb20adc2c2857f105618bc67689610d2a185c81e8e31038a22e2415c92d06521ec215bcced10e1027615b81a5032a23d404e800b092e007415b814d034a24b40ca832911ea16142bf87b10c5e43dc4158141110638e46a9482b8ba637623d8c53d0a9a372204ec7b1113a0e8c87b809d20dd1ec642c800b002643dc04e844d1dce11e4607883e856f396449641a5856e23fc3c1892d065223d42708891034a42ec43187b10aa23cec00d90230daa0d6c7e58541105635e43a38cd31faa1f54961890f22a62532415cf3b09c222dc4158fd725851ec685d82bb09c21ec44aa92c30faa334c42d88bd0382227e007839a90b7456c427c30312311ec685d88f30da2061427088dd19e607043d841a59092224429884e10f0624b447a84530ab21f5466981a50e4e213c4418f3b20463b8c42d484f8a62138422985590fb23f543eb8f250faa334c2b0882b12c24174374482b8016007400c80131e76408c45c915311611bd679d8cfc834b1e0c43188910a6223d4229869509c215643ea8fa70da21bd430a82b70f061f8439581850016004c03c806511ea350c0d28481018640a476447b1920e422c45747978da20dac8f44783862e24b215bc92d1cb224b415b81cd20390ade15b892d11ea151c23b878310b2216c436883d030a14dc7e681c507d2220c92b86d110e2122c1d587968f07002c009807908ee006405d82b7125a1e0c3d881c5115d1ec6005801300f20e8c00e801924ae05343d8889f107e0eac0328d148f631ec47ca89bc8f630e8c6e24783916e213c0e292ea856f24b42a6832911ea066c15b81cd08ee33b43c1853d1f951e0e36586d50f621e0c5da88a1137a01942504783913a40fc4aa42b78316066c49688f5001600748f99257029a391414b82bb056e20ac3c181511b96050444e92b9107d3916722800b003a495c0a691f3033623d41d1801900263c3406f807923f620fc41e884f137a37161d581411b893c36722819b0032004c23e91729c8b002c8f9819b0032391405d847d125a0ac4005801900260c5403e80e7025d3bce0a88f168f631ec44364ee3a2b621942b0884a9d2b351c6d44e29854a0e4a6d3c45308a2214a6d2c0bb200535560628db49aa7185c77943e188a2239c3ec879b0fae1e9429684df078a0fa41d583e1058d33b61d18ceb8d1a38f2607c07900ca35225fcc1411bb12fc67148da50c2e031442a48b5916a424a5ddc90500e222ba5d4c3ab1b4d24b67cb88f091ab11ec05a841a916b130492f9000908313cc0e49092902f070c9a644bb99d612ea3cbd1971b4d1d2607081b88e77135c793456183164b1a0cac319063e3e5c43581951276))) (q (q (ReplayFast.packedGroup 6 0x150c244483791fe2404479845d0a5e22441ba88f10aba1f5466986db1c9e22bc784906111c90ad64788901054a2122071c2b501c5076e01381da905714c4740437f89c20dfa3c0c4e70f01101e26b8406904f13a490547b98a661ee2302c6df0c09127626e849c9033166473c473b8a5e1cea3e6c1c510311ec60e28fe6820f041c5eb423b89ba08ea3b1c2311b99167e1d3859e8ea340dc00747499a46003a3a0c2891d8d1c7673b800e8e2b3b2c00747039ede003a25bc4b72305186630c88268deb13943a8413389b604ca223c44725051b1e34a927e8c67055c747460d816a4d8a2cfc8c3001d154626f859e8a1b0d9c69b450182f6091a276c5310a1912ae22f8dec8907116c233860c871b0e1c190838c83bf077c24186410c8a389a241ce0b0c7a382223bc7230e3910969a6853b1c9906967fd84d11f8d037e1b980d7247d01860e4932a804b136c2458547078a40aa007c0df11fe0694030800f004a23c4163c3750db61bb48f580a2834314f42b581cb09e6073a012c02501bf14f483881a4808b0d548034025804a23fc030800f120e4cec051830710c5009600c800f0336004c0d2802501ce418447a8045217623fc074800f00c213844a482c90faa334c23b4045871e066c0ea82c6804b069436d800f00c223d402280df03420dd421289651286229c012853110a6369c38184ab0d560d8c6034425834a06841ba80df008a003c03088f500e2109449d8899109a138438a80c5220e18540ab931f121910960d281a106ea037c007804500c2161403888f50afe212422a8633263e23fc255836311c90b1e2128daa8343240447a806101be224448388ff09c2318c3ea819d8f563e9c83540df808a069447a85850afe067431781a1058e037c7a788ac81bf0694007819b00c223d400c8013090639644a3861700e2037c42680c51b51120e676853d1e3619c47a78883204a2582163c53d1286396478d92570ce20c0c42841a18b0a15fc317800f0336018447a8019002606845d580df10a6031474a41a1801e0e3c2c2857f0c5e066c03088f50032004c03880df071e01c435890f70ba62fc20cec0451169031e2609000808b0694007806111ea031c16384ed0906418447f8045122a22540d0884b08aa06747d1890e8343225448a86b1001600747c590f719da21940a685d317f22442022c061001e06942768483058e23fc0d081811e061d1c3e884e5008a32ca241c501034a0b1c4b281a1030213b4030896d0a7a003c5dc887d1eba13cc0e58fa3090514062c2857f0c5e0b1c03088f50a02185c4b48551001e066c03086b111ea0e8c00c801321ee174c76d86c701be21540628dba8d8f11e46768e908aa323d4030800f018e0b1c2c2857f0c5e140430b8969115a1ac4005801d21ee11342e985511f1633b4441814d12c205046ea4551801e066c47a80190026037c6aa885489db0b1c06381a5001e018447a85850afe250c49d84ed128e18bc30b89430a031ac487b924e89db22640d081810a8e4184486869902ae13b4426884119da21ac49b84e5078a122c7e8915289db14048d242c7858e003c03080c7034a13b44a1896d114e41843f29379180d13b616380c70aaa003c0cd806103aa03a427081a511ea114416487d519a6241c83088f108ef31a447242c7818e003c03084e111ea0b1c22882c90faa2ba447842c78de6250c45387e50faa351c78840c7801e018406382c7112214c48fa86950d620c5418190e6858f06941ba8906818f16142bf81a506ea18bc36d800f058e031c4b4853d1cb2073445686eb19da220c42a86710e822582163c9650a7a39640e686eb19da21f445388530ce21d044ae40c7801e066c47a800b003a0064009861711fe39640e68ced01be05346de8ddb018a20f441f81411379028e47291f5120d003e276800f018e21a444b80a3124633b448f8141001600740a683a31ba6154423b82c68aa30184063800f11ea22bc27680a312461b1c494869510d2225c676891f028214d45158671001600740a683a30b0a15fc493862f0c2e1542363c89710d233b436a8f6d123e24247e2907c818f031c36346af80ca34022a8cef70aa23b7a30dc4d12275031e06388ae89db22bc2a980610d62056c30d84ed0d8e13cc85686ae8d8f028c47f44ed915e13b430dc8af0146003c82989228bb71ebc417906a814722bc051800f068e23a2217c4991aad101e0a09100814722bc0d280a3073b150477d40a39df623c41d38491238214ac217806111ea028c479839d080b07c4472439d912223d403084e125861f643e88b6d10c645ac1ce831b11950e768b781971aed028e1d38491238213841ce883b12c2255445683e9088a4b0c3ea87d70fb21eac3d287d103e2246434c90b70d7a19cc7488407080a45c405186f08aa312646ed44ff9d8a48fa276c38103220064009815b02161d22217c6e11c9e14ac1c0819100c2138447a913b0e0a134430a81b90186156c3ea87ab24720e9c24891c10dc20e040c8913b09a206e4727852b00c213842ad87d91faa41842a08019002622744a6890f22a621b408580e0884b031442442c7875624720d0c54d074e124429e8ff0832b060c0d0406180c22414007907b11d1061e1338e0a818f14f477d406191fe241403080c7034a1d8c48340c7834a24140ca842f00c223cc47a81870d3a) (ReplayFast.packedGroup 6 0x2cca29fc48f19c504360868e1080fb38b4128904f02520034003807c8a3b11d421c451184ce37f227ac7e518b513b62ee8f8085d7389c70e83d71c450aa631781de818f031c849419f82a2138c276402b872a0aa418184f5005638640cf8b94805713d418183950552096c1c78e1911822e545d3820906d637c41758e1505b20b5c16d8dcb1bd238cc01587530efe0d5a27ac3950035126e18b831500fd037646a80b508f6183414887f7012e0372248c14120724012237c7e50fb6201429882a104ca4d9c2d6904088330c6c5cb440586ca483a1d1c30717f50cf634a833b82be176a191c5d308ce194a049c4c701250c3671e8fd91ecd0b1e273879b1faa445a040c38101010ade31e8c9a856b150c20e41c78dd21bb436086c30a2106f68db89bc835b1b7436f8fb52499004e1d2800f0e2a004c314843e8347118c499419f974e0dbc5994181843a25620beccc70fa9037629f841c80330064140826b1ae500666c082691d11004e009801901b9053626c901a81fb147421b40a3870a4aa41c4409d8eb21842047c33d067502060c891aa80bf0ee48c586c88017028c02f800f011e11d4424846d11e6002c1d383a50032224405d809f0102241c31490e1087e06bc6b14081801e017c047846d11e611d44248891013e020447f809d120a03f44788af10fae1e943ea8fa70146110466188e9073a23dc1d58efd03e2141c7cf88e481fb017c007808f08ea2124051846d11e6002c00c8013112202ec04f8d63037a218c03c86ae81470274482808111fe003c02f808f08da23cc297847510920e9c1d28019002622bc06e843f0fd21854314865b0faa241c0518f11156e23c41ad839b061a074204ec08111fe023c22083a311a223dc02f800f08da23cc1d5809d11e243e4191814c813b003c02f8cbf120e023c23688f30746234447b83ab08ea212404088ff0a9e002c0098af11c3e1f547d3809d115e03f44728ead10c601e40328d3e81fb003c1d183a7074a1a741b28ecf0df606bc462409d801e0e9c1d280190026066c78880dd1189023e04088ff00be023c22b870311e5023e02f871d120e020447f808f11e2003c1d283a7086e185421c80c31d9a23cc297809d120a13842ac87d51f4e068c3ca91e3115e0d9420288e8813b3b3447983a311a24abc47b408f813a023c04088ff07463b3447980fd120a234447b83ab1c3643e40e3814d90c6050444840fd810223fc02f8ecd11e614bc00783a7074a10e404780d7115e1c744838811058e23a204ec08111fe3b3422b88f2811f212404088ff011e1194712408f8b3e06f404088ff10c62124005801308ca019403c8d428103017c040800f08e2479a040d02d001e017c98d88f7120a136c2388ecd11e60eac299849b1e4a205429e856509e6218c79e89070d2a3c1202fc00f00be0274479846b0a7615ac007805f013a23cc23583a3074e14ec20c83a51e6602042a784910026040c04786d50a510276040805f001e153c1d1853d0daa1df40c0809d0d3e06b4468904518ee22bc47b835b029e14cc26c819f07561d1479290350935027648280fd11ee24042bf85770bca174c1d5809c81fb33b402f409d87463b6a040c00f00be0e941d385850afe18c421b87491092004c005808110c601e4032800f08d623cc424800b0032224405d908e8103017c3a4800f074a0e9c2c2857f0c6210dc23588f31092004c00c875101ba002c0df8da51121017e480800f11fe027407e88f101021d4448380c301ae22bc0d1805e810323fc04e800f0102030c06b88af029a003c04e808101ae22bc06188ff1202224418f89050fca384c3ec84b902bf1f447fb4081912202044318901013a03f447888ff056a22bc00783a50aa21f54669854f09223c244728ead02be05f45dd40819202027407e88f111fe0ad4457800f074e15443ea8cd3074a10e42378151010223a441b88910a82474447b42b591fe003c1d383a5087211bc4798891056a218c1a888e9073a1c3c47b42b582160d44474414d90c6138c0a89107112103f607e88af013a15fc2c2890111fe003c1d383a508c6137c0a686310ea2241c21b80c308de23cc29791c711ca2244415830d02a2218a0a6c8ff1202118c07e88af013a003c1d383a5029a11bc21c8891018620ac0a8815710c60c34472414d920223fc47992910faa334c15b40fd813a003c06b8838813b003c1d38585074a15fc15a84f5013a122421b8f3b0c61027615a84f50afe161448088ff0aa21f643e88839018620ec3188907013a241434a8ff6813b23fc42485510fc21cac44887d91faa1e6c3eb8f250faa3e9c234800b003a004c07e858910c601e404e806511ee05340a0823b1a1219145e94589801e153c75686a511ca423447440fd81fa162241dc4f51e760ad241ccf3b0ea113d648088ff056a15443ea8cd30032004c06e8751056f0dd479d902311d222bc8ad88e4856b240447f884908d20adc4828cc10fb6201449688e9056a003c1d383a50ba6194c30a8839086d0ade15b8a3f11ed0ade24b884900160074009889109ea218c03c814d03b20ada27ac57f0b0a240447f88f10aa21f54669892d11d2003c2a783a709220e9475688e51e1222bc27a8631086e47042444839920a1b6c480844111fe33043ed8805056a003c1d383a50032004c41c8e4f01ba10fc30a901e9073)) (q (ReplayFast.packedGroup 6 0x37aa2eed275062a2cda06fc1c101bd16b61b284e3079d1086366821b08422b0227ec5ad09fa2d6a2d6c94b169113f69038fde87c7327c00e8c88879f0f3c1c984fd07c5167e3bc8fab1c51162630d8ffa8a0b1b8404944859d620f6c69a4435a3ba1232049c1910aa60e0489d80931e3905f61a8933c80970d8c0ab804b02fa1f921e7cf771f3d0e9629e856a85bb0b7413e82811ad50b766cb827b1ccd075e0eb8e1084df3a342098f1e84a7115c43741c789c61d520b3c6991ae901f618b801d857601f400e89e50519035600781670a9e035c7e5407d81aa01f401c91ef062a08020cfd24b048d059e1d3869e80fb007415d86e900fa05660ac816704be09dc72341679ca209ac720415984de09f494b40d58576007400c86e900fb0e3c34691e0803b035403e81cd03821ba400e837520e215042c4401d803a0aec0e3815900fa00740cf82bb086a171c3324159a42200741c7825323c21ba40b382bb0be219fc1e7857b02b101f600e82bb062a01f41ba83470dd21a3480e80d50b11059e1d283a7001e11d40b342538a820074360414d811a095c37640d5829a412415d831520a20dd41a386e905ba150406a81e70b3d05362aa82dd0a82412490986e90ce2094c06a801d033e0aec6b48665088214c41c791e10ab21f5c792835314ba053453042dd8dda0074166c6db1919094e06a801d033e0aec50482cd0db217fc129866108ea172450586e90dda19c42a087b914190b3606a801d033e282442c89ff0576094c23a8a0b2392121437485f10c2a198433f83ce833f0aec7d1847b1e9a199472582cc82cf10dc88d91b3087103560b380d509c600740f3830305761ba43388253088211ec23a811d033e003c2f882dd0cc2172433f83cf0db21bb429585410ab21f5c3ec8f250fa2141493785ad0c060eac8248b108b5b2c8c49985e3156514165708ae30f722b921e7c6e90b52079c2c685df23f2080216ec6e905ba35a41cb884284a700740f382bb071e199433486af0bfe446c90885c7025635c42f891e111161a942c6416781aa007418182bb02ce199488d85c70259059e37482bb04a602340b3825484a711ec22086e90ce20aec0f3819f05c217c20cfc4e3157e2b0c933873b0fb22b143e886a1158d035600e81e70576035412983cf20e21ba4289819f0cca1abc2ff911b0d3e1a2a0cfc6e9071e11040cf835b10860e6c16e811d0a090f3e374825301aa007415d91ef1ad219943308441033e0d6c1cd85ad079e05622d6c38f05c214162f891e084a7007412940d5803a0354129c54120e21b0206ac0d50dd1071e6b4866081ab0aec06a81678aea15ec2ff866102b30c5436285ea81ab00740f3830301aa094c29882bb248e3e8c0e38b5a81ab0aec33881411672110433485c903ce199400e911b04763c9440a853109c60c0c0ac80d50972161436286bb122d03560a080d482b305040aa80d5978601748e4812a803b079c18182bb0dd219c40ac86db248e3e8c839837520e2093c289852b0a8216242cf801d01aa059c83e81c78ce20aec5bc88b911122e1c27686690cc211d430a848516fd059e374867105764094622888906de067c22086af2092257c34540d58dd219c406a8c7b204a2d8206ac6e90ce203542038b5a81ab1ba43389025240e24440cf8873088231e42768668803b0c0c56483030dd2167c9198671057600745928b13115a41243458b310d5e1a6423a80251639007637486710a1e222400e904915490076374867111120c0c91982bb0a0a199433486af0c72035434583a5003a22ac0b381c68a0b0dbc33888890d3a138c2a282bb088211d42ac800f0faa334c7d38eff10ea141428587c10dfa1854213866109da2c6a2cfca01060628e45218a4b057628648fa815703060dbc74b84410d5e412443f868a8b130c0c6258a450ce216245c18b5d20fa2a822c4c67115aa16243a28f25047630fa2c4c1831dfe30122c2c6af0d1505660f3815906060aec2c281c1071a0e6a2c2c2bb03ce05642c2835b07361ba415d82e1052a023408e863082b31ba415d87150cf60c548f7867f05c23ed40ac90868b0b1ba4338830305761c9c36f86c305c2183414a808d0c6e1994330844108fa11d42e492130b5a16242c291ff0b3e2e0c96986ba8b5b2c2c2ac87d70fb23c943e885dd234616b22eecb0b0ab21f643e887d519a61b242ee8b388dbf1ba436286610bfe1b7617090868d871c9c374867106060aec170860d052a023431b86650cc2110423a85c908fa1b0a2eed15b0bba49bc0a08aa48bbb288c84b8a248b0b161454087b914f516162ee85848b3f3274530859f19411b2658585590faa334c8ad8a1d11122e1a361c6c30dba1b2463a8c7918f62c2c84b46dd95c22d5c636819f14a11b2629987b916b231bc639881118e11b0e62b8c590f723152360cc8d0dd91abe33285b70cd10f3e08e83cf0b6e1992352c5410dae19f4375469f874a147400742fd85fa46ba021d2e7008518c631b86648c5f060c0a88fbd1c6d177611d87b719a648a45c087b916f5162666e85890f72337a2c2caf50b0a2c7a2c4ca7f19aa2c442c48b7c8b5b328457c823b14cd167e651887316c9162611d8f892451161658b8aa11656062c8a686d10e8a2c342bfc5470fbd15de29188cd2141006600c825f04ee09d46be456597422e9c5d28a2710e6) (ReplayFast.packedGroup 6 0x1784334428f85760ccc8308c0282fb31145a487d302fa2e7c1828c0283af310c521834103ae0e040b89073187e0a3c3f287d50f56438489d86150c52134461b82992241075e07c834120e6311461f87e516da075a0dbc36517c105c662080bd988602f400e80f902e213cc174836306f626f41f18b49037e06dc0618c4518061a7c714904d0f1a30dc3948dbf1e1630b21f1c0f9003a02f40b882e906c613cc5a481bf1efd0dee27981c906f611cc2b6437b86c60dec46d8c2d188a30dc5a4869f1ed63a0a1bdc4f303923dfa1b1cf8b137a0a942b48c0285d302f40b880f9003a0ba419990ad16910ba67c589bd05d20a9462285d325550ba6830833282e302f40b88c3f0a62300c93a831b173d06f6069805a82e30c1c05e40c7870213fa05ecc411486310c0de80f9017a0d0419482bb01261a640aa8c4506ca41dc0b882a5105e26f43ca87c3018d024e0c886db0a7a15341c0900901263c7426084c70d523aa487142bb969205f60c1869902aa3c0c1b1817c837b290c6218341037a075e0f88c02837b0d0460180f920c231145a487d3060a2e7a05ecc411486310c05e81bd017a1a6407c815505d218e429b80e906660ca436d8c3f0e6e117493a8ef91aea012c3ec8b6d02e201742e4835b06aa2d240c88c45173e2fa410882ab0c1902f65218c4301f20d0400e863907ee30fc39b87e10e560dec4de82a5013e0aec785835b018613fc0ec81d71ac602f41428b4086f730fc31c834106f6300c81880c301ae0f8c30a931f018d0f8e39b87d50f5648e461b437b803a30fc31c845d0682074c31880f9003a01c45ad86db08de0c1459b4341866603e219dc1c30b110cce1a88c1286170c1416140f99842007618b8ad301f241cc00e40c7988a031c61b401d81f214ec1c7801d1f9a07147c3830b14c2328c650869506661f0c1f1833b19310c2e29d8c2d01f20c2c7fe89bd013e07146b180bd0f9a0dea185c18501f2071429d8c2d0a6e0c2c4de809f1ac6396c68c831512f50c2e0e28fcd0f8618d461b83a50882151c1f48c450da2031c67d87c50f5a20b46e040c78c2e310200ec30b1826290c29d8c2d018e00744de809f01f20d041fc84b116fd0fe61a080c7003a26f429d8c2d013e03e41fc859f0da24aec8a6836d0e9a20d41a986f9200e185479182b10db21ba4332866108e2003c4ab84ed19b1167e4de8c2d19b612c6238845b00ca365472d8d4287f33cf461b4341818e00744de853b185a03e45a4853d0a6e428c25840c7948603e429d8c2d018e0c643aa8c4501f214ec19990230aaa32cc3388c410b3e310c96a8c02818f14f40e683411bee031c1fc8cd925762dfa1fcc6d10a9214dc1f483f9229a33cc97e43f9970a111c5c340c78a7a37dc0e68341018e336466d8cd70b9a48aa063c1cd0a7a0d0462280c72046006c30a835b22e21ebc3da87d10e9a35e46018b8526162e1a199cc2d137a027c0328d631cb63462185c183030a2d9207cc0f915a5082604f84aa81f3290c19983f90d8230fc104853b0e6e1f843958c2d003a26f422f809f20620c2c06180f900c62e7a360c33307f20dd429d8c2d187e1b0462083190a7630b429b8315188648141328b9e8d831cdc3f0872b1f3640c40e080c3137a027c22f80f900c61b7a2eecfd51fdd0fe661f833306ea0c0c1fc44fd824e046c6ca42098412300a1fcc4fd18890cce18c8c1315a6177429d8c2d187e0ccc181801d137a31f43ea8fa70d910cce2ee853b185a30fc2978545003a3cec4de81d1013e31f46b18cf30faa1ba416d83c11c5e385470f83f9066507fe2ba81ff210d17765698a43187e177418186c08bbb14ec61687370faa334c29790231e76006c3a4875106b63f7c2ee8b5a8bfb04f48f2446d88da3ffc49285768a7717f4384853b20e117f6609877d0e1224bc62041ad835a17f22cfc59f16b606f45c3477d8efa402c384477d8efa0c0c18c87091f9a0c543db9227093625ec68c47b78c760c542f681cd072e126c4bd8d3b1a9217bc2e9836918f11df66228319060618ec1fb828f0f6e1df418a87b90da22a1c52985d309ca33323dcc63b0bda48ac63c8bd502aa4234273806923511df63be81c5062a0e5c24d897b0bda352469d836d0bdd1ede5418cdf18ea353c2ea831517a11df60e681c11506337c67092bb17051d565a48151219e310a384c3f70c730a3c61f459f9506071450e428f851e2b4a15dc4e10b3d04b605a847b056623540dd812c851f18e415d8708825b0a3c098812d114a254433142bb862e0aea147c7f7051d1d4663c915b170d1d26603915b17091b0e0aa927285770aec31c83030e110aee31c8c2d05761c2460186c30a62310c62092750dbd1b063608c028d87300c36185430e3b1b5482b42bb8c720aec384c35118410aee31c82bb0632300c2aa92130a6226f42ad87d91faa290c7f986df862a2e7a364cc03211a31121bdc2b107350aee2aa831924261b2460182bb0a62156c3ea8cd30dbe0dec0e0839a8dbf456c5a446c998061b0e52186c19ce63112352d1bb235d1a8605b92b48d3f0d9460146398c72304a33dc2cb0dc21c22318c631188918e67d18c2c8c6330842e08b488c3749cc25c8264885b1144216460d9a3a091a301c413052908261b9934f0e6e1f647ea87d10632310c888848d062a2e7c7f98227043e26f40e082bb0412))))) (q (q (q (q (ReplayFast.packedGroup 6 0x174c09990d90bb613dc615459b8efa301a0eec0ff0f861e2409b8a470d2a3fdc3e8878c81ff1e240a5904902fa04dc34a853d03ba05041a882a90ce203fc33789d70ba63fdc09990d9102a27442ed8f251eb6274c24e85230b3519be07f81dd029641240be8789026e0aa4338814109ee270409989b881ff052c824817d026e0774154867106a205043c4869520d201940b6866f0e621cd438c8f250e52207c24e929907520f5c1e88721180e07c46498bd901321f9c07f419d8ba606720eec3310f1204dc0a5904902fa136c0f881dd12fe25d42e983651e723d020eec1f10f12052c824817d03ba011409b84db04b63ce424b87c510f621e460383a714f907760f88789029641240be813709b613dc79c84970ce2077451c478986a23ff40a5904902fa1e243d7902d05511ebe0a5904902fa04dc26d907312ee29747d9809f08b61eb42388a5f205a466a3d6ced722f236523c4c14b125d1d861a8867520e61d848298b448ec30d440a5904902fa32cc33882a9147519d68398678855314d415481368a170e0427641dd8d323cfa072c3450d5a16cc7b287d10d2a136c35c86bd01ca19d410e83a1009e07743b08204874f027c1b28535026e136c34a8f3f1e820e4c33987870f123e9c39e87a51f3e1e5428585070de20e9c817477d826e136c34a836522a6055439787190d8e18c440f83d10d79173e09b84db0b3f05045f9430d91662942154c1411f1e12e4515414b9e92052a0cec6170ca60674400414b8f6a167c1a885cf0f5e2d143da859f0de604dc3db84e926e6052c346877d19da1ee418685790f5a070c0688f4706b60aa414b87c58ba63d023d6c7af026e1ed43db859f06a21a543d647b98f5e04dc3da87b70b3e0d4434a88170f59167e2cf87af0cf11ede1a8877d1f92305a3dac3310f5f1a3429c8f1a8f5b41a44da478d8bb629023bec4eb0a721f743468fc1124a3fa23b7c06500ce28a2356c36f14dd163e05686ac856f163c15b476da08204da1a6c6e10699127629a849c8ed3007457f46f58fca04da30cc6250c4218a4007858c896f12d425b44b381921862257c4670de9109623c84248407017410142e586da12ca079c0f305ca03c425745cf826e13a40c1912906ce19c42e7921e8e4313a483c459f8d1a32ca04ec09d0ead04de8248137188641242cf46ad88f61c821e4c54f0d5a0f221cec1910dc20e042b1839d0ed116b61f485ac8eab3f240be46c1a4d605f22cfcfc90b3d0aa671e847308f20c3486e85730aea0aa234ec2a50ad116b622187ee88430d4443342f18d061ba2130c62922c505be1b28260828b1cdc3ec8fd50faa3e9c80c84e30d3a0d940aa85ad1ee632447cf816f05e205d409f84208277051409d469f898606c2258c4b10acd10ae26c8443085504de824859f20e604da33dc307070d166e2359130826f0d44824813718310d7e1d5859a826f412409b81f1060e1a7a09bc351209230641af86c11e021f843c887d519a641243aa81370636302433d8903120a2e941b293230eda1d344e1476d86be1b04780836520921f843c88c4d204e0c6c5d2413786be4124604813714911d561aa904917dd1d460c1818516d51d360c982b3037606440ad8f991e0e4a3c95a801e8e9319c439d435fa0920d7c628471d88ae3fe2384c36518091c0614f8ba68dfb0d944d9459b813e3bf2179c00b003d04de1a8854909ba122c83e815522a61a741b286310e5e1cc47ea87c1073e166c80c8fa71e4a3244179813705e119de06b8be68bf30e3c1b28c95168516d62899150868b1a741a244d3816a2f62230c6cb1fc50f9e1a88a688493118426c80670bae0eac869907507cd016626985c500b104de2da866b09ba152429a848b14e619dc367880b0dfa1db42fc8249026e1f2237cc38701a11b7e19c8c96892f0d9451c40e58d3a15248cf815701c90ede2a183b7082d0d7e24b83071ebe0d7a364c5d707cd102e26c91de874f126420542d1837e42e20ebc2d10daa004c95f91ef0a260e9c7da81d70e010b4633f82d086bf41241af85351892135c2ad87d519a619ee6048f09169d178615982db05c20b8c872828d052a079c947435f8cf61b0424b815b2092042c1c09121269e030c276835f09ae14d42ad87e10e561f5c79289c3189a11a47858be51866065c3b784f689db178427690e086bf0d7c62646c1a092312224bc4970cf741242cf4497a0c2412452484972092302482488d7169d125e824859f0cf6125c354cf3d0702003c37081910ac6178233dd0490b3e024c24b460da27618342a34299855a0a6224bc4970d51178637091f0892f412424b83810706178224bd0491492412424b859f02ca19ec81844978282412424b92130a6a31242ad87d91faa482c60446a9a0921a7e5248b4f23a6312231cd04b1c2117861a885e08c6314d48028f8d093918363548f2e8c0b16240ec810f0a75178662e8a6723aa329a2e6c1d90b1113462688fc68b3f0d4460c454787023c7229dd13b09a30e042689120869b0e040c8834c89ff37ac704821f1a210e9e3048e3a80270e9c00944ed8c52003a260cf53103112c628b81b087f3049420d43e386a229321bdc35114c50d8e06b8fce86830d4460a433386a22992174c35114350aee29e871c851f0d445a2417d988605f452141d7a026093c302417d81f2075c147817c8533) (ReplayFast.packedGroup 6 0x406429889a9071e1e5488983550c8a16bc36586cf0d9a38ec18d81f10016064c3ba8181134e1d345d141818016056c113821d030206ec7cc8be700da346c6864181908e21143f689b28267013c1c8804f053e04dc37a87d90fa213848d787d51f4e444c2838f49063619c437a87d70f4a2e7c27b835f1735013e09b86f50fb21f4427091af0ce2056c3b6835b06ca2fac89080c3060e1bf41048194809b013c02686c680af0d5400780bd060e01141a08057026e056c02281910326002c04d88fb137e06ec7cc867717ce3c1c61c831b003e4a3c5d08d1b028e07f42ce8297056604cc623405780ae03fe022835103e2305202bc31b1e9201143848c05026e011407480e107261e1c7d391130d961e2c3e88137008a23f447c8c3f09b60e9c0c091ae808716cc10280570c39003e1aa80ff001e010c1a88fe10dea1f643e8813709c22fec81690b6808719e4007c0bd060e03fc05e800f0216058c02189b3026e14c44e092751801010e1c7810b008a031c8248f4902e2030c0c886e10702084485c86f50fc21cac09b853109c2010c60382a508d23c2c53581970ffa19c40cac4f717fd010e1c78195026e1bd43ec87d109c21a6435e85c9216e19c427b819d052e0a9414f80431745067609b86f50fc21cac298819d24ea3c2c18d8b9a833b30c42f384aa82c7064437083810ac613b2021c1f70a01003e0c880bd02b60e3c0c986db1e9238ec0b189c5037619dc7838f99001e007c036814706361dd47d1928f03fa010a0b1c0bd02c603fa0cac31b0ee9058e0b1831b0e01058e18d86f50fc21e443ec87d1026e13840ad8ba7181642dc991867106b613dc8908c350186082207fc0ff008a3f8462540ff81fe058a0c0c6711eb630ba0b1c045068103fe05e804501fe042c62540ff808a301407f80bd026a0c6c1c78045018e030c04080bd026e412462389bf17423d240b884db0482206c3948f0b185e0b6c27b4135808a312a07fc045189623ec28540e1a64226fa05ed36b026a04dc070869501fe02f4298826526d1052e30b842c826b04dc07080ff017a1bd43ea8fa7092e1e543b6864506fd03fe07f8135026e038429889a9147504d60ca80ff808a0e3c07f81d3026e04d40388a18826b02f437a87e10f2203fc09a80e1143225cc1b3932326d104d607080bd0dea1f5450c8f9d147103fe0c880ff06fa3ee207fc0ff017a1bd43ec87d10faa3e9c80c813709c20ca40708695092e444c3ca86cf0d9a18545238a3910be218485b876d0d7a17242d7859110ba15c43e58a410e221d6c27d8181026903fe05e86f50fc21e443ec87d10faa3e9c09b84e101c21a5412d8045071e07647cd849722261e5436786cd1472217c4308973216e4c8c35e8a270b5e164437881f70f9e379c3a7880e81c30cc407f8a4b0dc204dc022838f01c2074c0a58bab02c629144b9846908de4da20b1c14b026e01141c780e103a62eac0b186e70de9058e0228a550d3a25f20a5ca1901c307c41a4824d0dc2064471d8081070218ec09b8211059e02f429886f50fb21f440708a3909c21a6493a86bd0016289c2e481f70556067a070c349049a0204022838f03b2031c79c81a51ff613240b180e1086210cc8e089791c0e0a146af82d9032e371a07fc0ff02960f9c0ca833303361bd43ea8cd31e120f8c36a92a90026189431086e908421a2a0cac04506f5052e07f814b0dea1f546698a4b20c21a5a0a5c0ff008a066c54681d7151103fe05e80ff05d2052c37a87d90fa204dc27086e90ce242dc1f140ff81fe28940eb8a2081ff03fc523414b9fc2292a07fc6db032238ec2858a4a817b2914022c13720920e3c0a580ff0a96060c05e8f8b02fa122c26d8535032a06740a883510b9e2ac4154862f20aa18c43978735072219c433980450752334c4028cb309a6442461a840307f60ffc3e386510caa17dc36985cb0d661fec3e084270c3d06761a88137071e03fc05e8f8b147603fc0a59049026e0e3c05e8f8b02fa067407281950a7a1b6c9ba838f1f163e8c375867126d20c320cec137032a052c824838f01fe02f47c5817d033a077436a8cb31f4219c41a888b314b9067609b8195029641241c780ff017a3e2c0be84db1f463f4c338819d061a41844598c34832b01140a59049026e0e3c07f80bd1f1605f40ca8367156241cc26d83330d2a11f415986650cd218542e48f1120cd0656839814b209204dc1c780ff017a3e2c0be8195028205441a885cf055218c43988671008a0ea47928cb309a61b7a0cac195008907761c780ff026e02f47c58a4a832b41cc09b838f01fe02f47c583330a7a11f495f8f2305661ba444188810db2161205ec1dd01fe052c05e89bd01ca0d9c55889b3060e25ca05ec345060a03fc0ee8195026e4dd41b3863b2092052c05e8ab1068a0c1c513434583ba03fc09b81950c7641240a580bd01ca0d9c5589375172a0c6c51c419586a241cc60b907306a203fc0ee8367026e066c1c781a11e461b2c88988330e964cc40ca40e589160d9c09b8183068a18cc4a085690bee19b407241a188e206820eec53d257e19d20ced0ff026d03fe83983510ec22d1482980fe826711340ce40ff81fe1f0c09b814b209205f40ee83510266166c2e990d90bb630422cdc13306a21e2460b4133829641240be813703ba0aa4338814101fe1f0c3c48f7d0b36)) (q (ReplayFast.packedGroup 6 0x2ff226dc34700250dce1a3800f17c60d4c0384347862a136c1a38f3b00fa1ba418186710d1a0074525814104761efc38c9153176647944e643478dd20d1c1b985a585b6210a1a3c4db068e0c0c82485550dd21a34909801d0ce20ac429882e1051a421c2ff86650cc211042e4855916721f640a087d1243a1aec5244347868e16942e7c59b0dd116ce60c8b970d862fea2d2ca351475136e79d80de845f29345339275145102f631d80bc805f08bc017446d88da3e82052c00f2681008601080a4896f007426d43a1874212da124c2a3049111b6381846c81bb0acc06e459b8ce21a342cd415f8e6e057c3ec414b8b6632ba06fc0df0b4a052a2e5d2bd1f4116961a38303180e313c7398c168b3b2fb41a98c168297291c06fc5a501be1cdc3ec8fd50a62052c2ce89c50c3620c22cec6b106060c542ce414b8632052a06fc5a50632037a2d2c3190b4a29222e0d15302820ddc5d945b398be49d45e0459d8a621cdc3ec87d1261616720a5c53113860c0c6048a2f062a2e9206fc531062a0c0c06f8c0b18a249d45d340df8e6e1f54298859d1ce6037c60c9275172d037e0e0832101be48fc061814b18764bdc5ce45a58a620c0c18a8a3924ea289a2cecc0925ee2e522cdc4070039028e36a80a28b0b440c846457189d24bc22b7cc67001e2b9a2b4c36b147115965ba800f1541158e2ea8d4e8ac31264702434d83d2079c1a6891a8313066c0c4454ba2b63022257c46700ca1f443cd8fd51aa212ba284c00f17f9028e05190e0804b055434c802489b31ef428487a887cf13641f3450d843234ba0b6ce3d1ece0ea409e816d26c110ce5a9843282db34b40b645018ac23d142804507801e2b2a280c4551f0513ee0078ad289db24ac007889a89b72dcc0078a9e8993273c007898c817b02f461444ab9a2238241128de0886710cc5bb8c6a88671434219449786d6405a23bd189048111be272908288672d8c5aa442d8d324262213c617141506b600781ac8843003c5674419801e2b5a1ffc5d300ca119c7c243e78a661e621f1cd111c0a0f6c70443d1801e2a521d3c3d10f810e8e0078ad887170d9c54a438582fa1da21bdc06700d226021afc00f15510d560a884e3220d0d1622b834486a30d44451424d83ce3ca46ac824d070d0d46007893882c305847894345888632f21a0c60f0ade184a021c5f300850cce046828723b50cc64db830d801e2622027c04f15ad0ba64ca800f13c102e612d80b885b30b1437642cf8a2a1fc2162c51522790b0628b9176856f308c154c00f15a902a605482b6833f067c56b424d849a43d2147d0f50371095e2db85a50bd5025e4a885ff012e343a062c0c5152900be029802e8497079c371825684370a148e44211850e171a017c02f023201ea104c2130495029604280eb01490816102928115f60d9456e420595de2c1c1b58ade83bb2b34565835d1591071e56681ad95960d8456d419f959a0a944c4419d9a4e2b6a0cac60119e9032e23b80ca818b26240628ad08303025c3fc414584b63c6c377825702b104de12d82c0826b086c71f413386de250207fc00f183d03862eb8d16817b309430b8c1e80e3003c6064057a11a3da4417404f801e3092022c00f1851004e51e800f809e003c0b4904900ae004c8e9817d06a217047e48c1a8027004c09980ff051d004e07f828f2092011409b8057017a3f6c37a87d90a6203fc009800f02d23f241828fb902fa0d6c0a090d90eda071c113856480af015c0228071009e35ba038c057026e0e3c022800f02d203fc0e9807102a2060c0098f79060a038202bc05701ff03fc05e86e881ff03fc0094133a0c2004e1a8801281cb07dc1568246817b003c0b490490ce21a34203817c8027004c027c6d5001e05a482486e91ec619c4154817c8027004c0278bfb026e003c37a87d90fa213a460591af0ce2065436d816920923d8c387817c809f1bd43ec8fd5001e05a4824814522a61d5460d4013801e05a4022904918963054602877d0ea9003e05e831b017a0c1c00986f50faa334c0728f0903061f843c887d90fa204dc0078b9506aa0d445fd86db0266301c98993750ce2302c027819482672f7c47188e109c20e3c0eb838b18160d9c5908f1106fe1a941c986cd0de2088c81082d71cb903961a8800f01ca2d1405e831b002604dc298800f02661a545998265169904ce05e8307002604dc298800f16a22d340999275166504ce37080130dea1f643e8800f026e2cd4989846f0ce2117427b8b5681cb04cc0078b45017a0c1c07286f300261bd43f087910fb21f443ea9019026e1384007838f0bf20e2c1c991af06fe19c478d9021058a2d0c599821d05d903960078b51001e0e3c1aa81d70ee9013e22e846e802702f41838013009e02f47a48045180a01140728c3e8027004c099c31b0179004e05e8307026a013c1aa8351001e02f4022838f0eea3d24099801303ae47bc1c28921035904ce022813725f2060c824817109b64bec5d090a9188d015e0228b4a809f01145a5800f817a003c02b8133009e04dc37a87d90fa213848d786710a6226a4379838f136a06ec7ed867b219104ce02781370a6226a40998365074504ce09b86f50fc21e4429889a926461062027c133009e0d6c1b28beb03e226ca027c133009e064409b86f50fb21f4427091af0d2a1af42c887d51f4e) (ReplayFast.packedGroup 6 0x50e18c80288177000c00e84d70a62156c05d818301aa04b4811801b06b646f451c40bb863202ec2fb86e8827346f45fd412d9496422c51d40d58fb23f543eb873d0faa334c0c1814102a244243868e3680070074001831901aa0c5c181812d06ea26cc78087d91faa135c29891c722a6260a06ac07d01a904b600f89a3003e25c40a087370fb20c0c7ea88271339035618b80d481ff46f464140d580060c6407f8303003a035478087d91faa0c5409691d302720dd454841398a6204e493a8375146504e61ba85c114b104b6096815723a22922096cf010fb23f5426b859f14ad035618b8303003a007c298813902860c5406a83750259050e1ba8b8e8273007c1ba8b60825b49d459f40d5803e035207fc319014e0c5c181801d09ae49dc60384d724ee302451c869502bd029e18b801d0606007c05340d5a3aa288a001c0d5000601f44da40d5862e03540c28003003a01f407f902300360d6c7ef91bd12e903fe03e908b0b9e260a06ac003003e01f44cd4003862e03fc001801d01aa060c811801b06b63f7c8de8a4c81ff0c5c06a801d1e021f54669915b0006006c1ad8fdf06f10356001801d003e408c053ca1902823dcc5a140038006306c0018c17062e000c18c8c190d2a057c51d4003862e000a014c01f169d000e06a908b138a035400e80ff1e021f647ea87d71e4a1cf43ea8cd32116061426b848b0a6215140a08fdf02a2442471b849d0b360cbc195813906a6054c0148085073e0ea43e383fb014e1c7c001895309a6237a07fd08b1495035618c801d003e03545c88a25171e05041bb8315167d035618c801f0a622d345a792f7062a2cca05dca19003f065c00f8199001e004c1a6850b00d9011630683488027011403680bb01fe03540a1846509be14c42ae87d90fa21f5c00984ef091e06440ad81990aa6003c476800b183a027c09686db0ce21a24341867d0a7e309c1f890b70b1a0f245fe4143891e0fac8e040d58176050c29884df0ab61f643cd8347002606640078c21184e035460e41439f4601b207fc0ff1e92004a07fc199001e137c29880bb01d216c42ae87d70f4a30840a180ff001e2ea460e414381760664074800f0b6214c42ae87d90fa201b41a38c270e2613da096c4ef094e209409e83a90d4d040603386c881770664009800f00da02ec0368347001e14c40cc81f1184e004c60f887717fa1f643e8874281ff066407f40bb8cee26da022c199008901b60078199181a007e1b1801f0332004c007806d002e00240f181e706a62f8c1838293121602ec6328793128901b61b184e1032e0fd43f287d90fa201b437491ef0ce219fc30c90010d221ae2036c06d06c50356403935e80db06640078c2918ca2ff200fc0131e92065c0cc8013001e0fd400f81e90af200240f18935077e01b41b9892b027a4a9439d406d8f2611ec19481b30a2e149420b401f8026056c0dd8f99032e035438a806d028e050c00f86091e0d01b60cb801301aa04b40dd871502b63e64036818d036204040da412d802606ec18d819701aa1c541fa819902b6417c24f86e9041606f42f040d5825a0fd4009815b03763e640cb8329033206cc28b8527031a03540368345028e1be21a2c01303320ca41fa81b30a4a003c1b1929509c206ec0cb853120be0f1c203800f252a14c42aa8345240619c47ed440798c232c465c844b0f2d0f1e06b851c825b004c0cb8329033204b424f4373a2de24aa0cbc197027a0d8c3588013029205c429884e1001e06641b984f923ad065e009831b0a620d8c270800f03320dcc27c85590fb21f441e386b1002615542f693531e921b540b893171eb612246ea8ee50932065c76a91791b1d0dce1b1819906e6004a1e3c01303320d8c1b9853109c2003c27c85590fb21e6c3e8831b078d0fd61838012878f003c9a986e90ce21ad434a89e3179e2f2a1b9c6b1001e06ec18d935486c706640078c27068f0c7c00942d58aae118c2eb83f4836706ec0d942918c7a3ada0dad3651b95066618b8012829b05640a685f081bb150c1b184c50f0901c623185d31ae9004e00981f109b61cdc3ec8fd5068e01c47e485f902f901c600984db068e419430981f10a11004e1a3800f181a037403883470026136c30086c081bb004c03883470aaa0e1c2f380dd03b2101c91e817d0d1a3d8c7ed86d70db206d416a8cf5066d03761b9834700e2004c2f383c70e6e1f5c39e8387030a14c430d82b302fa1a342a08f6301ba3f6c36c90870dfe04f40cc80990522065491d81b8878f1cdc3ec87d1001e0f1c6678c6b261633422f3c071068e004c298800f14ea293c3f58a76880f1cdc3eb8f250e7a1f540c285310a8a003c2458407028238dc24e867101320ea45ec860f0bce30d230dc7370fae3c9439e87d5030a14c42a2800f0916101c0a08e37093a19c41d484d30c1e45bc61a460f8da21f1c1fd8c1c802701c400945e7a05e278a009c347002614c400783050c1d0df608481d880e30d1c18484db00e2003c1be8fe524d604f41e38f7318d50f1e0078e7317f90df600783c7001e3dcc5fe43738bce0dcc1a3837d09b618043aa437d86fa1b92309c00f23aa3082307cb990e66309a300c7370fb23f542fcc00f22a62ff22fbc6710d1a101c0b845e789b61cdc3ec8fd506e641941a3800f0bce05548028c208bcf003c1a3837303e2))) (q (q (ReplayFast.packedGroup 6 0xcd452b414786060c5c1108147180e293436885690365051e18b8213028e1b441b581b3066a28846d681f309361764033818c83670a8c2ea82f709aa424c1cc8374828f0c6418183170426088453285d5028e286c6d681f30936127a0a3c22103060dbc1bc40bb825a01b405d80df06320c0c18b8213044206cc10589d913ea272c1b58147134636b40f9849b06f6175c0c641479396139c0a3420b84420c0c03680df025a082c4d9831706060c640d984e90d2a02ec1098155028e0e5c0e28dad074a495c22081f3003a126c2b185d900d23e4c25d89e708d627aa105c221136906ce4bf897712ea26042ea86d106d6423417b883309aa1d2c6d6919f072d04b603680bb01be0c641818213044206cc0968063041633a46418caf044e2e44070c1c51b5a07cc24d80e0844f055478a915a841701b405d820b0606302a105c221060601b406f80bb036604b41058063044e08be0e2849b1a31089e031848d0e5e334c8ad8719103e2e3c2ea91108417018c65692cf18bd04b603680bb025906ce05d831906060c5c109898313f227344fb815509d248342ea8147134a07146d683a524ae11040f9801d093601a425d8f9313da11ac4f441479c86361491b8135827a4dcc00e40df80da088406f80ff85623c8c37486d90db9037e036831906060c5c10982210176037c07f813500c62b2c0a38aeb165a0dac15181b3154a36b40f9849b03a3175c0dacd39072a34ca0d9c2a300c60c647798501003a2c6c78f937319d611ac4928fd8828f0c0c0a3418d864234e20a3c363159104d65098a03140a28441b586d10baa0bdc26a8dad036903fe4c684d312dd037e03680bb06320c0c18b82130442266457d8b31142a2cbc1b9806306ee17545538dad03e6126c6998395065e34e205dc31906060c5c109801b041632cc1ca82da80db0c641818317044204d403682b10dd219c4170868d052a0a3400e92130006023431b86610b9202ec06f80ff04763c9440a814720fa31fa0a3c6950d7503fe34680031045037e640907d151902ee79d822680db04d418c8303062e088405d818d028e037c0d9806d01fe31fc031834d211a1354909882f0a821a347ea90a71f8503fe274834d180901b618c8303044201b429884e301fe1a5422541b3836627c44f78563139106ce036908b072d037e24c869501be0d1c031806d0a6204e41fa40df89320f2406f89d4828f0c641818317042648740d986d1028e29545448a8b06d6175427282f6828f01b48458147144506ce5318a650a6208ba0c6c221026a02ec18c8303062e06340e88063068a01b4298813903650d166738c81259e33920e8c9f307f627e20c6ca9315222a344c1840714b102ee18c821300361b546fd8bc7072a3d8c05d81d1031904d618c8303062e088409a82b123de1ba433882e10d1a0a54146801d2426023431b86650cc211042e483c7068a136c27c85090a162bac2538ae68a173fbc7ea87190fb2207c473926f165114264cb8da3131513e657c8af5094f450c25344db941e284c90084a78a5a35d21a2cb2b13322bb41a28a14878f19841098fad200104d618c8303062e04d425384db092e134c27a834d15d62b9c1e38c0689eb138c2748b28892f1b445078a1314062844270849689b72cac4cc8b31165e0f1e8a183c689a726544cb8563131504d600d8dfb072a04d2255c2211829129e57a898d15ee281456e84e31fe63f5c3bc449f8ede352224cccaf18ba32ac4ec8ca708d201b42988aaf16d5112e63283c7180d101e34c83c687f727dc9068f7a87eb0f1c5b443f1902620747ce8fbf09e90f264ea89db138e47d44cf43c789c21754848877887373f547ab434d869a42321cbc99d12e2268c2b189a086f3084c86687471faa16cc51d41b586f22a5c553898513f6423491981b486f30ddc95d833514050dde4cc8aed142a055c7d24375a4a23aba1b9c99905462cba197c32f15910d1e1a38ca686c74234274834d8bba20ba1a3ca6325c632921a2c52d0c590cbe565836b15b50b6e170877a826b04d4708418d9c12063462441cd839a0e6a113ca45204a2d2a0cbc4ab032e342c1138de484430b6c1ca822085b741cc19786db062a2aa47b182da865f0c0c18a86e905c208841cb810d17ea4cb2110c5a50dd107464df82a3188d04d61978ad6802b08840e8801502690cbe151898885b7000c5d042238dd20b8414a422183a2349410a8d2e83a334d400a8e52837b404c89c41b5a23e49ca0d9cb8f144a2d8451789a4832f12ac11182211a2d06362ea8c4682bf1144234899082a714b4132414b9c560e6475f4147943e27ec5108f7b142d050e5498a5924ea2a4209cc4e302a21ce492440a789c6054453c92488053052c6564003803a135c29880030ab6050c05380d500520dd4096c317149500a600e84d7000614c42ad80a701aa060c01487d90fa21f5466980e9003e15543748671062e0b6c89a81d1025a38548ce832b0271050e2988029003a135c2ad87d90fa240b48d740ff8ab61f5407f8bb11f3a317207fcb6b0b0a2d7a014c31900520dd46288303003a135c298855b0faa0c640a18f9d181100a600e84d70a62156c3ea8cd30632007c3a881470052050c07f854b027103fe91080fe828f007418c902318a200a626b85310ab61f540148bb1183104e6811801b06b604e205dc3170175) (ReplayFast.packedGroup 6 0x26a141c28301350a16142809a849f093c04d40af815e026a0fbc1f70135080612d8200857b096c15e425184b60942159c2b301350ab6156809a852b0a5404d428b8516026a155c2ab013502ae055809a816302c404d40b5816a026a0b5c443075614cc24583e70f661e8c3d3922d0f7605ac19c402b95ae311c72c82eb20f61c9c3d88fd3060605f43388c0720fa2a445108a8f03060dbc542802a85d7006c2ce418f831e0bca16dcd63027f0a0471741338bfe099206fd2bb0306054427486950a920dbc0998f9d1eca46c46c285030d9e1b34409813f0e5a1ae435e85910741002e00580de80af002c02b40d9801603620dec00b03790936005824c8497002c125428f80160a3a15fc00b0aed0ac6005868a855f002c87a42938016128a148c00b0bf50a360058f2884ff002c315427180164282133c00b10410996005858c84c7107c08f841684bf045c1fc425583de4d8c12a424196de003c54d423b857e32f42268cc8845f36842178d8c844f089c6b682811cdd089e13e827b1b3d088e1338e22844313841b382fc842f1aac0f281e907060594180420b83ce078c96d8d650135056614681590135080e28a924283fb002c0f391d883f709f472941d183a23a2c1358ec283df0a4c0f7809a81e303c407b8e5681372af40078be306322af404d8abd03f6401c007837117c507ee55e800f1989026e00f809a83e71a647fa4181852e06040c241d184be09dc75241cd839a39bc1358e48839b098c13e8ea4838b32d40078b0c8383003c58441b5991e003c57c41b3928a24c430b893e8347231c00788868333352410b8e84815b02b41f782b4831b0d7c5cc4187830e3acc75d863f1d79061e0c386490c863b020c3c2911d69061677086470c9a3bba0c0c6450c9e3ba20a9c2031a85052e0c3825f0a21051e13a82811d8504e629881388287099c17540c18be203040ac413585023baa07fcde91c5e09fc6b140e19bbe24ba06fc5412609034601e8037052902ee4c5801f139101f634a8699181501b60c0825880af015c26783cb1041015e1f9843f0a4a0a3a015d0b723124332014c52f240500762ba81fb210d006e18a802b00360c0c7af82af039a08841c6401b863200745d0801d1892007400d802b00fa015c18b8029060647fc0e082af00da02ec544896512c6301c0aa836b1a9e4234417877705ea0c8478781fd01a102ee5228563180901b600e801b1895015e00e801b00ae00ac03e8221062e01b418180bb17162e245ae8563143d02ee015807d044201b418192d701764aec52240bb951a339464084e908ee35e2036cca9194a2d9c53186950baa13a435e830307e100a6255801d8036015c1108199063200740148bbf1cea2cf2014c02b0036015c03e81990632007411083170fca1f546698fa700520c0c0368b3f211a2cd2036c53110224b7a014c0030a8228a43b98bbc803b015c015801b00fa0664110831700520c0c036801d242e02ec5c88e73144502ee8ad87471faa02ec54784e325e102ee298908b0346050a036ccaf16d6299c4a58c5c805300ac02b801b062e01f40cc8221060614c4014806d180e02ec97b8b60817714c4845873314b101b629882710fd62e3c73d8142805314c4014926d0d2a1f541328cd316d2467c603401d9906422c5af401b80ae49ac001801d00360d6c79d8317148a2ac45a54057860601b4015807d04420c5c18c8057156a2bd45938ae71656283c2b18b2880af2b24015807d00da0c6418b822100ae2ab455d89fd15721d946a74057805601f40368319062e0abc11080bb03822b2c02b84f501be0c8456b908d10663efc2b19265115622a458886a101a1037e015831900fa0abc5978b31048220747df9265162602d411140bb8176015c27a80df12962a8c2b18aa481bf2cbc5538b3103160da423b90aa8177088454c8afb12960c5c502406d95aa408c36a802b00fa2aa418c8f63003a2b2456c8ad70d32054a02bc497142900ae18a802b00da0c0c5ca402b862a037c05d806d1cb214f4070831901fe00ac2758f1f26e633ac92b8dad027a0b7c1cc8603028e05540a5836b026a015c59e4135830a35e46c2874509d21cf44d681351799052e5ee8b3f09d20da46c24147946628c46f18a16805703fc06f80e1030a02ec036801d005604b6816907c8057396409681c50056227a096ca330da204cc50b40ff9ebe02ea070c22100da2e5a06fc31500da2aa205dc06d0176037c18a8303175d037e06f8315017601b41818aaa817702ec07086e90ce2055483f868d0039038656a8315017601b49308986817701b405d80df062a0c5c51640df8e4e000a05dc06d062a0c5c4fe406d844201b407f80df00da0c641818213044204b405d814700c6052c0c68c5d180e06cc0708b5e83670db40d9914c831b052c06f80bb00da04b40a38063063208840e881b5171a32ac0e2836b031906d603680df025a02ec0a3806303a2052c1098221054608bc18c8b6b06d617b424d85ef036907461b7919f03672ac43a3801d1faa429c9b9414b81760c6418182130366301c15185d50bda052a0d9c06d01be04b405d814700c6088421a92d1182e0dac5a681c5031b0c8424d8d12826b40bc2488134828f0c641818317042608840a38a8f14ce295c151836b031a288c6d681f309360dec0e8418d84420c5c18c8a670606)) (q (ReplayFast.packedGroup 6 0x3a4c75381e9019a3a8c324830b04560a3c148409d8f2600447d182c903de02d400d83f7013a05dc7248dcf1d4a157c3ab8759068218ec0af8487061505de00d81a3065a0c4c00d825b01f7007c0e3409d87ee0b2400881a30a861bb428c851f0dd218243c98fa303de02dc05780b502b2006c070826f009e45d4101817701f606c40dc822b013a061c0d6801b017906c600d8165055e08142c0800f1e5606cc0c3809c81f7006c0e780fb1bd105de00d879307ee0b2400881a30a863e8c0bb83070865068e6e88e5f1d320b8c76940118f26004407081ef1f4602d40ac801b050d061e7388ef505c6376a04ec09d1d4d03ee70f8dff1c5e00b47a9818680230b240f780b500360fdc00881d90361004600d87931f4600441878386802307bc0ac8fa301f6004400d80b5058500463c980b500360ab42368387002207940d1830703b242d49c1431383aa06c66ff8dcb1bd20b8c71740fb863211042a186ed0d9618243c9835b1f46056414b81ef016a026400d8389070e059415b8331003e2b345658adb198603ec56c80c303620c4c0ec409d9c92373c74d8ea50abe165c2f9809c86331e4c7d182c903de02d400d83f706160e2415b8331003e114c568430b9d3e399477582e31bad08a611482cc85c713042af42c985c61ba2143c30b070d03ee07d87250e523e9c3ed86f7095a0b22108c24d04220742115c65b1725083e18c8286840300cc107822b0ae608021b5c2f70cc509a608d81f0847f08fc75282811afd08fe134823e84c70fb4131427b84f62aa21b1d16104a505ce0938172852307546ff425d988e007c58141338cd2199414c8132837b17fc0de40cf84ba0a0446c40cd8b420a42000c0cd0002033a136cd3104da33fa1acc1f9048d0d2e503801f14e10ce6611801f159909d629781668483159422e8240847709d413b8d9e82bf057c007823a866b027c29b840b06720eac26c42c5858a3e82197d0fd09390c86857846b1e3e45d2186c1e303ce0562107c22b041d095e33482570cc90bf617586ec81df01a44b940399b5603bc6b140138072004a172c2f50835087e7358e3f043e3492163c11f1f210a2e0b685ff02b109ee56b82a1159909c622b8465131d09ae2138a1484a31924321825082bf09ac0af8455162d09ae0af899284bb36441348e9c84ab09546bd82811d41095613582691b2d09466ce827b1cd905364f2814c849b27942f8423f84d6367a04ac321066a025412842398cba0a5210bc57b04e107d61b283ce83e338bc13e8de8836f40c41be8f9a8343137c38e40c581d203120cec35f15990076156801c8203119c080416d84ba05620b5c21705f900b601681f48267079c099414589ce05b2076c01b049902860a2832e80bf06740014019801e280405084f100c2038400c80e9001e01940db908115921a8c188805f00fe34fa00cc36b003201840078ad115a601940764019801e038456780e1001e0184238835900320682050c061001e0384050847106b205ac0d0ca0d14120eac22d87ad1dae02640d0416b8142003c0708acf00c20d6423880e1003303a4032845b1a8601fc72d823f0472006414540a183e2003c27d8a01001e2b6400780e125ce2b3c030869509ba03a41d5806502d634fc07680a100fe0ab475841f180c2003c0708b151612282c58d83ab08b60194163836d105e2a748f1836f15e607c457141a1808207ba0c5c3911d7101860078989208e003c0708061061a11f478f83d1038615b42618f99034242040c541a1808245e41dc857504a9062e0e18e1e80c3062c1d1836306ce066c007847d1e3e0184506885701c22824379838f0a7a072c8f792e7097e0eac7678ed70886282c1ac82bf0c460e2437582b106961494466418b87460d8c0cd800f12de41cc4c686d103160b94070800f131e0e3c7a481a1137a15fc4c84363871e44a495d867106c63f4c26443638d2a0d9c9508813253217241b68829052e152423e86670c2a1e5441788330e960f541b1427184e21bb21b7c06509ce05540ba872f08c23c8a076c42b01da0f9a1b6c15106ce4a849a442958be20a521b5c00f01c22b3a1b4c12100fd0d8e0a884e9208642aa1afc00f07162b6a1a9c47106a5025e839809686b311c40e584bf0c460d6421c85231e450d668398cf486af0b2c1934353887a10ec25f91cc862f2c1400f8cca84f3358c71782791c2104ce2db8132862b12f4265817e847708ec65e845513bd08ee234845113b9060611d800f03010c0e0078aec83db003c50a4023804607b2166c359001e0d5a12dcc8b001e2bd20c3c5971ec1061634687f681a30344376418188c6113458b402b830e060432581848027150c17a820104064a22001cad7009e00ac0098b4d009e0c5c027802b00360d4c0018303180e096c4a591f514ca4194547425b809e00ac00d83530a62000c1818c07152232b492490650fb233a43e8916b062a2f6a068c25b0599026e068809a8183096c060401d803a026a1a6c6030135006e00d809a83ff07fc04d414d84b605321a3c5cb01350936126809a8497096c12540e581ca026a0ebc1d701350a6614c809a868b096c252433584b63232197ce2101350c8612d91b28633096c6fa430184b633e217ec25b1e950bde12d85c685eb096c7aa42eb84b63cb20fcc1f901350a1e143809a85130a2404d40b7816e) (ReplayFast.packedGroup 6 0x34f2136c26d04fa39841ec8d2084db35141ec8ed884d3412406340ff93ca03fc08d8227056503fe15989e501fe09a415940438c82010a0f9cd051b660f6c6dd41b3836634ba0d2cad1001e069205ec40f0849017e02f800f017907460f9800f162d02de05b80bf03a104a62a182eb0ddd03ce09480f301b9063e0e58457030d05860b0818e8407080c35a4255996619c41c9878b0fa2174c35b42298b2a08a430541fb83f6003c54e421784e2116c587800f042d0186007806115b5072e21081cc81df09140cf4097865205b203bc0ef0c4e01dc79e8471039612fc04b41cb88e2072a077c0770a7a1bb41a986db032901de077815903de11c407081090a7a072c4dd84bf09e6046c21b81cf1f22196403b40d38bb2034a077c1e308e21ba479185a9057d01de238910b018e0ab40c6856b00ee03bc1b491ec8483033c12a83d707ba09b469e401b8036090213dc01b0ac909ce00d8350838b006c0e2419d80360672051c01b0145062600d8188817b006c05e427180360ba20eec01b03b9071e00d81c681c7006c071425d8036356212dc01b11dd095e00d88ea849b006c15e424b80360b0a0e9c01b03a5073e00d81ce848f006c635423f803632c210bc01b196d084600d8cba83fb006c53641fb80362dc20f9c01b197907c600d8a4e83cb006c53b41d580360e220e6c01b183906e600d8c22836f006c51e41b580362dca0d6c01b168d067e00d83268323006c614416b83ca078c060416388b607ea060c273048e063205ccde91a324e0c1128bb71c550256045824d011602540ac841305ee199204ac41301160844332408b8182025401d808b02c602e417a4163812a00ec134816a812b030407082c108f6006c28d85210a2e08fc04a819103aa0b6a05cc2b9017103060cf80c102c608cc126419f85ea058e11380c1882a058c060858f033e0bd40d6811b05d630f20cfc0c108260ae40cf85ab0b460dac0ac41ad85d605620cfc0c1082a163c0b18413057219a42ef824b03a103060608333033e07420d2c01b183d067e060823305e9030601d80c1007605ae79881cc82c7058c24791750dd1058e20784150a1e14a2077c06701dd057e29e9073042e0962085c31f018d042628985230dd9040e7158e2507ae387a069c1f70319031e1d1815e817702ec27e925881773844712811f1ac5020618d818c80530ab40fb8158804b1b547b18f5f00521b547b680251ebe02ec04085d3009d020600d800f0d620204272879325ce3b6c3499085103a3efc06381c5161e2c2c2ab40c78756094c58f40bb9ebe06f2040c6d524224c62012c6d51e460094014c25d037900969358187003e3f843c98b0b004a115c0408ae50d321ba43388028804b006c0c3801f1fc21e4c01281ad09da2b841a786990dd247bc338867f24061864220827105661992049c2b10dd102063a486e8804b006c012800f04ba06d41c0808101260e743c990e10dd2185431490730ce22c5c58f92850389024e0da809300360adc040c01b0aaa06d4012825d0d6202ec0858103036a02ec1c0802504ba1ac406380811f3648fc0d280c301ae185492e804f0ba6003c8688e17096a1a641c8871715c5020604080c78aaa06d41c0934f004a003c04e845708c6031c5874081803606d405d810b004a09742aa808106921ac443787d90fa204240b1903102d607c40db82d301ae034c08781fd24ba43141ac4163801e013c0f98ac8821321bc3ec87d10faa1eac1c086e109ca003c8c084d10d22030c06b811102121ae486886bd1632350c33883d521d63d6c58740bb8036009412e8555036a13940078163037226542e9846310de067c3ec87db0fa220148428653268602ea0dcc02504ba006c007819f15e21f6c40287d90fa2139420c85d30646421430a903b159106d62838025803606e44db825715de007c12d82bb03861f0c7f08cb3036a39f492b9227190e314c3388a5b070a00946424257867606f2081c605020614ea0dcc27b03720b440de41b9803603a40dc86a90b9906e600d90610702095c0dc8093208a0c5a12bc01b01260d2a0dcc27f04ae024c0dc427f80362b7c049801b24c22c0212bc01b0ba6019400f8093224615ba0afc01b184d040e1c0934f0b120d140af810302220a6412b829484f7006c60642778036141c606426f803609ea06ec01b0661031e00d838103221b8406e8fed07d6031c263849509261c1c06c827f08620eda12ec00f20922b6211dc01b0daa0d7400786850dd614ac2ad87e10f220e4c18e827a84430c740c64205a02243c2101c6710d01062e0c58ed0826f006c09b41d9803607620f8c01b03e107ee0a0833483e30d5c040418d803606320f4ce0f0ac2370a0dec01b067106e600d825c83673a141ed8e7e8363006c5fe41ad80362bf400f81c4834705743b8409d803602720c3c01b056d060600781811656003c374867104422b6a0c0c2a9205a08820bbc01b1599057e2a38381037a0d22027c04f0037057c1cc89e5016e006a0afc9e503e2006a05bc15f016e4b720afc0b71d8503ee11d8d82819b0a0476e40b784ee07ea04ec181009d00460e685430dda1b5c37486090f2600447d182c903de02dc05780b500360fdc0d1809d0642033419681a304b603ec18940cd8346056400d8e491b9e3a942cc855f0ea61d5c3bf8759059a0d04308832b0be6)))) (q (q (q (ReplayFast.packedGroup 6 0xc14071408d83061cdc3eb873d0282035471b8189013214c41aa80a701860a42043c661009d014e32d800a8073090c0e7403182aa148c7d0400b801644347128031009e118c0c3403180164434712803101fe11940c34031801600bc33485e30319002e02980ed009e004c018802f031a0a6401c800b1bd101461de80b1011900e67088e25047a07e468c80f707b2037470f80b50779002e018830d00a603b4027802f031a177c00982991c4a07ac14a800b1c3e0f641228d18801700ec00583be806303b402780531c5e389400980391bd2166432c8e310be60ab40c680ff089e119403384831a321fcc03f8f511ab6157c05d81d11b9600c43ce4039809e38bc15680ff05120a0c6b180391bfe03d40438d191c3e00d4028807a80a703b402780531c56031c08185d9012a0634156866880a7014c076804f1c4a03fc1d2865f039638bc374845f089210041fe827303a2358c70f8627124a002c1e0410d80ee0692076ce2501da38ac3248e2e81db38940868e310c8e03b4708410d8c7648442db85e481db18ec23385ed00260622046c0dd00e60ef2029c27f017d0106017818c806702344b3402f93ca043401780ed0066084c017804101e6083c16b805281db16f41098bf680a71d8c10d4041841200ba019c213005e16f45fb932c805f084c01989e5032e01040178ddc8083087410a8de48067382402984ff1bd6084c10c8de1006637cc0a582e11c1e164470585f505ae3804922866b04520b342ea880c80670b840198e3504f235740f482d704ee382c7ed81e319de33c4700832b1c060104377806d0daa065400681d501da05940b040418a8615040208e050806072a0f4c2e11c163c6c27b8541008238142018c2d05be07a2029c213043e380410082fb1c060cac13b90210446065c017c05313560a54017802a84470b8478d41bb8376013a100c21f04262fd46948d1b032e03cc70682011c6a0b8470581df248a383c2f98228843f084c17c82d717ea065a100c20105ea0f8a10dc337068609da10bc0690aa2118c2eb87d90f363f541f28dee8407038402741fd838243720f8c69b0965055600980b5056903a628380e9002607f405a835d09c60554007804f03964994297845d0b0a081477c8adb052e09bc02e823b03ee07c406341fd89c60d7402781fd040a0e4c220845108ba1e3c7df855b0a56069485e81ca83fb004c0078297019e09ba0f8c7d50fb240643e8842d21f64442074c00f009e11a4152820506ba2b2a03cc0e900f101ee074807a83db03a424041e581d212220ecc0e9090d01fe074807e83af03a448941cf81d2092a0e2c0e903b104c607481ce81bb04c406e412f825e037205ac0b501b9070e23d80dc838311e406e41bb88ea03720d3c47301b9044608880dc823b047406e4127824e037208dc11b01b9044e08980dc823f047c06e410f821e0372090c12101b9066623e80dc8247048c06e4125824a037208cc11901b901ce03980dc831f070c06e418985560372037c06f01b9035e06b80dc815702ac06e40b18162037208ac11501b906160dd80dc81ff03fc06e41818302031a099c2ad026505d629b82b082573e8c09541738026075a06ac4dd01a905360f8800f1405051e0fe800f1415050e0f681e4827f0c0c123413784ae003c446413584b6003c447412b80260d1a094c21f033208942864117860a0632082c00f035903ee34a83c50ba613942ed91470fa21b2c101407580ea0372068cfc51165033e0fb8294819b19c42e840bd80264d3c838900f049e024a05bcd890fea36ba059c663009d00ae331802a80bf04ac06e400380be000a056c035013b1c9c1dd4013802602dc37686db0299022e0d3809c8027004c07f824d0466004c07f80b701a200447c881ee802704dc0458013015a03ec06740ad811605ca04ec1a90356099a045c0b701a1004e009809d0116038409b408b813a004c06e844f08ce119405b8c4701163c640e8409d8026037405d801301ba113c22d8467042e01dc04e4013802603fc0278459039502760e0823e802703fc22080ad019a004c0948301026a027416e8251009d027607f84410236045c08280b307a609b404e85a7017904d622080ad002604a405b81850836098c10d4013819a11040088013046a04d408d8143030a1ba209ac011016e090416781850ddd004e00882f50026097c12040cd888202b40668011046e1d0417240cd816e0bf205fc669009d02de2a180b70a7a063a05dc46508b6071205bc0b70132089c05d80b70a82150c02080bf026a0a0409f8127049a08dc77880cd07b6352a09fc13f016d04d60928235049902fe0a380b6817704d405bc543017602fc16380b6817f3bac958827d017e399207dc11b044502ee29e80fb0176244c6b140bb817614f40de40fb831203ea05dc543017603747c8829b1b06150c05d8f91044e02ec119824c817705d405d854301fe02da0bac0bb045e03fc00785410a861084569916f0e7604f43388174845f14f415440bb809e0a7405d4189852e02ea0bac5410a8617c4020822e81e315544ad815109c605a40ba80f101ba062413442b1813e0cbc987429180ba03ca0e4c1c901b90a3e0a8816903121e0406e417980ce17648168178850f340c68c427f9c2238943278e2a84e316ec2db843c805700ac027426d84da0f741eb8d1f04fa) (ReplayFast.packedGroup 6 0x31c14a803f855a4bbc0c64007815201ec82480c7000e00fc00189e521ba02b401380b9855a06342ec8e2a815b0ef42d382e70776123c86e81e701fe0a54083811901820bfc14680ad09de0c548bd90c303460bca056c0ff0c72061c0d6828f036d02a682480c7009e174c001844107521ba43388bc90fb221bc0c3407b800e279403d815903de047c209896680f700ec0f740338066063203cc9e5052900e60f281d901b628da003c03f13ca001c041807b009e00e40558295031206342eb80790b4617b486e83bf0d8a24f203ccd611bca0414713403980f6001c006800313ca009c0f2841303de02440e7804f00f200e40544079815201e4192922b018d02a66d58d1901d6358a03dc007001a2794054834d03860ab40c6807b017100fe01f86e8815300344f280370156027607f8294806f0ef42b990dd13ca009c156818d00f600ce1068128804f27941a68032801f34046928d4b1a9a009c05440099b3636ec0758d4880072794004804f00060d340568033052a05640d380b103fa04740b14003801e3d7c14b8009009e11041d48037013a11ac8248003018e0c8c2e98803205a2f2201bc00f1ebe002429e89e50382069c0c4811f024a07f41de8635000606340f787e30ae615d42d3820d1e362eb2007cf5f0012013c4f2803b006e07040d38189024e044c0c6863500063e1c2eb85ed03963bbc6dc8d991cd2181c00740379ebe0a5c004804f08820ea401b846b2092031c27285d3039e000c19188091eb21e7c1ef83ff078a0c6c0a3403793ca00ec0f780070a7a00dc2ba85a71e36096201bc9e5007607bc003853d0a9a0ee424790710c1201b2004c53d01c224941de83b9000e0024275815f006d00ce14a8159007600ca0b1c0c1218a077a0aac38104ed05460e9802e829703fc0274149838a00ba0a2c14902fd05060e9800a827b0a7c03b400f801e359a09cc00f04dd04c6007826a818b003c062412d801e0672054c00f015100860078020822f003c0ee410d801e071a082c00f03b5040e0078ac881f3003c50040f5801e2c9206fc00f15b503560078b2a814f003c569409f801e2a52008c0130021025623181d080ef003c0bb4069838a0a1a01ec5d904d100de01e803703dd01968f3811d1f0d018e0e482ee803f0c6c0e74011850a0a24008400f812a0c6c034807700c60634007802f1e9204c2007c07700ca003c00f8149036d007e14b818d00d2040c03b801f0ebe031c2c3810d039e01a203bc063001e06b404f80c709ca007c007807701c21e4c02785d31f461ba413b86711d0e064203bc09f018e01a400f800f014e063403381cb0942035403b817904210356027824902e1029e18d809580ca025204fc065001e029a04dd07b04ed0196034816901360fdc06a800f00c606b4034809b013e14dc00f818302a201943af813d1e423faa032c06900c605a4098801f0a72026c0b1806501be03d402780c7095e1cfc817813d26e503d600f800f00ee495c10840df80d2018c00f800f0942495c0da409b80d2007c0078103201a026c027807701e9026e0348103201a018c0b48131003e003c2338e25034a11ac0e6408da0c209da034c013003e026c03485c90bae013c0cc80ff0cd101a604680df0136007c0e4800f036e018c0d68151020a07342218117018e01a42738f9320da03e43d0875f0e3240ca08bc06909ce17649ae8570813706340fb8189020a007c007811701f213ac29c809b025a15d43478f1b02d904b600f83bd19d5045e0078105039a007c04681c9036e018c5e281ac820b1e4c00f80df01c2013c22681c1084618d40018eec81bf007c04681c9001e06dc08280de81eb038411f40df81ea007c00781a501f2069c00f8077009e003c03181ad02a2064412b91e7018e1a5406f84a9022e06c2082c01f034a069c78f410380c6041207acf5f003d023600f80f5011903b630b80fa811b003c07681cd003e023402784591c4903de03b804e81db007c070804f1c4a11340d283eb02a9018e03180ed00c6007c0c780f5888207040cc81a7003e003c0e68f5f034a0fa4027801f001e06440018f8701f6031a076c01f031e0e92071c18f0ace144c06b8439099e12c206ac00f036e03e40b181cc812b003c0db4063a092031c03180d5012a003c0db91b70361035618d801f037e018c31d818d039e00ba031c06320a6007a031c0630e4e0254007817d036e04b40d84017802e00244b3820a80c7013c18e818d00c61a1c06a4063803e01dc00781a501c206dc0e680d500c6051206ac01f00ee003c0d280e1036e073407c83ab02e902561848094819b18ec0e74095818e0c1c00781b71fc20254066872701f1033600781910d2a14d48168a2a812b007c007813d02824dcc07c408d83320e9203ac0750081007e00781b9037a06b404681cd003e03e47e4827721161e4c0c8401f801e06f40dc8f010faa02340e6801f036e06b406681911f3a0252066c10b1e021f643e884d7001e033418390b7036102ee18480c6814f0c7c0db408d801e06e422b800f011a063400f831b036d023600781b9037a007c0db800f1e9203e426b85310aba1f5466981ad060e06c493b915b011a064413b8173009d025618381b0811b14c493a810a803f061c046818d00d2003c00f8139035902360c38169003e074c0078013035a3f7c04680f91f92)) (q (ReplayFast.packedGroup 6 0x14bc22f84e1020604d409b8365080a0bb4991804d0df61b3c366870a803b00443388007002a072c22f8c7d19861f647ea830500ae0c1c0c682e70bfa03e200bc4e1001e46bc06f401581be003e012809f001e02340818011001e02347af8077001a001c0eb800b0026000c70f8cf719e6022c0ab8187117e069406d84df018e005463e81ca802b1a643ea87d90fa20e9c842400f9ebe001c0eb800f009e028a007c011000e075c009802f031a007400b80a3007602d2003c0070296412437482e1052a046405f80a9048a081a003c013005200540a5802b005e0634003803113ca003c06040318056005470f40078296005470f8011000e168c06e80b10779003e00a814b000e2794007812f01ba45b403680eb0112015400480e680570ea400a802b1c4a00c4143807b1c6100c600a814b005e06341d480290de63464143814b002a00bc7178e11046237c4024804280570054220800a801f00440078050805300a40188186805300440e580290376005422b8e248053069400a814b005600a40618039041603cc02e82530fb23f5402080f9005e0634039806f02c2053c84e40418052030c0a58015007203cc02e84df04a61f643cd9361075e0e7c222906d0b260f141f487d50f5610a47d38cd30056010403b4039805200ac22283e90a5e01dc04c8253078a1f543eb8cd30f563e9c3d284290f660e7c1d683af007201061af80df01f2027c09b92ad1e6e07c201cc14b0a5e111404c8015005600a406182530fae1e9418687b30fb23f5407c8039001202540819049029e031c7b883db02cd00e60a5801500ee00bc0c6834f016202ac14682af060a0972015c02b018600a2015c4450a5e01dc00a814b04a61f543eb8fa70f4a00ac02087b3075600e408c805f00b6056c04a9049018e478c06f405f82960054015844504a61f543eb87a50a5e01043d983e9081200e408c83c50f5610a42f983af075a00a40b480c90296005401780130c161fcc3ac871b0ed601ac1538d1080b7052c1868015096e004c86184ef016202ac179815d0289010600a814b013200e603a80f28057137c12987d90f361f543d58457005245c40618615025e1e0c015402986c616b200ac0770052412401c8185002a04b4020805b0636031c9bd818d07260dfc10e809f0d5a040a02dc3070071010606f8015807206140149049018e005404f804b011a040a01cc0290aaa00e40e9802501bd00e60149049018e010401a803904a501060088015005215540e980910186035c0e582530faa1eac2d681a4807303e45b68102806b00440e5403180c201da014c18701c200560098031005206344f2814b00720052014c03b029600a40fb8035020900ee2c1858b0afa024a018c0310b7a00ec8248031029603642f5403b829600c411680eb052a047402d4031829627940188039822a0a52018c9e50062160c0a580968063052c0b58031029627940ac4031829603640188123007217fc0548264807300c4091814b016500c6018814b010d00d608e82948063052c06c85ff011e029413280ab0b86017c0728003031a07cc0d980350ece398a008c0310a8600e40088109083900e601c82e1025500e60098079015e150c4f280a0806300c4093818d00ce00e409e8d35024e00e401d817b008100e600880388077049c092803100fe00ec0668083040601a201dc127006201fc0c6803b0291049e00981f70072004409541258026000a08fc63b0eb9045e31d85e8822718ec0f2410d8c7611fa074c63b065203a205ec0bd04ed041e31d85e480a718ec2f6404f80a6013a030c061009d00a6014804e820b04cc02740ff8c7604e2075c3290515006600c804e81cb039402740e1a0e609da06dc261009d007602783290039011613b863b0089028e19480a281b30ca40ff40b98652045a05bc329021902d630c804e815b141413b40a98d5e013a052c32912a1027631d8bc6812b46fc13b4091a06209da047c3290c6d022e370827681071974027407b8cae013a036c629009d016e332804e80af0b2c13b403f8652075201dc03101c2013c03382a31a6900e60098003058900de7c380c6806300c40098543016a000c16c4035890a3afa019cfbb04ed009e29d8276803f113404a400f8b4600aa006c0a5013d00267cd8276800b0c6c0e2400393ca001c001811d024e0a52001c007000627940e2807b000a00341df80270b46002401f810a80130efc2bc83bb0b4615d40e781d9082607bc0eb81c5001203640c98cf48013013c19280c70ba60022006c9e50069001603d8003000e07140eb815b0aa6279424784ef001a001401d83b503ca08e400780c10b8a494c1878032801f0ab40c680330b8a04a2006c07b0006001c0e281d702b6009c00681e503da0ef401b865b055a0f2c2b9857901b6015c6c3805a801b009c03d8007000627942098411081a0ecc0f781e707ee123c0e281d702b6154c01c808f001a022c0368083003e196c156865d031a0024033800e801b075c2a9800d00da18dc29381ab0e0a043405b408f8aa6023c890403983ce0714277848f03ae056c2a98091035201b4294824f067e0a4c370813b0b8a16e411582f300720ab4094818c80f7000c003817b0389001e4f29049018e02a40038413069a08e405c400781522794003803b013a27940038035807602a411c80352092) (ReplayFast.packedGroup 5 0x1aa02dc0350022014c00e810f1c49014e02d805300b606340cd91e7063e054202dc035003a01bc02d801100ca031c71281c900f2037c03b80c7002e0d9c34a906301f101e601a80791e3e029a037c19b00f6050202dc05b052901b6138806e80b700d402d801300fe479c0fb8053831a014c036407f806a066c0e9801d00f601a475c407b806a0074192830f018e005c0c38275020501b601a8077003a009401e8eb280d709c403f405f898a03f202dc01d1c49014606b80510a4a069c1e680e280a3069c06b869f01c5013603d8e2480871b4402d4029803a00d200cc31d00d1004603b8005800a0c6c008831f000b0064002803d044100660028017018d001600c8005013600a4002801901f2013406380430d2a037a021c043018d013629e82bb011a031c028800d00d5006600280290032063418e80c701f23d7c05b83930f161f4494c830500f90066036800500320aec0a1804d05e203d426e8309027e3fbc39a8b3b0756017a036c3610da203e401483930f0e3e9c37b84b907361e2a00cc2130023031c0c6802b0052014c0368ebe800b061c00c8005031a004406380878056021a008c011038a1ac4085408799821f643e8902d0d6d00160028011830e00640088e24800f047c003408381f6001a03fc117000d00460088113000d01ee0038011021901e6068800680eb03b40034073842e001a038c0e9000d01be083800680a7014c003406d819a001a035c255000d007e00f80068037001c008801a80d303fc00340678262001a030c2d5000d017e0808006808b0114003405d80e2001a02dc46f000d015e19e800680ab05bc0034051802202b2027cf43000d01360088c348093176c0034043a0d2001a020c3e1000d00fe2a8800680771afc0034039813a001a019c447000d00c68688006805f1ffc003402b8baa001a014c2a5000d00961508006803b1164003401988d2001a00bc5d3000d00562318006801f36dc0d7818a800f01dc00a800f01be061c00b8007037e1c9c00c4007800e00540c380f7001e0d7c062896b1b5e00fc07040178022072c00992570016000c91180a6802b09a40038015103a3efc578401589c2003c00b807d0d721af42c880250cd6078400380350056117c2978013002a040c09a8365080a486436782cd0b5e463200bc4e10026005c00e80150d2a034c35e4025800e00a4012803518fa1f843c88013005607dc02b818d053e4c8c1ad803305063aaa015c007006a117c0078cc301bd009600b84e1001e01f435e8591001e01f401280148053005c003800f003a00d422f852f002a01f46ba8591004b001c01a8c7d0fc21e443ea8fa72032))) (q (q (ReplayFast.packedGroup 4 0x9ec01f87d9000a000c00e84b70a8213bc468801b018d007601f87d90f36007418d818d007a00d425a805d021500ce13d80111e9212dc01981fb000a0444040803f0fb21e6c00e8019007a018401a86150786042421f4021804203e40858187060e004402081028043004401d84f300b2008201dcf5f0022016c0d38021039200dc0d2805701bd00860148f5f0286019c0a380210076020c05d814c80b700a47af80110a7a00142b391e70392031c0a18147004201d202cc1a7000900360068076801f003c03b405580e201da029c20500ed013e0c08076809707d403b4035834200d2023c03500aa01da020c04b00ed00ee02780348067010401a402f806600d2012c02f00ed00861f48034803b14bc01a4019804a01da005c36100ed001e1b38076800b01dc0028035000e007400580191d71002e01a801d0016031c00b8ee7242201b200dc035003a00ea005c05301ae027a003c00701ae043c02d805300363892003c0350016046c0908013031206340298423003a00f402c80212422001a010cd8f1a8236d40238021010a032a02cc0130312063400581210a9e017c21e84bf099e133402c8065087601ac2d085b480cb00d400e89e502a5016e0298051013d014e01a80530022004c0c4818d003a00f4773801100a6004c0c4805b2422) (ReplayFast.packedGroup 3 0xb32010c11d0041007e00e80150426067a00ac187002a007c0638305010e063200fc01b030e01cc188818c801b004400640058882001400f400d8026007401480c70daa00340c4818d007200ac0cf8f6d03a638aa006c029018e00340c680390049003618286d5006a0d6c05c800d0e0a01140138431000900d600e801b007600d40e98e11030e03c404f403b8daa402438285bf006602f201ac1550067006c0c38055020500a6822835b063a006c0348187002a014a010c0130312033a00ec169003703e4010801b002214f4031401b803600440c2801d01ae18241d8401d805200440c2804c803700a4019804d0026)) (q (ReplayFast.packedGroup 2 0xc740004003802a003400c818701be006c271804b020500060088005002600740068015018e007c0c6818903ee013c00181411c4a399400780011a8603bc00b8ee68003004c006801500fa008c3a787530e461dfc00082cd005e00c406a40038026007c0c681f7002a000c0108de91c3e00b43a9877f0066) (q (ReplayFast.packedGroup 1 0x1c9504005800a037a000c01100b20002002cf5f0001000e0008f5f01be0044000818f006e014400180090206011c0d240038016010a000c003031a) (ReplayFast.packedGroup 0 0x4001801b000a09a400b86952532204c3e8804903f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27376 : (runProg 6 (evenMask 217) (s27376,get4 s27376 0) p27376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h36 h64 h78 h87 h90 h92 h118 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u100 := (R u36 Z1837 36)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s27376 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3826,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z932,(R (R (R Z4907 u23 23) u78 78) u87 87),Z932,Z932⟩,⟨Z1959,(R (R Z5525 u23 23) u87 87),Z1959,Z1959⟩,⟨(R u113 Z2725 113),(R Z7332 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z193 u100 100),Z4118,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u30 Z1115 30),Z5037,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R Z2097 u100 100),Z5701,(R Z2097 u100 100),(R Z2097 u100 100)⟩,⟨(R u126 Z2983 126),Z7552,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z380,(R (R Z4408 u23 23) u87 87),Z380,Z380⟩,⟨Z1412,(R Z5152 u78 78),Z1412,Z1412⟩,⟨(R u45 Z2306 45),(R (R Z6730 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3258 u128 128)⟩,⟨⟨Z618,Z4748,Z618,Z618⟩,⟨Z1614,Z5293,Z1614,Z1614⟩,⟨(R u113 Z2514 113),(R Z6978 u118 118),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1001,Z4933,Z1001,Z1001⟩,⟨(R Z1995 u118 118),(R (R Z5545 u23 23) u87 87),(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨Z2815,(R Z7383 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z263,(R Z4168 u78 78),Z263,Z263⟩,⟨Z1219,(R Z5068 u78 78),Z1219,Z1219⟩,⟨Z2201,Z5740,Z2201,Z2201⟩,⟨(R u107 Z3033 107),(R Z7623 u118 118),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z396,Z4534,Z396,Z396⟩,⟨(R u92 Z1456 92),(R Z5179 u78 78),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u109 Z2324 109),Z6788,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3378⟩,⟨⟨(R Z748 u16 16),Z4780,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5335 u23 23) u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3984,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 Z1033 92),(R (R Z4972 u23 23) u87 87),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z2049,(R (R Z5573 u23 23) u87 87),Z2049,Z2049⟩,⟨Z2844,Z7411,Z2844,Z2844⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4258 u23 23) u87 87),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1251 u87 87),(R Z5091 u78 78),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u107 Z2229 107),Z5773,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3080,(R Z7682 u118 118),Z3080,Z3080⟩⟩,⟨⟨Z472,Z4575,Z472,Z472⟩,⟨Z1510,(R (R Z5208 u23 23) u87 87),Z1510,Z1510⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6869,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3458⟩,⟨⟨Z811,(R (R Z4822 u23 23) u87 87),Z811,Z811⟩,⟨Z1782,Z5372,Z1782,Z1782⟩,⟨(R u113 Z2613 113),(R Z7174 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z4067 u23 23) u87 87),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1099,Z5006,Z1099,Z1099⟩,⟨Z2065,Z5664,Z2065,Z2065⟩,⟨(R (R Z2888 u118 118) u128 128),Z7469,(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4373 u23 23) u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u92 (R u90 Z1348 90) 92),(R Z5130 u78 78),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u43 Z2248 43),Z5856,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u109 Z3147 109),(R Z7833 u118 118),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u107 Z551 107),Z4692,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1576,Z5257,Z1576,Z1576⟩,⟨Z2476,(R Z6927 u16 16),Z2476,Z2476⟩,Z3506⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4864,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u36 Z1859 36),(R (R Z5420 u23 23) u87 87),(R u36 Z1859 36),(R u36 Z1859 36)⟩,⟨Z2667,(R Z7295 u16 16),Z2667,Z2667⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3831,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z983 u87 87),(R Z4913 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1967,(R (R Z5529 u23 23) u87 87),Z1967,Z1967⟩,⟨Z2750,(R Z7338 u16 16),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z221 65),(R Z4128 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1133,Z5047,Z1133,Z1133⟩,⟨(R Z2101 u100 100),Z5711,(R Z2101 u100 100),(R Z2101 u100 100)⟩,⟨(R u126 Z2989 126),(R Z7574 u118 118),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z384,Z4472,Z384,Z384⟩,⟨(R u92 (R u90 Z1443 90) 92),(R Z5165 u78 78),(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,⟨(R u45 Z2310 45),Z6761,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3263⟩,⟨⟨(R u45 Z633 45),(R (R (R Z4754 u23 23) u78 78) u87 87),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1622 u87 87),Z5303,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u113 Z2518 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1014 u28 28),Z4941,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z2017,(R (R Z5550 u23 23) u87 87),Z2017,Z2017⟩,⟨Z2821,(R Z7389 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z272,(R Z4178 u78 78),Z272,Z272⟩,⟨Z1238,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1238,Z1238⟩,⟨Z2206,Z5746,Z2206,Z2206⟩,⟨(R u107 Z3042 107),(R Z7639 u118 118),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z400,Z4552,Z400,Z400⟩,⟨Z1466,(R Z5184 u78 78),Z1466,Z1466⟩,⟨(R u109 Z2328 109),Z6795,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3395⟩,⟨⟨Z752,Z4793,Z752,Z752⟩,⟨Z1731,Z5353,Z1731,Z1731⟩,⟨(R u113 Z2557 113),(R Z7065 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3996 u23 23) u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1064 u23 23),(R (R Z4976 u23 23) u87 87),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2053,(R (R Z5578 u23 23) u87 87),Z2053,Z2053⟩,⟨Z2852,(R (R Z7422 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z318,Z4284,Z318,Z318⟩,⟨(R Z1279 u26 26),(R (R (R Z5103 u23 23) u78 78) u87 87),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2234 107),Z5779,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3099 u128 128),(R Z7708 u118 118),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u90 Z501 90),Z4624,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1516 u94 94),(R (R Z5229 u23 23) u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6877 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3464⟩,⟨⟨Z821,Z4844,Z821,Z821⟩,⟨(R u107 Z1827 107),Z5378,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2628,(R Z7183 u16 16),Z2628,Z2628⟩,Z3724⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4080,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u30 Z1103 30),Z5011,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2069,Z5668,Z2069,Z2069⟩,⟨(R (R Z2892 u118 118) u128 128),Z7480,(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩⟩,⟨⟨Z353,(R (R Z4380 u23 23) u87 87),Z353,Z353⟩,⟨Z1360,(R Z5134 u78 78),Z1360,Z1360⟩,⟨(R u43 Z2252 43),Z5870,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R u126 (R (R Z3206 u94 94) u118 118) 126) u128 128),(R Z7837 u118 118),(R (R u126 (R (R Z3206 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3206 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨Z565,Z4708,Z565,Z565⟩,⟨Z1584,Z5264,Z1584,Z1584⟩,⟨(R Z2484 u128 128),Z6935,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3547⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4882,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z1892 45),(R (R Z5425 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2677 u100 100),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z2677 u100 100),(R Z2677 u100 100)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z988 u87 87),(R Z4917 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1980,(R (R Z5535 u23 23) u87 87),Z1980,Z1980⟩,⟨(R Z2759 u62 62),(R (R (R Z7342 u16 16) u64 64) u128 128),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1145 u94 94) u118 118),Z5053,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5716,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2999,(R Z7584 u118 118),Z2999,Z2999⟩⟩,⟨⟨Z388,Z4492,Z388,Z388⟩,⟨(R u92 Z1448 92),(R Z5169 u78 78),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u109 Z2314 109),(R Z6767 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3324⟩,⟨⟨(R u109 Z660 109),(R Z4761 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u30 Z1627 30),Z5311,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u49 Z2524 49),(R Z7023 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 Z1024 92),Z4949,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z2032,(R (R Z5562 u23 23) u87 87),Z2032,Z2032⟩,⟨(R Z2835 u87 87),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z285,Z4206,Z285,Z285⟩,⟨Z1242,(R Z5080 u78 78),Z1242,Z1242⟩,⟨(R u43 Z2216 43),Z5761,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3052,(R (R Z7672 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z405,Z4562,Z405,Z405⟩,⟨(R u30 Z1471 30),(R Z5191 u78 78),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u45 Z2333 45),Z6811,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3433⟩,⟨⟨Z772,Z4802,Z772,Z772⟩,⟨Z1756,Z5359,Z1756,Z1756⟩,⟨(R u49 Z2579 49),Z7152,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4028,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1089 u87 87),Z4994,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2057,(R (R Z5585 u23 23) u87 87),Z2057,Z2057⟩,⟨(R Z2864 u64 64),(R Z7430 u118 118),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z328,Z4302,Z328,Z328⟩,⟨(R u90 Z1287 90),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2240 107),Z5787,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3121 45),(R (R Z7807 u64 64) u128 128),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u43 Z519 43),Z4640,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 Z1522 30),(R (R Z5234 u23 23) u87 87),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6900 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3491⟩,⟨⟨(R Z825 u78 78),Z4851,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u36 Z1840 36),Z5403,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u36 Z2642 36),(R (R Z7271 u64 64) u128 128),(R u36 Z2642 36),(R u36 Z2642 36)⟩,Z3741⟩⟩,⟨⟨⟨Z178,Z4100,Z178,Z178⟩,⟨Z1107,Z5016,Z1107,Z1107⟩,⟨Z2083,Z5690,Z2083,Z2083⟩,⟨Z2946,(R (R Z7487 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z359,(R (R Z4384 u23 23) u87 87),Z359,Z359⟩,⟨(R Z1383 u28 28),(R Z5140 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2274 107),(R Z6248 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R (R Z7845 u64 64) u118 118) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4734,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1599,Z5270,Z1599,Z1599⟩,⟨(R u49 Z2505 49),(R Z6955 u118 118),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3559⟩,⟨⟨Z906,Z4895,Z906,Z906⟩,⟨(R u109 Z1930 109),(R (R Z5430 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2681,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2681,Z2681⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z993,(R (R Z4923 u23 23) u87 87),Z993,Z993⟩,⟨Z1991,(R (R Z5539 u23 23) u87 87),Z1991,Z1991⟩,⟨Z2801,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨Z247,(R Z4152 u78 78),Z247,Z247⟩,⟨Z1212,(R Z5062 u78 78),Z1212,Z1212⟩,⟨Z2175,Z5732,Z2175,Z2175⟩,⟨(R u43 Z3009 43),(R (R Z7611 u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z392,Z4512,Z392,Z392⟩,⟨(R u92 (R u90 Z1452 90) 92),(R Z5174 u78 78),(R u92 (R u90 Z1452 90) 92),(R u92 (R u90 Z1452 90) 92)⟩,⟨(R u109 Z2320 109),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3339⟩,⟨⟨(R Z693 u16 16),(R Z4767 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u92 Z1668 92),(R (R Z5330 u23 23) u87 87),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u49 Z2529 49),Z7028,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3918 u23 23) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 Z1029 92),(R (R Z4967 u23 23) u87 87),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2044,(R (R Z5567 u23 23) u87 87),Z2044,Z2044⟩,⟨(R Z2839 u87 87),Z7406,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z294 u78 78),Z4232,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1246,(R Z5085 u78 78),Z1246,Z1246⟩,⟨(R u43 Z2224 43),Z5767,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7677 u64 64) u128 128),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z429,Z4570,Z429,Z429⟩,⟨Z1503,Z5203,Z1503,Z1503⟩,⟨(R u109 Z2356 109),Z6858,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3439⟩,⟨⟨Z776,(R (R Z4818 u23 23) u87 87),Z776,Z776⟩,⟨(R Z1778 u100 100),Z5367,(R Z1778 u100 100),(R Z1778 u100 100)⟩,⟨(R u113 Z2603 113),Z7164,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4052 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1094 u87 87),Z5001,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u36 Z2061 36),Z5657,(R u36 Z2061 36),(R u36 Z2061 36)⟩,⟨Z2873,(R Z7440 u118 118),Z2873,Z2873⟩⟩,⟨⟨Z341,Z4328,Z341,Z341⟩,⟨(R u92 (R u90 Z1336 90) 92),(R (R (R Z5112 u23 23) u78 78) u87 87),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u43 (R u36 Z2244 36) 43),Z5840,(R u43 (R u36 Z2244 36) 43),(R u43 (R u36 Z2244 36) 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7823 u118 118),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u107 Z542 107),Z4652,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R u30 (R Z1544 u26 26) 30) u62 62),Z5251,(R (R u30 (R Z1544 u26 26) 30) u62 62),(R (R u30 (R Z1544 u26 26) 30) u62 62)⟩,⟨(R Z2457 u16 16),(R Z6917 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3498⟩,⟨⟨(R Z829 u78 78),Z4856,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u36 Z1850 36),Z5411,(R u36 Z1850 36),(R u36 Z1850 36)⟩,⟨(R u36 Z2648 36),(R (R Z7286 u64 64) u128 128),(R u36 Z2648 36),(R u36 Z2648 36)⟩,Z3760⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4105,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1111,Z5029,Z1111,Z1111⟩,⟨Z2090,Z5695,Z2090,Z2090⟩,⟨(R (R Z2971 u26 26) u62 62),(R (R Z7511 u64 64) u128 128),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4401 u23 23) u87 87),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u92 Z1388 92),(R Z5145 u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2298 45),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u92 Z605 92),Z4743,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1605,Z5286,Z1605,Z1605⟩,⟨(R u113 Z2510 113),Z6965,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3578⟩,⟨⟨Z921,Z4902,Z921,Z921⟩,⟨Z1949,Z5494,Z1949,Z1949⟩,⟨(R u49 Z2693 49),(R Z7326 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3828,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z936,(R Z4909 u78 78),Z936,Z936⟩,⟨Z1962,(R (R Z5526 u23 23) u87 87),Z1962,Z1962⟩,⟨(R u113 Z2726 113),(R Z7335 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z194,Z4120,Z194,Z194⟩,⟨Z1122,Z5042,Z1122,Z1122⟩,⟨(R Z2098 u100 100),Z5706,(R Z2098 u100 100),(R Z2098 u100 100)⟩,⟨(R u126 Z2984 126),Z7558,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z381,(R (R Z4410 u23 23) u87 87),Z381,Z381⟩,⟨(R u92 (R u90 Z1440 90) 92),(R Z5153 u78 78),(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,⟨(R u45 Z2307 45),(R Z6732 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u45 Z622 45),Z4750,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1617,Z5298,Z1617,Z1617⟩,⟨(R u113 Z2515 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3604⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1002,Z4934,Z1002,Z1002⟩,⟨Z1996,(R (R Z5546 u23 23) u87 87),Z1996,Z1996⟩,⟨Z2816,(R (R Z7384 u16 16) u118 118),Z2816,Z2816⟩⟩,⟨⟨Z267,(R Z4170 u78 78),Z267,Z267⟩,⟨Z1220,(R Z5069 u78 78),Z1220,Z1220⟩,⟨Z2202,Z5742,Z2202,Z2202⟩,⟨(R u107 Z3035 107),(R (R Z7626 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z397,Z4536,Z397,Z397⟩,⟨(R u92 Z1458 92),(R Z5180 u78 78),(R u92 Z1458 92),(R u92 Z1458 92)⟩,⟨(R u109 Z2325 109),Z6790,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3382⟩,⟨⟨(R Z749 u16 16),Z4781,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5336 u23 23) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),(R Z7056 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3671⟩⟩,⟨⟨⟨Z87,Z3992,Z87,Z87⟩,⟨Z1034,(R (R Z4973 u23 23) u87 87),Z1034,Z1034⟩,⟨(R u36 Z2050 36),(R (R Z5574 u23 23) u87 87),(R u36 Z2050 36),(R u36 Z2050 36)⟩,⟨Z2846,Z7412,Z2846,Z2846⟩⟩,⟨⟨Z300,(R (R Z4259 u23 23) u87 87),Z300,Z300⟩,⟨(R Z1252 u87 87),(R Z5094 u78 78),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u107 Z2230 107),Z5774,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3092,(R (R (R Z7684 u64 64) u118 118) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u90 Z488 90),Z4576,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1513 u94 94),(R (R Z5223 u23 23) u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z6873 u64 64) u128 128),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3460⟩,⟨⟨Z812,(R (R Z4823 u23 23) u87 87),Z812,Z812⟩,⟨Z1784,Z5374,Z1784,Z1784⟩,⟨(R u113 Z2614 113),(R Z7176 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3719⟩⟩,⟨⟨⟨Z158,(R (R Z4068 u23 23) u87 87),Z158,Z158⟩,⟨(R u30 Z1100 30),Z5007,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u36 Z2066 36),Z5665,(R u36 Z2066 36),(R u36 Z2066 36)⟩,⟨(R Z2889 u118 118),Z7474,(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4375 u23 23) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u92 (R u90 Z1349 90) 92),(R Z5131 u78 78),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u43 Z2249 43),Z5859,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3150 109),Z7834,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u107 Z556 107),Z4694,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1578,Z5258,Z1578,Z1578⟩,⟨Z2479,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2479,Z2479⟩,Z3512⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4867,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u36 Z1861 36),(R (R Z5421 u23 23) u87 87),(R u36 Z1861 36),(R u36 Z1861 36)⟩,⟨Z2672,(R Z7301 u16 16),Z2672,Z2672⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3842,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z984 u87 87),(R Z4914 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1968,(R (R Z5531 u23 23) u87 87),Z1968,Z1968⟩,⟨(R Z2756 u62 62),(R (R Z7339 u16 16) u118 118),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4132 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1142 u94 94),Z5048,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5712,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 (R u90 Z2990 90) 126),(R (R Z7577 u64 64) u128 128),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨Z385,Z4474,Z385,Z385⟩,⟨(R u92 Z1444 92),(R Z5166 u78 78),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u45 Z2311 45),(R Z6764 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3318⟩,⟨⟨(R u45 Z634 45),(R Z4756 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1623 u87 87),Z5306,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2519 113),Z7016,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1018,Z4946,Z1018,Z1018⟩,⟨Z2018,(R (R Z5559 u23 23) u87 87),Z2018,Z2018⟩,⟨Z2827,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨Z276,(R Z4180 u78 78),Z276,Z276⟩,⟨Z1239,(R Z5076 u78 78),Z1239,Z1239⟩,⟨(R u43 Z2212 43),Z5747,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3044 107),(R (R Z7642 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z402,Z4558,Z402,Z402⟩,⟨(R u30 Z1467 30),(R Z5186 u78 78),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨Z2329,Z6801,Z2329,Z2329⟩,Z3399⟩,⟨⟨Z753,Z4794,Z753,Z753⟩,⟨(R u36 Z1742 36),Z5355,(R u36 Z1742 36),(R u36 Z1742 36)⟩,⟨(R u113 Z2558 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4004,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1065 u23 23),(R (R Z4978 u23 23) u87 87),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u36 Z2054 36),(R (R Z5580 u23 23) u87 87),(R u36 Z2054 36),(R u36 Z2054 36)⟩,⟨Z2853,Z7423,Z2853,Z2853⟩⟩,⟨⟨Z322,Z4292,Z322,Z322⟩,⟨(R u90 Z1281 90),(R (R (R Z5104 u23 23) u78 78) u87 87),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u107 Z2237 107),Z5780,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3105,Z7718,Z3105,Z3105⟩⟩,⟨⟨(R u90 Z505 90),Z4626,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1517 u94 94),(R (R Z5230 u23 23) u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z6880 u64 64) u118 118) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3465⟩,⟨⟨Z822,Z4846,Z822,Z822⟩,⟨(R u107 Z1828 107),Z5381,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2633,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2633,Z2633⟩,Z3733⟩⟩,⟨⟨⟨Z162,Z4084,Z162,Z162⟩,⟨(R u30 Z1104 30),Z5013,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2077,Z5671,Z2077,Z2077⟩,⟨(R u49 Z2902 49),(R (R Z7482 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z354,(R (R Z4381 u23 23) u87 87),Z354,Z354⟩,⟨Z1371,(R Z5135 u78 78),Z1371,Z1371⟩,⟨(R u107 Z2269 107),Z6009,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R (R Z7839 u64 64) u118 118) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩,⟨⟨Z567,Z4712,Z567,Z567⟩,⟨Z1585,Z5265,Z1585,Z1585⟩,⟨(R Z2485 u128 128),Z6941,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3551⟩,⟨⟨Z883,Z4885,Z883,Z883⟩,⟨(R u109 Z1918 109),(R (R Z5426 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2678 u100 100),(R Z7308 u16 16),(R Z2678 u100 100),(R Z2678 u100 100)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,(R Z4918 u78 78),Z989,Z989⟩,⟨Z1982,(R (R Z5536 u23 23) u87 87),Z1982,Z1982⟩,⟨(R Z2760 u62 62),(R Z7348 u16 16),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4142 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1146 u94 94) u118 118),Z5055,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5728,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3002 43),(R (R Z7587 u64 64) u128 128),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z389,Z4496,Z389,Z389⟩,⟨(R u92 Z1449 92),(R Z5171 u78 78),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u109 Z2315 109),(R Z6771 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3325⟩,⟨⟨(R u109 Z663 109),(R Z4763 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5313 u23 23) u87 87),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2525 49),Z7024,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 Z1026 92),Z4951,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z2038,(R (R Z5563 u23 23) u87 87),Z2038,Z2038⟩,⟨(R Z2836 u87 87),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z286,Z4208,Z286,Z286⟩,⟨Z1243,(R Z5082 u78 78),Z1243,Z1243⟩,⟨(R u43 Z2221 43),Z5762,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3054,Z7673,Z3054,Z3054⟩⟩,⟨⟨(R u1 Z414 1),Z4563,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1472 30),(R (R Z5194 u23 23) u87 87),(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u45 Z2334 45),Z6824,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3434⟩,⟨⟨Z773,(R (R Z4814 u23 23) u87 87),Z773,Z773⟩,⟨Z1774,Z5362,Z1774,Z1774⟩,⟨(R u49 Z2588 49),(R (R Z7157 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4036,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1090 u87 87),Z4996,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2058,Z5653,Z2058,Z2058⟩,⟨(R Z2865 u64 64),(R (R Z7433 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z331,Z4312,Z331,Z331⟩,⟨Z1292,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1292,Z1292⟩,⟨(R u107 Z2241 107),Z5819,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3127 u62 62),(R (R (R Z7814 u64 64) u118 118) u128 128),(R Z3127 u62 62),(R Z3127 u62 62)⟩⟩,⟨⟨(R u43 Z521 43),Z4645,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u30 Z1527 30),Z5247,(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6906,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3493⟩,⟨⟨(R Z826 u78 78),Z4852,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u36 Z1843 36),Z5404,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u36 Z2645 36),(R (R Z7277 u64 64) u128 128),(R u36 Z2645 36),(R u36 Z2645 36)⟩,Z3756⟩⟩,⟨⟨⟨Z179,Z4101,Z179,Z179⟩,⟨Z1108,Z5017,Z1108,Z1108⟩,⟨Z2084,Z5692,Z2084,Z2084⟩,⟨Z2949,Z7493,Z2949,Z2949⟩⟩,⟨⟨Z365,(R (R Z4392 u23 23) u87 87),Z365,Z365⟩,⟨(R Z1384 u28 28),(R Z5141 u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2275 107),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3211,(R (R Z7847 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4737 u23 23) u87 87),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1601,Z5271,Z1601,Z1601⟩,⟨(R u113 Z2506 113),Z6959,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3561⟩,⟨⟨(R Z907 u26 26),Z4897,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u109 Z1931 109),Z5453,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2682 49),(R Z7320 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z995,Z4926,Z995,Z995⟩,⟨(R Z1992 u118 118),(R (R Z5541 u23 23) u87 87),(R Z1992 u118 118),(R Z1992 u118 118)⟩,⟨Z2804,(R Z7377 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z258,(R Z4158 u78 78),Z258,Z258⟩,⟨Z1215,(R Z5065 u78 78),Z1215,Z1215⟩,⟨Z2176,Z5734,Z2176,Z2176⟩,⟨(R u43 Z3011 43),(R (R Z7617 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z393,Z4514,Z393,Z393⟩,⟨(R u92 (R u90 Z1453 90) 92),(R Z5175 u78 78),(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,⟨(R u109 Z2321 109),Z6779,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3353⟩,⟨⟨Z724,(R (R Z4770 u23 23) u87 87),Z724,Z724⟩,⟨(R (R Z1675 u94 94) u128 128),(R (R Z5332 u23 23) u87 87),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u49 Z2530 49),(R (R Z7030 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3970,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 Z1030 92),(R (R Z4968 u23 23) u87 87),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2046,(R (R Z5569 u23 23) u87 87),Z2046,Z2046⟩,⟨Z2840,(R Z7407 u118 118),Z2840,Z2840⟩⟩,⟨⟨(R Z295 u78 78),Z4240,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1247,(R Z5087 u78 78),Z1247,Z1247⟩,⟨(R u43 Z2225 43),Z5768,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3076 u28 28),(R Z7678 u118 118),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z455,Z4572,Z455,Z455⟩,⟨Z1506,Z5204,Z1506,Z1506⟩,⟨(R u109 Z2357 109),(R (R Z6862 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3451⟩,⟨⟨Z808,(R (R Z4819 u23 23) u87 87),Z808,Z808⟩,⟨(R Z1779 u100 100),Z5368,(R Z1779 u100 100),(R Z1779 u100 100)⟩,⟨(R u113 Z2604 113),(R (R Z7166 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3710⟩⟩,⟨⟨⟨Z139,Z4056,Z139,Z139⟩,⟨Z1095,Z5002,Z1095,Z1095⟩,⟨(R u36 Z2062 36),Z5658,(R u36 Z2062 36),(R u36 Z2062 36)⟩,⟨Z2876,Z7463,Z2876,Z2876⟩⟩,⟨⟨Z344,Z4340,Z344,Z344⟩,⟨(R u92 (R u90 Z1337 90) 92),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u43 Z2245 43),Z5842,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R Z7826 u64 64) u128 128),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u107 Z545 107),Z4676,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1572,Z5252,Z1572,Z1572⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6918 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3500⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4858,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u36 Z1853 36),Z5414,(R u36 Z1853 36),(R u36 Z1853 36)⟩,⟨Z2650,(R (R Z7291 u64 64) u128 128),Z2650,Z2650⟩,Z3761⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4107,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u30 Z1112 30),Z5031,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2091,Z5697,Z2091,Z2091⟩,⟨(R u126 Z2973 126),Z7516,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4402 u23 23) u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u92 Z1391 92),(R Z5147 u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2299 45),(R (R Z6705 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u92 Z608 92),Z4745,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1608,Z5287,Z1608,Z1608⟩,⟨(R u113 Z2511 113),Z6966,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3598⟩,⟨⟨Z922,(R Z4904 u78 78),Z922,Z922⟩,⟨Z1950,(R (R Z5521 u23 23) u87 87),Z1950,Z1950⟩,⟨(R u113 Z2718 113),(R Z7327 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z959 u23 23),(R Z4910 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1964,(R (R Z5527 u23 23) u87 87),Z1964,Z1964⟩,⟨(R Z2731 u118 118),(R Z7336 u16 16),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4124 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1124,Z5043,Z1124,Z1124⟩,⟨Z2099,Z5709,Z2099,Z2099⟩,⟨(R u126 (R u90 Z2985 90) 126),(R (R Z7560 u64 64) u128 128),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨Z382,(R (R Z4412 u23 23) u87 87),Z382,Z382⟩,⟨(R u92 (R u90 Z1441 90) 92),(R Z5154 u78 78),(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨(R u45 Z2308 45),(R (R Z6747 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u45 Z628 45),(R Z4751 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1619 u87 87),Z5299,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2516 113),(R Z6988 u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3870,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1005,Z4936,Z1005,Z1005⟩,⟨Z2012,(R (R Z5547 u23 23) u87 87),Z2012,Z2012⟩,⟨Z2818,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z268,(R Z4172 u78 78),Z268,Z268⟩,⟨Z1221,(R Z5070 u78 78),Z1221,Z1221⟩,⟨Z2203,Z5743,Z2203,Z2203⟩,⟨(R u107 Z3037 107),(R (R (R Z7629 u64 64) u118 118) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z398,Z4538,Z398,Z398⟩,⟨(R u92 Z1459 92),(R Z5182 u78 78),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u109 Z2326 109),(R (R Z6792 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3392⟩,⟨⟨Z750,Z4783,Z750,Z750⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5337 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7063 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3672⟩⟩,⟨⟨⟨Z88,(R (R Z3993 u23 23) u87 87),Z88,Z88⟩,⟨(R u92 Z1035 92),(R (R Z4974 u23 23) u87 87),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z2051,(R (R Z5576 u23 23) u87 87),Z2051,Z2051⟩,⟨Z2847,Z7415,Z2847,Z2847⟩⟩,⟨⟨Z309,Z4268,Z309,Z309⟩,⟨Z1254,(R Z5096 u78 78),Z1254,Z1254⟩,⟨(R u107 Z2232 107),Z5775,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u92 Z3093 92),Z7706,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z489,Z4586,Z489,Z489⟩,⟨(R Z1514 u94 94),(R (R Z5224 u23 23) u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6874 u118 118),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3462⟩,⟨⟨Z813,(R (R Z4825 u23 23) u87 87),Z813,Z813⟩,⟨(R u43 (R u36 Z1789 36) 43),Z5375,(R u43 (R u36 Z1789 36) 43),(R u43 (R u36 Z1789 36) 43)⟩,⟨(R u113 Z2616 113),(R Z7181 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4076,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1101,Z5008,Z1101,Z1101⟩,⟨(R u36 Z2067 36),Z5666,(R u36 Z2067 36),(R u36 Z2067 36)⟩,⟨(R (R Z2890 u118 118) u128 128),(R (R Z7478 u64 64) u128 128),(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4376 u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u90 Z1353 90),(R Z5132 u78 78),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 (R u36 Z2250 36) 43),Z5865,(R u43 (R u36 Z2250 36) 43),(R u43 (R u36 Z2250 36) 43)⟩,⟨(R u109 Z3151 109),Z7835,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u107 Z557 107),Z4696,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1579,Z5262,Z1579,Z1579⟩,⟨(R Z2482 u128 128),Z6933,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3517⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4876,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u36 Z1862 36),(R (R Z5423 u23 23) u87 87),(R u36 Z1862 36),(R u36 Z1862 36)⟩,⟨(R Z2675 u100 100),(R Z7302 u16 16),(R Z2675 u100 100),(R Z2675 u100 100)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3845,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z985 u87 87),(R Z4915 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1970,(R (R Z5532 u23 23) u87 87),Z1970,Z1970⟩,⟨Z2757,(R Z7340 u16 16),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4133 u23 23) u78 78) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1143 u94 94) u118 118),Z5050,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5713,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u126 (R u90 Z2991 90) 126),Z7582,(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨Z386,Z4476,Z386,Z386⟩,⟨(R u92 Z1445 92),(R Z5167 u78 78),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u45 Z2312 45),(R Z6765 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3321⟩,⟨⟨(R u109 Z657 109),(R Z4757 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1624 u87 87),Z5307,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2521 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1019,Z4947,Z1019,Z1019⟩,⟨Z2020,(R (R Z5560 u23 23) u87 87),Z2020,Z2020⟩,⟨Z2830,(R (R Z7392 u16 16) u118 118),Z2830,Z2830⟩⟩,⟨⟨Z277,(R Z4188 u78 78),Z277,Z277⟩,⟨Z1240,(R Z5077 u78 78),Z1240,Z1240⟩,⟨(R u43 Z2213 43),Z5749,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3045 107),(R Z7663 u118 118),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z403,Z4560,Z403,Z403⟩,⟨(R u30 Z1468 30),(R Z5187 u78 78),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u45 Z2330 45),Z6803,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3401⟩,⟨⟨Z756,Z4796,Z756,Z756⟩,⟨(R u36 Z1743 36),Z5357,(R u36 Z1743 36),(R u36 Z1743 36)⟩,⟨Z2575,(R (R Z7117 u64 64) u128 128),Z2575,Z2575⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4012,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1076,Z4991,Z1076,Z1076⟩,⟨(R u36 Z2055 36),(R (R Z5581 u23 23) u87 87),(R u36 Z2055 36),(R u36 Z2055 36)⟩,⟨Z2856,Z7426,Z2856,Z2856⟩⟩,⟨⟨(R Z324 u23 23),Z4294,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u90 Z1284 90),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2238 107),Z5782,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3117 45),(R (R Z7726 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z507 u78 78),Z4628,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1518,(R (R Z5231 u23 23) u87 87),Z1518,Z1518⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6882 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3467⟩,⟨⟨Z823,Z4848,Z823,Z823⟩,⟨(R Z1833 u100 100),Z5394,(R Z1833 u100 100),(R Z1833 u100 100)⟩,⟨(R u36 Z2636 36),Z7204,(R u36 Z2636 36),(R u36 Z2636 36)⟩,Z3735⟩⟩,⟨⟨⟨Z172,Z4092,Z172,Z172⟩,⟨Z1105,Z5014,Z1105,Z1105⟩,⟨Z2078,Z5682,Z2078,Z2078⟩,⟨(R u49 Z2911 49),(R Z7483 u118 118),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z356,(R (R Z4382 u23 23) u87 87),Z356,Z356⟩,⟨(R Z1381 u28 28),(R Z5137 u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2271 107),(R (R Z6025 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R u126 (R (R Z3208 u94 94) u118 118) 126) u128 128),(R (R Z7841 u64 64) u128 128),(R (R u126 (R (R Z3208 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3208 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4720,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1588,Z5267,Z1588,Z1588⟩,⟨(R Z2486 u128 128),(R (R Z6945 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3553⟩,⟨⟨(R Z904 u26 26),Z4888,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u109 Z1924 109),(R (R Z5427 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2679 u100 100),(R Z7314 u16 16),(R Z2679 u100 100),(R Z2679 u100 100)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z990,(R Z4920 u78 78),Z990,Z990⟩,⟨Z1987,(R (R Z5537 u23 23) u87 87),Z1987,Z1987⟩,⟨Z2787,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z237 65),(R Z4144 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1147 u94 94) u118 118),(R (R (R Z5059 u23 23) u78 78) u87 87),(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5729,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3005 43),Z7607,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z390,Z4500,Z390,Z390⟩,⟨(R u92 (R u90 Z1450 90) 92),(R Z5172 u78 78),(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,⟨(R u109 Z2316 109),(R Z6772 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3328⟩,⟨⟨(R Z665 u78 78),(R Z4764 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1656 92),(R (R Z5328 u23 23) u87 87),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u49 Z2527 49),(R (R Z7026 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1027,(R (R Z4952 u23 23) u87 87),Z1027,Z1027⟩,⟨Z2041,(R (R Z5565 u23 23) u87 87),Z2041,Z2041⟩,⟨(R Z2837 u87 87),Z7399,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z289,Z4216,Z289,Z289⟩,⟨Z1244,(R Z5083 u78 78),Z1244,Z1244⟩,⟨(R u43 Z2222 43),Z5763,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3073 u64 64),(R Z7674 u118 118),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u1 Z420 1),Z4566,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u30 Z1473 30),Z5196,(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u45 Z2336 45),(R (R Z6828 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3436⟩,⟨⟨Z774,(R (R Z4815 u23 23) u87 87),Z774,Z774⟩,⟨Z1775,Z5363,Z1775,Z1775⟩,⟨(R u49 Z2591 49),Z7158,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4048,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1091 u87 87),Z4997,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2059,Z5655,Z2059,Z2059⟩,⟨(R Z2866 u64 64),Z7436,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z333,(R (R Z4314 u23 23) u87 87),Z333,Z333⟩,⟨Z1306,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1306,Z1306⟩,⟨Z2242,Z5825,Z2242,Z2242⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7818,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u43 Z522 43),Z4648,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u30 Z1533 30),Z5248,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨Z2435,Z6911,Z2435,Z2435⟩,Z3495⟩,⟨⟨(R Z827 u78 78),Z4854,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u36 Z1847 36),Z5405,(R u36 Z1847 36),(R u36 Z1847 36)⟩,⟨Z2646,Z7278,Z2646,Z2646⟩,Z3758⟩⟩,⟨⟨⟨Z184,Z4103,Z184,Z184⟩,⟨(R u30 Z1109 30),Z5018,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2085,Z5693,Z2085,Z2085⟩,⟨Z2960,(R Z7497 u118 118),Z2960,Z2960⟩⟩,⟨⟨Z366,(R (R Z4396 u23 23) u87 87),Z366,Z366⟩,⟨(R Z1385 u28 28),(R Z5143 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2278 107),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3232 u64 64),(R (R (R Z7850 u64 64) u118 118) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4739,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1602,Z5272,Z1602,Z1602⟩,⟨(R u113 Z2507 113),Z6960,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3572⟩,⟨⟨(R Z908 u26 26),Z4898,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1939,Z5456,Z1939,Z1939⟩,⟨(R u49 Z2688 49),(R Z7324 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z996,Z4931,Z996,Z996⟩,⟨(R Z1993 u118 118),(R (R Z5543 u23 23) u87 87),(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨(R Z2809 u23 23),(R (R Z7379 u16 16) u118 118),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z261,(R Z4160 u78 78),Z261,Z261⟩,⟨Z1216,(R Z5066 u78 78),Z1216,Z1216⟩,⟨Z2177,Z5738,Z2177,Z2177⟩,⟨(R u43 Z3018 43),(R Z7619 u118 118),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z394,Z4524,Z394,Z394⟩,⟨(R u92 (R u90 Z1454 90) 92),(R Z5177 u78 78),(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,⟨(R u109 Z2322 109),Z6781,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3372⟩,⟨⟨(R Z746 u16 16),Z4772,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1678,(R (R Z5333 u23 23) u87 87),Z1678,Z1678⟩,⟨(R u49 Z2531 49),(R Z7031 u118 118),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3976,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1031,(R (R Z4969 u23 23) u87 87),Z1031,Z1031⟩,⟨Z2047,(R (R Z5571 u23 23) u87 87),Z2047,Z2047⟩,⟨Z2841,Z7408,Z2841,Z2841⟩⟩,⟨⟨(R Z297 u78 78),Z4252,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1248 u87 87),(R (R (R Z5088 u23 23) u78 78) u87 87),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u107 Z2227 107),Z5769,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7679,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z459,Z4573,Z459,Z459⟩,⟨Z1507,Z5205,Z1507,Z1507⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6865 u118 118),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3452⟩,⟨⟨Z809,(R (R Z4820 u23 23) u87 87),Z809,Z809⟩,⟨(R Z1780 u100 100),Z5369,(R Z1780 u100 100),(R Z1780 u100 100)⟩,⟨(R u113 Z2605 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3712⟩⟩,⟨⟨⟨Z141,Z4060,Z141,Z141⟩,⟨Z1096,Z5004,Z1096,Z1096⟩,⟨Z2063,Z5660,Z2063,Z2063⟩,⟨Z2885,(R Z7464 u118 118),Z2885,Z2885⟩⟩,⟨⟨(R Z347 u87 87),Z4352,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u90 Z1342 90),(R Z5127 u78 78),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2246 43),Z5844,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3143 109),(R (R (R Z7829 u64 64) u118 118) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u107 Z547 107),Z4680,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1573,Z5253,Z1573,Z1573⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6920 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3501⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4861,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u36 Z1856 36),Z5416,(R u36 Z1856 36),(R u36 Z1856 36)⟩,⟨Z2659,(R Z7293 u16 16),Z2659,Z2659⟩,Z3762⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4108,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u30 Z1113 30),Z5032,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2095,Z5698,Z2095,Z2095⟩,⟨(R u126 Z2978 126),Z7517,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4403 u23 23) u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u92 Z1392 92),(R Z5149 u78 78),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u45 Z2300 45),(R Z6715 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3237⟩,⟨⟨(R u92 Z610 92),Z4746,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1610,Z5289,Z1610,Z1610⟩,⟨(R u113 Z2512 113),(R Z6967 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3601⟩,⟨⟨(R u90 Z926 90),(R Z4905 u78 78),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1955,(R (R Z5522 u23 23) u87 87),Z1955,Z1955⟩,⟨(R u113 Z2719 113),(R (R Z7328 u16 16) u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z962 u23 23),(R Z4911 u78 78),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1965,(R (R Z5528 u23 23) u87 87),Z1965,Z1965⟩,⟨Z2746,(R Z7337 u16 16),Z2746,Z2746⟩⟩,⟨⟨(R u1 Z200 1),(R Z4126 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1127,Z5044,Z1127,Z1127⟩,⟨(R Z2100 u100 100),Z5710,(R Z2100 u100 100),(R Z2100 u100 100)⟩,⟨(R u90 Z2988 90),Z7567,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z383,(R (R Z4420 u23 23) u87 87),Z383,Z383⟩,⟨(R u92 (R u90 Z1442 90) 92),(R Z5156 u78 78),(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,⟨(R u45 Z2309 45),(R Z6748 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u45 Z631 45),(R Z4752 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1620 u87 87),Z5300,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u113 Z2517 113),(R Z7012 u118 118),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1008,(R (R Z4938 u23 23) u87 87),Z1008,Z1008⟩,⟨Z2015,(R (R Z5548 u23 23) u87 87),Z2015,Z2015⟩,⟨Z2819,(R (R Z7388 u16 16) u118 118),Z2819,Z2819⟩⟩,⟨⟨Z270,(R Z4176 u78 78),Z270,Z270⟩,⟨(R Z1224 u23 23),(R Z5072 u78 78),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2204,Z5744,Z2204,Z2204⟩,⟨(R u107 Z3041 107),(R (R Z7631 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z399,Z4540,Z399,Z399⟩,⟨(R u92 Z1464 92),(R Z5183 u78 78),(R u92 Z1464 92),(R u92 Z1464 92)⟩,⟨(R u109 Z2327 109),Z6794,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3394⟩,⟨⟨Z751,(R (R Z4785 u23 23) u87 87),Z751,Z751⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5339 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z7064 u16 16) u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3995 u23 23) u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1038,(R (R Z4975 u23 23) u87 87),Z1038,Z1038⟩,⟨Z2052,(R (R Z5577 u23 23) u87 87),Z2052,Z2052⟩,⟨Z2850,(R Z7419 u118 118),Z2850,Z2850⟩⟩,⟨⟨Z315,Z4274,Z315,Z315⟩,⟨(R Z1276 u26 26),(R Z5099 u78 78),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2233 107),Z5778,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u92 Z3098 92),Z7707,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R u90 Z499 90),Z4588,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1515 u94 94),(R (R Z5225 u23 23) u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6875,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3463⟩,⟨⟨Z820,Z4838,Z820,Z820⟩,⟨(R u43 (R u36 Z1792 36) 43),Z5377,(R u43 (R u36 Z1792 36) 43),(R u43 (R u36 Z1792 36) 43)⟩,⟨(R u113 Z2617 113),(R Z7182 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4078,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1102,Z5009,Z1102,Z1102⟩,⟨(R u36 Z2068 36),Z5667,(R u36 Z2068 36),(R u36 Z2068 36)⟩,⟨(R Z2891 u128 128),(R Z7479 u118 118),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4378 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5133 u78 78),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 (R u36 Z2251 36) 43),Z5867,(R u43 (R u36 Z2251 36) 43),(R u43 (R u36 Z2251 36) 43)⟩,⟨(R (R u126 (R Z3205 u118 118) 126) u128 128),(R (R Z7836 u64 64) u128 128),(R (R u126 (R Z3205 u118 118) 126) u128 128),(R (R u126 (R Z3205 u118 118) 126) u128 128)⟩⟩,⟨⟨Z559,Z4700,Z559,Z559⟩,⟨Z1582,Z5263,Z1582,Z1582⟩,⟨Z2483,Z6934,Z2483,Z2483⟩,Z3545⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4879,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u36 Z1863 36),(R (R Z5424 u23 23) u87 87),(R u36 Z1863 36),(R u36 Z1863 36)⟩,⟨Z2676,(R (R Z7303 u16 16) u118 118),Z2676,Z2676⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3849,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,(R Z4916 u78 78),Z986,Z986⟩,⟨Z1976,(R (R Z5534 u23 23) u87 87),Z1976,Z1976⟩,⟨(R Z2758 u62 62),(R Z7341 u16 16),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z4135 u23 23) u78 78) u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1144 u118 118),Z5051,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5714,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u90 Z2992 90),Z7583,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z387,Z4484,Z387,Z387⟩,⟨(R u92 Z1447 92),(R Z5168 u78 78),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u109 Z2313 109),(R Z6766 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3322⟩,⟨⟨(R u109 Z659 109),(R Z4760 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1625,Z5309,Z1625,Z1625⟩,⟨(R u49 Z2523 49),Z7022,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 Z1023 92),Z4948,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z2021,(R (R Z5561 u23 23) u87 87),Z2021,Z2021⟩,⟨Z2834,(R (R (R (R Z7394 u16 16) u64 64) u118 118) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z283,(R (R Z4200 u23 23) u87 87),Z283,Z283⟩,⟨Z1241,(R Z5078 u78 78),Z1241,Z1241⟩,⟨(R u43 Z2214 43),Z5751,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3047,(R (R Z7666 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨Z404,Z4561,Z404,Z404⟩,⟨(R u30 Z1470 30),(R Z5189 u78 78),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u45 Z2331 45),(R (R Z6805 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3432⟩,⟨⟨Z758,(R (R Z4799 u23 23) u87 87),Z758,Z758⟩,⟨(R u36 Z1744 36),Z5358,(R u36 Z1744 36),(R u36 Z1744 36)⟩,⟨(R u49 Z2576 49),(R (R Z7151 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4020,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1077,Z4992,Z1077,Z1077⟩,⟨(R u36 Z2056 36),(R (R Z5583 u23 23) u87 87),(R u36 Z2056 36),(R u36 Z2056 36)⟩,⟨Z2859,Z7429,Z2859,Z2859⟩⟩,⟨⟨(R Z325 u23 23),Z4298,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u90 Z1286 90),(R (R (R Z5107 u23 23) u78 78) u87 87),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2239 107),Z5785,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3119 45),(R (R Z7802 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z512,Z4636,Z512,Z512⟩,⟨(R u30 Z1521 30),(R (R Z5232 u23 23) u87 87),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6885 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3488⟩,⟨⟨(R Z824 u78 78),Z4849,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u36 Z1838 36),Z5399,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u36 Z2640 36),(R (R Z7226 u64 64) u128 128),(R u36 Z2640 36),(R u36 Z2640 36)⟩,Z3737⟩⟩,⟨⟨⟨Z173,Z4096,Z173,Z173⟩,⟨(R u30 Z1106 30),Z5015,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2079,Z5688,Z2079,Z2079⟩,⟨Z2942,(R (R (R Z7485 u64 64) u118 118) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z357,(R (R Z4383 u23 23) u87 87),Z357,Z357⟩,⟨(R Z1382 u28 28),(R Z5138 u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2272 107),(R Z6246 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 (R (R Z3209 u94 94) u118 118) 126),(R Z7843 u118 118),(R u126 (R (R Z3209 u94 94) u118 118) 126),(R u126 (R (R Z3209 u94 94) u118 118) 126)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4733 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1591,Z5269,Z1591,Z1591⟩,⟨(R u49 Z2491 49),Z6946,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3555⟩,⟨⟨(R Z905 u26 26),Z4894,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u109 Z1925 109),(R (R Z5428 u23 23) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2680 u100 100),(R Z7315 u16 16),(R Z2680 u100 100),(R Z2680 u100 100)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z992,Z4921,Z992,Z992⟩,⟨(R Z1990 u118 118),(R (R Z5538 u23 23) u87 87),(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨Z2795,(R Z7372 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z239 65),(R Z4148 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1201,(R Z5061 u78 78),Z1201,Z1201⟩,⟨Z2155,Z5731,Z2155,Z2155⟩,⟨(R u43 Z3007 43),(R Z7608 u118 118),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z391,Z4504,Z391,Z391⟩,⟨(R u92 (R u90 Z1451 90) 92),(R Z5173 u78 78),(R u92 (R u90 Z1451 90) 92),(R u92 (R u90 Z1451 90) 92)⟩,⟨(R u109 Z2317 109),(R Z6774 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3337⟩,⟨⟨(R u30 Z688 30),(R Z4765 u78 78),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u92 Z1657 92),(R (R Z5329 u23 23) u87 87),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u49 Z2528 49),(R Z7027 u118 118),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3910,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1028,Z4961,Z1028,Z1028⟩,⟨Z2043,(R (R Z5566 u23 23) u87 87),Z2043,Z2043⟩,⟨(R Z2838 u87 87),Z7405,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z292,Z4224,Z292,Z292⟩,⟨Z1245,(R Z5084 u78 78),Z1245,Z1245⟩,⟨(R u43 Z2223 43),Z5764,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7675,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z423 1),Z4568,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1477,Z5202,Z1477,Z1477⟩,⟨(R u45 Z2338 45),Z6834,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3437⟩,⟨⟨Z775,(R (R Z4816 u23 23) u87 87),Z775,Z775⟩,⟨Z1776,Z5365,Z1776,Z1776⟩,⟨(R u113 Z2602 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4050 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1093,Z4999,Z1093,Z1093⟩,⟨(R u36 Z2060 36),Z5656,(R u36 Z2060 36),(R u36 Z2060 36)⟩,⟨Z2872,Z7438,Z2872,Z2872⟩⟩,⟨⟨Z335,Z4326,Z335,Z335⟩,⟨(R u92 (R u90 Z1335 90) 92),(R (R (R Z5111 u23 23) u78 78) u87 87),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u43 Z2243 43),Z5839,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z7822 u64 64) u128 128),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u43 Z531 43),Z4650,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R u30 (R Z1541 u26 26) 30) u62 62),Z5250,(R (R u30 (R Z1541 u26 26) 30) u62 62),(R (R u30 (R Z1541 u26 26) 30) u62 62)⟩,⟨(R Z2456 u64 64),(R (R Z6916 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3496⟩,⟨⟨Z828,Z4855,Z828,Z828⟩,⟨(R u36 Z1849 36),Z5408,(R u36 Z1849 36),(R u36 Z1849 36)⟩,⟨(R u36 Z2647 36),(R (R Z7282 u64 64) u128 128),(R u36 Z2647 36),(R u36 Z2647 36)⟩,Z3759⟩⟩,⟨⟨⟨Z188,Z4104,Z188,Z188⟩,⟨(R u30 Z1110 30),Z5020,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2089,Z5694,Z2089,Z2089⟩,⟨(R (R Z2968 u26 26) u62 62),Z7507,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z372,(R (R Z4400 u23 23) u87 87),Z372,Z372⟩,⟨(R u92 Z1387 92),(R Z5144 u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R Z2294 u100 100),(R (R (R Z6291 u16 16) u64 64) u128 128),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R Z3234 u64 64),(R (R Z7852 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4740,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1604,Z5276,Z1604,Z1604⟩,⟨(R u113 Z2509 113),Z6963,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3575⟩,⟨⟨(R u90 Z920 90),Z4900,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1943,Z5459,Z1943,Z1943⟩,⟨(R u49 Z2692 49),(R Z7325 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3864,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z999,Z4932,Z999,Z999⟩,⟨(R Z1994 u118 118),(R (R Z5544 u23 23) u87 87),(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨(R Z2813 u23 23),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z262,(R Z4166 u78 78),Z262,Z262⟩,⟨Z1218,(R Z5067 u78 78),Z1218,Z1218⟩,⟨Z2178,Z5739,Z2178,Z2178⟩,⟨(R u107 Z3031 107),(R (R Z7622 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z395,Z4532,Z395,Z395⟩,⟨(R u92 (R u90 Z1455 90) 92),(R Z5178 u78 78),(R u92 (R u90 Z1455 90) 92),(R u92 (R u90 Z1455 90) 92)⟩,⟨(R u109 Z2323 109),Z6786,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3375⟩,⟨⟨(R Z747 u16 16),Z4773,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5334 u23 23) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2532 49),(R (R (R Z7033 u64 64) u118 118) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3980 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 Z1032 92),(R (R Z4971 u23 23) u87 87),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z2048,(R (R Z5572 u23 23) u87 87),Z2048,Z2048⟩,⟨Z2843,(R (R Z7410 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4257 u23 23) u87 87),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1250 u87 87),(R Z5090 u78 78),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u107 Z2228 107),Z5770,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z7681 u64 64) u128 128),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z460,Z4574,Z460,Z460⟩,⟨Z1509,Z5207,Z1509,Z1509⟩,⟨(R u109 Z2360 109),(R (R Z6868 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3454⟩,⟨⟨Z810,(R (R Z4821 u23 23) u87 87),Z810,Z810⟩,⟨(R Z1781 u100 100),Z5370,(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨(R u113 Z2612 113),(R Z7173 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u36 Z150 36),(R (R Z4065 u23 23) u87 87),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R u30 Z1097 30),Z5005,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z2064,Z5662,Z2064,Z2064⟩,⟨(R (R Z2887 u118 118) u128 128),(R (R Z7467 u64 64) u128 128),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨Z348,Z4365,Z348,Z348⟩,⟨(R u92 (R u90 Z1347 90) 92),(R Z5128 u78 78),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u43 (R u36 Z2247 36) 43),Z5854,(R u43 (R u36 Z2247 36) 43),(R u43 (R u36 Z2247 36) 43)⟩,⟨(R u109 Z3145 109),(R (R Z7831 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u107 Z548 107),Z4684,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1575,Z5255,Z1575,Z1575⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6926 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3503⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4863,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u36 Z1858 36),(R (R Z5419 u23 23) u87 87),(R u36 Z1858 36),(R u36 Z1858 36)⟩,⟨Z2661,(R Z7294 u16 16),Z2661,Z2661⟩,Z3763⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4112,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1114,Z5033,Z1114,Z1114⟩,⟨(R Z2096 u100 100),Z5699,(R Z2096 u100 100),(R Z2096 u100 100)⟩,⟨(R u126 (R u90 Z2979 90) 126),(R (R Z7551 u64 64) u128 128),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4404 u23 23) u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1397,(R Z5151 u78 78),Z1397,Z1397⟩,⟨(R u45 Z2301 45),Z6724,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3255⟩,⟨⟨Z613,Z4747,Z613,Z613⟩,⟨Z1611,Z5292,Z1611,Z1611⟩,⟨(R u113 Z2513 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3602⟩,⟨⟨(R u90 Z927 90),(R Z4906 u78 78),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1956,(R (R Z5524 u23 23) u87 87),Z1956,Z1956⟩,⟨(R u113 Z2720 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27376 ok27376)
