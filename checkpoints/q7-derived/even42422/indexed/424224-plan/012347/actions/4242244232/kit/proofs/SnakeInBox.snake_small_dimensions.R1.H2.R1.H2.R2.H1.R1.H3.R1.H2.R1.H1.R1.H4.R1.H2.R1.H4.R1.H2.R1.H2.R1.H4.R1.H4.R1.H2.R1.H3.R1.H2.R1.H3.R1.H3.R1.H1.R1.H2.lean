import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s32975 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 217441) (lf 3589) (lf 3589)) (node (lf 22051) (lf 27420301336) (lf 22051) (lf 22051)) (node (lf 8202775085) (lf 33344778336) (lf 8202775085) (lf 8202775085)) (node (lf 6381115388755739682) (lf 12254106903588) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 40182409) (lf 13770109259806) (lf 40182409) (lf 40182409)) (node (lf 11980319310986) (lf 13217241786412) (lf 11980319310986) (lf 11980319310986)) (node (lf 8036632797480068) (lf 13487299397640) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 122479) (lf 13080339183664) (lf 122479) (lf 122479))) (node (node (lf 10884489743) (lf 14595415386184) (lf 10884489743) (lf 10884489743)) (node (lf 25682075279) (lf 14182002491444) (lf 25682075279) (lf 25682075279)) (node (lf 31998451342) (lf 5850795318192142) (lf 31998451342) (lf 31998451342)) (lf 31777377)) (node (node (lf 78361) (lf 7261743893483536) (lf 78361) (lf 78361)) (node (lf 47006866) (lf 7472856570040384) (lf 47006866) (lf 47006866)) (node (lf 45639) (lf 14313536387092) (lf 45639) (lf 45639)) (lf 198961))) (node (node (node (lf 75403) (lf 201071) (lf 75403) (lf 75403)) (node (lf 85543) (lf 11978409008158) (lf 85543) (lf 85543)) (node (lf 8470158879) (lf 10188751906824) (lf 8470158879) (lf 8470158879)) (node (lf 61196997) (lf 16377276061732) (lf 61196997) (lf 61196997))) (node (node (lf 4830535838627795972) (lf 14042169907246) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 8200149541) (lf 8741140557774892) (lf 8200149541) (lf 8200149541)) (node (lf 14114132489) (lf 6202638773266444) (lf 14114132489) (lf 14114132489)) (node (lf 15195757137) (lf 7331017689952306) (lf 15195757137) (lf 15195757137))) (node (node (lf 23798817423) (lf 15421668114516) (lf 23798817423) (lf 23798817423)) (node (lf 8386960926004366) (lf 55617588) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 10891858449) (lf 8174475721856014) (lf 10891858449) (lf 10891858449)) (lf 200969)) (node (node (lf 24872563337) (lf 32250060816) (lf 24872563337) (lf 24872563337)) (node (lf 7664854567) (lf 28504533056) (lf 7664854567) (lf 7664854567)) (node (lf 25473621) (lf 12254925841450) (lf 25473621) (lf 25473621)) (lf 205113))) (node (node (node (lf 37032581) (lf 211867) (lf 37032581) (lf 37032581)) (node (lf 43862665) (lf 8738252460682270) (lf 43862665) (lf 43862665)) (node (lf 8740696625) (lf 11288276125704) (lf 8740696625) (lf 8740696625)) (node (lf 64868007) (lf 12117460672554) (lf 64868007) (lf 64868007))) (node (node (lf 4165213703) (lf 13426115510326) (lf 4165213703) (lf 4165213703)) (node (lf 23667758220) (lf 45642798) (lf 23667758220) (lf 23667758220)) (node (lf 8177644761352328) (lf 6907425731921932) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 15194169905) (lf 16379960391736) (lf 15194169905) (lf 15194169905))) (node (node (lf 47000211) (lf 8454714018508816) (lf 47000211) (lf 47000211)) (node (lf 10703752285149200) (lf 28501911606) (lf 10703752285149200) (lf 10703752285149200)) (node (lf 32405562063) (lf 15962004813838) (lf 32405562063) (lf 32405562063)) (lf 198933)) (node (node (lf 81439) (lf 8456226920750104) (lf 81439) (lf 81439)) (node (lf 94777) (lf 28506630216) (lf 94777) (lf 94777)) (node (lf 59093657) (lf 13080633310258) (lf 59093657) (lf 59093657)) (lf 209221))) (node (node (node (lf 43848327) (lf 42803216) (lf 43848327) (lf 43848327)) (node (lf 61170313) (lf 8458289310373918) (lf 61170313) (lf 61170313)) (node (lf 25952346272) (lf 7330599735944200) (lf 25952346272) (lf 25952346272)) (node (lf 65393381) (lf 13079545936938) (lf 65393381) (lf 65393381))) (node (node (lf 23529856651) (lf 29731) (lf 23529856651) (lf 23529856651)) (node (lf 14910510631) (lf 8458841213675566) (lf 14910510631) (lf 14910510631)) (node (lf 54631052) (lf 12113434140684) (lf 54631052) (lf 54631052)) (node (lf 126583) (lf 16383181627452) (lf 126583) (lf 126583))) (node (node (lf 55913093) (lf 23391656976) (lf 55913093) (lf 55913093)) (node (lf 32397157037) (lf 14183613110330) (lf 32397157037) (lf 32397157037)) (node (lf 8459670569719952) (lf 11427313110036) (lf 8459670569719952) (lf 8459670569719952)) (lf 202021)) (node (node (lf 59064991) (lf 39875608) (lf 59064991) (lf 59064991)) (node (lf 48590489) (lf 32265789516) (lf 48590489) (lf 48590489)) (node (lf 115297) (lf 6204153822991396) (lf 115297) (lf 115297)) (lf 211285)))) (node (node (node (node (lf 9735) (lf 202083) (lf 9735) (lf 9735)) (node (lf 87715) (lf 27688737816) (lf 87715) (lf 87715)) (node (lf 21723557161004) (lf 11013942417416) (lf 21723557161004) (lf 21723557161004)) (node (lf 118467) (lf 8386546981433380) (lf 118467) (lf 118467))) (node (node (lf 7047339141565572) (lf 16518888349726) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 23398794378) (lf 7893829403307052) (lf 23398794378) (lf 23398794378)) (node (lf 60658375) (lf 15961200578568) (lf 60658375) (lf 60658375)) (node (lf 32409243343) (lf 23650662448) (lf 32409243343) (lf 32409243343))) (node (node (lf 10884489737) (lf 17069324955720) (lf 10884489737) (lf 10884489737)) (node (lf 23533014671) (lf 14045636759604) (lf 23533014671) (lf 23533014671)) (node (lf 10892384841) (lf 12253578945550) (lf 10892384841) (lf 10892384841)) (lf 26404414603328)) (node (node (lf 9857679021583380) (lf 7262018771392528) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 7664330261) (lf 7262025213843520) (lf 7664330261) (lf 7664330261)) (node (lf 60999) (lf 14313543737364) (lf 60999) (lf 60999)) (lf 207153))) (node (node (node (lf 99987) (lf 218023) (lf 99987) (lf 99987)) (node (lf 10351222038742022) (lf 7893277768440862) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 25954180767) (lf 12116138418184) (lf 25954180767) (lf 25954180767)) (node (lf 60132005) (lf 12116923801638) (lf 60132005) (lf 60132005))) (node (node (lf 38083211) (lf 16518892544046) (lf 38083211) (lf 38083211)) (node (lf 14645748269) (lf 12530312833070) (lf 14645748269) (lf 14645748269)) (node (lf 5912387943877871624) (lf 11703822603276) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 15195755057) (lf 14317562918962) (lf 15195755057) (lf 15195755057))) (node (node (lf 23798817421) (lf 55674452) (lf 23798817421) (lf 23798817421)) (node (lf 8737021485) (lf 62971956) (lf 8737021485) (lf 8737021485)) (node (lf 15192072777) (lf 6697144399978510) (lf 15192072777) (lf 15192072777)) (lf 198925)) (node (node (lf 7612490269928596) (lf 6766277536267288) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 25684176563) (lf 32262643776) (lf 25684176563) (lf 25684176563)) (node (lf 25473609) (lf 13491876431914) (lf 25473609) (lf 25473609)) (lf 205117))) (node (node (node (lf 39131781) (lf 13423689620496) (lf 39131781) (lf 39131781)) (node (lf 61170343) (lf 41448478) (lf 61170343) (lf 61170343)) (node (lf 17070649) (lf 11700580406280) (lf 17070649) (lf 17070649)) (node (lf 16270021193) (lf 6697285597029418) (lf 16270021193) (lf 16270021193))) (node (node (lf 10615537167) (lf 16518894641206) (lf 10615537167) (lf 10615537167)) (node (lf 6589011495) (lf 7472854154121262) (lf 6589011495) (lf 6589011495)) (node (lf 105037) (lf 11426239368204) (lf 105037) (lf 105037)) (node (lf 32409232049) (lf 15967643029560) (lf 32409232049) (lf 32409232049))) (node (node (lf 7120103955) (lf 8455126335372304) (lf 7120103955) (lf 7120103955)) (node (lf 46489261) (lf 33333768246) (lf 46489261) (lf 46489261)) (node (lf 32401365705) (lf 15962005884942) (lf 32401365705) (lf 32401365705)) (lf 214297)) (node (node (lf 10069198377856014) (lf 13214557431832) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 8739122713) (lf 32264740936) (lf 8739122713) (lf 8739122713)) (node (lf 48733) (lf 24738060344) (lf 48733) (lf 48733)) (lf 216393))) (node (node (node (lf 52240007) (lf 15419375140888) (lf 52240007) (lf 52240007)) (node (lf 15966584522888) (lf 8458839066191902) (lf 15966584522888) (lf 15966584522888)) (node (lf 100933) (lf 13074970474504) (lf 100933) (lf 100933)) (node (lf 63296201) (lf 8177090820087850) (lf 63296201) (lf 63296201))) (node (node (lf 27829026447) (lf 13770118172736) (lf 27829026447) (lf 27829026447)) (node (lf 8468057615) (lf 8742240337846318) (lf 8468057615) (lf 8468057615)) (node (lf 10892383759) (lf 6697693887361036) (lf 10892383759) (lf 10892383759)) (node (lf 64868023) (lf 7331843934292030) (lf 64868023) (lf 64868023))) (node (node (lf 14430743) (lf 17061789067280) (lf 14430743) (lf 14430743)) (node (lf 63267473) (lf 15421642156090) (lf 63267473) (lf 63267473)) (node (lf 109141) (lf 6274932737073172) (lf 109141) (lf 109141)) (lf 197927)) (node (node (lf 30249665183) (lf 7894513913724952) (lf 30249665183) (lf 30249665183)) (node (lf 65372857) (lf 30118821966) (lf 65372857) (lf 65372857)) (node (lf 59093200) (lf 6696735035905060) (lf 59093200) (lf 59093200)) (lf 210263)))) (node (node (node (node (lf 71301) (lf 202089) (lf 71301) (lf 71301)) (node (lf 10280715588487714) (lf 28494047256) (lf 10280715588487714) (lf 10280715588487714)) (node (lf 8740697647) (lf 6905775927597064) (lf 8740697647) (lf 8740697647)) (node (lf 117349) (lf 15964957603876) (lf 117349) (lf 117349))) (node (node (lf 11279883) (lf 14041878648867) (lf 11279883) (lf 11279883)) (node (lf 6588487181) (lf 25814925356) (lf 6588487181) (lf 6588487181)) (node (lf 8106588688450694) (lf 6272595201104908) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 32275025102) (lf 8175854674803760) (lf 32275025102) (lf 32275025102))) (node (node (lf 9575653213215752) (lf 14595960645708) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 32123999887) (lf 52465716) (lf 32123999887) (lf 32123999887)) (node (lf 13040393801) (lf 5992632319232014) (lf 13040393801) (lf 13040393801)) (lf 201607)) (node (node (lf 21649239701) (lf 8458424870280208) (lf 21649239701) (lf 21649239701)) (node (lf 8202250789) (lf 27430787136) (lf 8202250789) (lf 8202250789)) (node (lf 111303) (lf 13078754262052) (lf 111303) (lf 111303)) (lf 202035))) (node (node (node (lf 5509637) (lf 214393) (lf 5509637) (lf 5509637)) (node (lf 48057991) (lf 12528165349406) (lf 48057991) (lf 48057991)) (node (lf 25819966622) (lf 13490527963144) (lf 25819966622) (lf 25819966622)) (node (lf 29150759) (lf 13491315439654) (lf 29150759) (lf 29150759))) (node (node (lf 45425293) (lf 26894700596) (lf 45425293) (lf 45425293)) (node (lf 14641547789) (lf 16516057688110) (lf 14641547789) (lf 14641547789)) (node (lf 31327621829) (lf 13490529011724) (lf 31327621829) (lf 31327621829)) (node (lf 29678185) (lf 7331430006815794) (lf 29678185) (lf 29678185))) (node (node (lf 28093784713) (lf 17074685276272) (lf 28093784713) (lf 28093784713)) (node (lf 15183667759) (lf 17066889344054) (lf 15183667759) (lf 15183667759)) (node (lf 6056784125626454032) (lf 6908388073038862) (lf 6056784125626454032) (lf 6056784125626454032)) (lf 208141)) (node (node (lf 15482395) (lf 8736602387921944) (lf 15482395) (lf 15482395)) (node (lf 25684176535) (lf 8458294947518536) (lf 25684176535) (lf 25684176535)) (node (lf 23368217) (lf 12668048011312) (lf 23368217) (lf 23368217)) (lf 215361))) (node (node (node (lf 51718789) (lf 21915268112) (lf 51718789) (lf 51718789)) (node (lf 48587429) (lf 7894514719031326) (lf 48587429) (lf 48587429)) (node (lf 25954185905) (lf 8174474916549640) (lf 25954185905) (lf 25954185905)) (node (lf 12674635349150792) (lf 12667229073450) (lf 12674635349150792) (lf 12674635349150792))) (node (node (lf 21378702987) (lf 26894700602) (lf 21378702987) (lf 21378702987)) (node (lf 8468586023) (lf 7262022797924398) (lf 8468586023) (lf 8468586023)) (node (lf 14649952781) (lf 6485625580573708) (lf 14649952781) (lf 14649952781)) (node (lf 16593398636720) (lf 25529711676) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 11422413333) (lf 8737563386861584) (lf 11422413333) (lf 11422413333)) (node (lf 46489233) (lf 15418957791290) (lf 46489233) (lf 46489233)) (node (lf 32401365649) (lf 21513689108) (lf 32401365649) (lf 32401365649)) (lf 210207)) (node (node (lf 25677344399) (lf 17062862809112) (lf 25677344399) (lf 25677344399)) (node (lf 16257413685) (lf 8739907902151756) (lf 16257413685) (lf 16257413685)) (node (lf 38427) (lf 31180509244) (lf 38427) (lf 38427)) (lf 221517))) (node (node (node (lf 9290325648739332) (lf 51195928) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 87595) (lf 30106239006) (lf 87595) (lf 87595)) (node (lf 5840189336935760900) (lf 18281953288) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 28628523) (lf 6486180168229936) (lf 28628523) (lf 28628523))) (node (node (lf 7259959083474570) (lf 15419385626688) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 5444222897855681550) (lf 13218583964724) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 6020685853485732878) (lf 14312462645260) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 31773241) (lf 8389849006002238) (lf 31773241) (lf 31773241))) (node (node (lf 40185479) (lf 37778448) (lf 40185479) (lf 40185479)) (node (lf 15449483827) (lf 16522768597050) (lf 15449483827) (lf 15449483827)) (node (lf 11969020535546900) (lf 6486176410133524) (lf 11969020535546900) (lf 11969020535546900)) (lf 207143)) (node (node (lf 50676369) (lf 7472851201331224) (lf 50676369) (lf 50676369)) (node (lf 8471737907) (lf 8459670947676244) (lf 8471737907) (lf 8471737907)) (node (lf 30255718560) (lf 11704351085604) (lf 30255718560) (lf 30255718560)) (lf 218455)))) (node (node (node (node (lf 71303) (lf 200045) (lf 71303) (lf 71303)) (node (lf 45435525) (lf 8742237385056280) (lf 45435525) (lf 45435525)) (node (lf 8740691487) (lf 9776435043336) (lf 8740691487) (lf 8740691487)) (node (lf 28625477) (lf 13078740630564) (lf 28625477) (lf 28625477))) (node (node (lf 72205) (lf 45172268) (lf 72205) (lf 72205)) (node (lf 14641550885) (lf 27693980716) (lf 14641550885) (lf 14641550885)) (node (lf 14112034313) (lf 9776984497164) (lf 14112034313) (lf 14112034313)) (node (lf 32138435758) (lf 15966569287728) (lf 32138435758) (lf 32138435758))) (node (node (lf 23794622093) (lf 53560908) (lf 23794622093) (lf 23794622093)) (node (lf 32128196239) (lf 53516340) (lf 32128196239) (lf 32128196239)) (node (lf 13040393745) (lf 11426507803662) (lf 13040393745) (lf 13040393745)) (lf 218023)) (node (node (lf 21649238665) (lf 28491950096) (lf 21649238665) (lf 21649238665)) (node (lf 10840917302076436) (lf 8739906291539008) (lf 10840917302076436) (lf 10840917302076436)) (node (lf 102039) (lf 12254388970534) (lf 102039) (lf 102039)) (lf 219447))) (node (node (node (lf 18094597) (lf 221561) (lf 18094597) (lf 18094597)) (node (lf 31052357287) (lf 12528166399006) (lf 31052357287) (lf 31052357287)) (node (lf 98881) (lf 6203737748031496) (lf 98881) (lf 98881)) (node (lf 61197991) (lf 16377544472614) (lf 61197991) (lf 61197991))) (node (node (lf 53828237) (lf 32263430196) (lf 53828237) (lf 53828237)) (node (lf 23264578189) (lf 24473267246) (lf 23264578189) (lf 23264578189)) (node (lf 31327621769) (lf 6203738284902412) (lf 31327621769) (lf 31327621769)) (node (lf 29678129) (lf 13493731358776) (lf 29678129) (lf 29678129))) (node (node (lf 7330465535301768) (lf 65095288) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 15179471377) (lf 26891292726) (lf 15179471377) (lf 15179471377)) (node (lf 28105874065) (lf 12663470977038) (lf 28105874065) (lf 28105874065)) (lf 213265)) (node (node (lf 82068) (lf 23125317656) (lf 82068) (lf 82068)) (node (lf 8668436978558118) (lf 27701320776) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 65385173) (lf 15966582919216) (lf 65385173) (lf 65385173)) (lf 198981))) (node (node (node (lf 10228231) (lf 14044983498768) (lf 10228231) (lf 10228231)) (node (lf 61174437) (lf 7472852006637598) (lf 61174437) (lf 61174437)) (node (lf 13288408703136) (lf 6697143594672136) (lf 13288408703136) (lf 13288408703136)) (node (lf 33481412297) (lf 15965762910250) (lf 33481412297) (lf 33481412297))) (node (node (lf 27821153927) (lf 30115938362) (lf 27821153927) (lf 27821153927)) (node (lf 14914708015) (lf 27426068526) (lf 14914708015) (lf 14914708015)) (node (lf 5984586550283110412) (lf 8174475453420556) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 127717) (lf 26335021116) (lf 127717) (lf 127717))) (node (node (lf 40184467) (lf 7048850952969232) (lf 40184467) (lf 40184467)) (node (lf 32392961681) (lf 14595394670650) (lf 32392961681) (lf 32392961681)) (node (lf 32405562001) (lf 11289874155540) (lf 32405562001) (lf 32405562001)) (lf 218399)) (node (node (lf 25543126158) (lf 8456776676568088) (lf 25543126158) (lf 25543126158)) (node (lf 10985779033828404) (lf 8459669873934412) (lf 10985779033828404) (lf 10985779033828404)) (node (lf 24422989) (lf 26348673092) (lf 24422989) (lf 24422989)) (lf 216399))) (node (node (node (lf 9293625259201028) (lf 13424767036446) (lf 9293625259201028) (lf 9293625259201028)) (node (lf 5372023466279846922) (lf 11980288056364) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8036632798268098) (lf 8175849306094600) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 12814822679300140) (lf 6697698719199280) (lf 12814822679300140) (lf 12814822679300140))) (node (node (lf 6581132813) (lf 50415168) (lf 6581132813) (lf 6581132813)) (node (lf 32124526251) (lf 30089966644) (lf 32124526251) (lf 32124526251)) (node (lf 32132931215) (lf 13075519405068) (lf 32132931215) (lf 32132931215)) (node (lf 65393369) (lf 15970864255056) (lf 65393369) (lf 65393369))) (node (node (lf 41758343) (lf 7894512839983120) (lf 41758343) (lf 41758343)) (node (lf 5516420955310408722) (lf 62971962) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 55937685) (lf 12664263700500) (lf 55937685) (lf 55937685)) (lf 203051)) (node (node (lf 30249665169) (lf 7473126079240216) (lf 30249665169) (lf 30249665169)) (node (lf 11052161512006682) (lf 32267886676) (lf 11052161512006682) (lf 11052161512006682)) (node (lf 58983) (lf 6486178557617188) (lf 58983) (lf 58983)) (lf 207763))))) (node (node (node (node (node (lf 5637) (lf 220075) (lf 5637) (lf 5637)) (node (lf 26147) (lf 7895475986406424) (lf 26147) (lf 26147)) (node (lf 8740170285) (lf 33348972656) (lf 8740170285) (lf 8740170285)) (node (lf 118501) (lf 8386134664569892) (lf 118501) (lf 118501))) (node (node (lf 27017945737) (lf 14044987168798) (lf 27017945737) (lf 27017945737)) (node (lf 23399061154) (lf 14041878652972) (lf 23399061154) (lf 23399061154)) (node (lf 101959) (lf 8177086256685064) (lf 101959) (lf 101959)) (node (lf 15195741743) (lf 13492657616944) (lf 15195741743) (lf 15195741743))) (node (node (lf 6581131785) (lf 14595423774792) (lf 6581131785) (lf 6581131785)) (node (lf 32128197295) (lf 16518473613364) (lf 32128197295) (lf 32128197295)) (node (lf 16383207115918) (lf 5991532807596046) (lf 16383207115918) (lf 16383207115918)) (lf 31777345)) (node (node (lf 7656974857) (lf 7895062595801104) (lf 7656974857) (lf 7656974857)) (node (lf 24474633362) (lf 7895069038252096) (lf 24474633362) (lf 24474633362)) (node (lf 61017) (lf 15962810120212) (lf 61017) (lf 61017)) (lf 201009))) (node (node (node (lf 83595) (lf 203119) (lf 83595) (lf 83595)) (node (lf 10347922430116870) (lf 6415534129699870) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 11193036841708590) (lf 7328538151626760) (lf 11193036841708590) (lf 11193036841708590)) (node (lf 61196965) (lf 11704606938150) (lf 61196965) (lf 61196965))) (node (node (lf 9434640309819914) (lf 14179608861742) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 6588484109) (lf 30109909036) (lf 6588484109) (lf 6588484109)) (node (lf 5912387943877872708) (lf 6695219986180108) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 15195757105) (lf 8386548860481586) (lf 15195757105) (lf 15195757105))) (node (node (lf 21647137417) (lf 16521179750484) (lf 21647137417) (lf 21647137417)) (node (lf 8386960926002318) (lf 16522768597044) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 15192072781) (lf 11701398295566) (lf 15192072781) (lf 15192072781)) (lf 201993)) (node (node (lf 29173826201) (lf 33323806736) (lf 29173826201) (lf 29173826201)) (node (lf 8470687271) (lf 8459668263321664) (lf 8470687271) (lf 8470687271)) (node (lf 23374409) (lf 12667242704938) (lf 23374409) (lf 23374409)) (lf 212283))) (node (node (node (lf 39129733) (lf 201089) (lf 39129733) (lf 39129733)) (node (lf 61165221) (lf 24469072926) (lf 61165221) (lf 61165221)) (node (lf 17071673) (lf 11425702497288) (lf 17071673) (lf 17071673)) (node (lf 60657319) (lf 7330466860392490) (lf 60657319) (lf 60657319))) (node (node (lf 6316368399) (lf 13770115551286) (lf 6316368399) (lf 6316368399)) (node (lf 23264315532) (lf 7261198164197422) (lf 23264315532) (lf 23264315532)) (node (lf 8177645701663880) (lf 7329638200133644) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 29663793) (lf 7331430812122168) (lf 29663793) (lf 29663793))) (node (node (lf 47001235) (lf 20438855696) (lf 47001235) (lf 47001235)) (node (lf 5480322201191733264) (lf 8741141899952182) (lf 5480322201191733264) (lf 5480322201191733264)) (node (lf 30253883025) (lf 19087259662) (lf 30253883025) (lf 30253883025)) (lf 205077)) (node (node (lf 10069194215795726) (lf 8737701899557912) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8739122741) (lf 8459669337063496) (lf 8739122741) (lf 8739122741)) (node (lf 65385161) (lf 23932753970) (lf 65385161) (lf 65385161)) (lf 211273))) (node (node (node (lf 52236935) (lf 37783056) (lf 52236935) (lf 52236935)) (node (lf 61174409) (lf 27421874206) (lf 61174409) (lf 61174409)) (node (lf 35395) (lf 8175024672367624) (lf 35395) (lf 35395)) (node (lf 61197001) (lf 7331841249937450) (lf 61197001) (lf 61197001))) (node (node (lf 27824823947) (lf 83514) (lf 27824823947) (lf 27824823947)) (node (lf 8468059663) (lf 28499814446) (lf 8468059663) (lf 8468059663)) (node (lf 53840012) (lf 7330462833860620) (lf 53840012) (lf 53840012)) (node (lf 31780407) (lf 31166877756) (lf 31780407) (lf 31780407))) (node (node (lf 14588969297028) (lf 19342583824) (lf 14588969297028) (lf 14588969297028)) (node (lf 32392960657) (lf 16520084232250) (lf 32392960657) (lf 32392960657)) (node (lf 8459670569717904) (lf 6204151675507732) (lf 8459670569717904) (lf 8459670569717904)) (lf 204069)) (node (node (lf 30241275545) (lf 7190826466705432) (lf 30241275545) (lf 30241275545)) (node (lf 65368759) (lf 33339535436) (lf 65368759) (lf 65368759)) (node (lf 25475665) (lf 6274522567693348) (lf 25475665) (lf 25475665)) (lf 212309)))) (node (node (node (node (lf 34311) (lf 209251) (lf 34311) (lf 34311)) (node (lf 91811) (lf 7895888303269912) (lf 91811) (lf 91811)) (node (lf 21723960600620) (lf 5990982246471688) (lf 21723960600620) (lf 21723960600620)) (node (lf 118435) (lf 13078728570916) (lf 118435) (lf 118435))) (node (node (lf 71179) (lf 17068644167710) (lf 71179) (lf 71179)) (node (lf 88621) (lf 24472742956) (lf 88621) (lf 88621)) (node (lf 52792967) (lf 5780013988191244) (lf 52792967) (lf 52792967)) (node (lf 32409243311) (lf 16378886649904) (lf 32409243311) (lf 32409243311))) (node (node (lf 9575649051678728) (lf 52512328) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 32123999911) (lf 15420031537204) (lf 32123999911) (lf 32123999911)) (node (lf 13040393805) (lf 21512091662) (lf 13040393805) (lf 13040393805)) (lf 197891)) (node (node (lf 5047131659050690568) (lf 8458287431325712) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8201201189) (lf 7895343916161088) (lf 8201201189) (lf 8201201189)) (node (lf 36375) (lf 11704364717092) (lf 36375) (lf 36375)) (lf 208177))) (node (node (node (lf 6836920372497540) (lf 203659) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 5299825684776764422) (lf 8456227726056478) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 25683648159) (lf 12253577372680) (lf 25683648159) (lf 25683648159)) (node (lf 118375) (lf 7330466323521574) (lf 118375) (lf 118375))) (node (node (lf 45423243) (lf 45696558) (lf 45423243) (lf 45423243)) (node (lf 14642600461) (lf 13217510221870) (lf 14642600461) (lf 14642600461)) (node (lf 28104298181) (lf 12116139466764) (lf 28104298181) (lf 28104298181)) (node (lf 29679185) (lf 15966836652082) (lf 29679185) (lf 29679185))) (node (node (lf 28093784717) (lf 16522790363232) (lf 28093784717) (lf 28093784717)) (node (lf 6589012497) (lf 65073204) (lf 6589012497) (lf 6589012497)) (node (lf 13040390673) (lf 7330463102296078) (lf 13040390673) (lf 13040390673)) (lf 199949)) (node (node (lf 7612489329617032) (lf 7258858749180952) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 24878343847) (lf 33336389696) (lf 24878343847) (lf 24878343847)) (node (lf 31769177) (lf 15965777612842) (lf 31769177) (lf 31769177)) (lf 203071))) (node (node (node (lf 43326085) (lf 19341002256) (lf 43326085) (lf 43326085)) (node (lf 48582281) (lf 7190827272011806) (lf 48582281) (lf 48582281)) (node (lf 17070641) (lf 6696731277808648) (lf 17070641) (lf 17070641)) (node (lf 12674635349150820) (lf 12254912209962) (lf 12674635349150820) (lf 12674635349150820))) (node (node (lf 4865508142411944966) (lf 47793718) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 8468586027) (lf 7895066622332974) (lf 8468586027) (lf 8468586027)) (node (lf 14651005509) (lf 8385306809617420) (lf 14651005509) (lf 14651005509)) (node (lf 32407659185) (lf 13494536666172) (lf 32407659185) (lf 32407659185))) (node (node (lf 11415071251) (lf 21244165136) (lf 11415071251) (lf 11415071251)) (node (lf 25950510765) (lf 14044563013690) (lf 25950510765) (lf 25950510765)) (node (lf 28105347729) (lf 11703824700436) (lf 28105347729) (lf 28105347729)) (lf 217369)) (node (node (lf 5155429569463331854) (lf 14039194298392) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 16257413687) (lf 33338486856) (lf 16257413687) (lf 16257413687)) (node (lf 47691) (lf 25543343164) (lf 47691) (lf 47691)) (lf 211277))) (node (node (node (lf 6977933276680327) (lf 16518886776856) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 15967658264712) (lf 28495620126) (lf 15967658264712) (lf 15967658264712)) (node (lf 11428729413) (lf 13487288907784) (lf 11428729413) (lf 11428729413)) (node (lf 65393353) (lf 14316496527402) (lf 65393353) (lf 65393353))) (node (node (lf 6132957785691270) (lf 14044996081728) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 14914706983) (lf 32257925166) (lf 14914706983) (lf 14914706983)) (node (lf 14919441935) (lf 12663202541580) (lf 14919441935) (lf 14919441935)) (node (lf 33350864054) (lf 8176268870715454) (lf 33350864054) (lf 33350864054))) (node (node (lf 14433815) (lf 37775376) (lf 14433815) (lf 14433815)) (node (lf 32397157009) (lf 16521157978170) (lf 32397157009) (lf 32397157009)) (node (lf 12504566293) (lf 6486038971179028) (lf 12504566293) (lf 12504566293)) (lf 200999)) (node (node (lf 42283665) (lf 8457463871340568) (lf 42283665) (lf 42283665)) (node (lf 33470902937) (lf 8742244632813646) (lf 33470902937) (lf 33470902937)) (node (lf 30255718560) (lf 6907841270010916) (lf 30255718560) (lf 30255718560)) (lf 213335)))) (node (node (node (node (lf 75397) (lf 207209) (lf 75397) (lf 75397)) (node (lf 10280714512909316) (lf 8459662894612504) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 8740697631) (lf 7327988395808776) (lf 8740697631) (lf 8740697631)) (node (lf 28627557) (lf 22040049700) (lf 28627557) (lf 28627557))) (node (node (lf 37558923) (lf 14041901471788) (lf 37558923) (lf 37558923)) (node (lf 14642600491) (lf 26888671276) (lf 14642600491) (lf 14642600491)) (node (lf 102985) (lf 6483701435210764) (lf 102985) (lf 102985)) (node (lf 32275025070) (lf 8177091625394224) (lf 32275025070) (lf 32275025070))) (node (node (lf 9575653213214728) (lf 15420594372684) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 25681546895) (lf 15420568410164) (lf 25681546895) (lf 25681546895)) (node (lf 15187877449) (lf 11289068849166) (lf 15187877449) (lf 15187877449)) (lf 201987)) (node (node (lf 20574972553) (lf 8739899849088016) (lf 20574972553) (lf 20574972553)) (node (lf 8202250773) (lf 7473268886903872) (lf 8202250773) (lf 8202250773)) (node (lf 126681) (lf 22053705764) (lf 126681) (lf 126681)) (lf 212277))) (node (node (node (lf 9703941) (lf 215971) (lf 9703941) (lf 9703941)) (node (lf 60649127) (lf 21221632030) (lf 60649127) (lf 60649127)) (node (lf 25819962526) (lf 14315161690120) (lf 25819962526) (lf 25819962526)) (node (lf 62771943) (lf 14315952306214) (lf 62771943) (lf 62771943))) (node (node (lf 53813901) (lf 30107549748) (lf 53813901) (lf 53813901)) (node (lf 14645746189) (lf 45639726) (lf 14645746189) (lf 14645746189)) (node (lf 28104297097) (lf 15964430192652) (lf 28104297097) (lf 28104297097)) (node (lf 15195230801) (lf 8175854943239218) (lf 15195230801) (lf 15195230801))) (node (node (lf 28097987217) (lf 17074693664880) (lf 28097987217) (lf 28097987217)) (node (lf 15179472401) (lf 47739958) (lf 15179472401) (lf 15179472401)) (node (lf 28105874121) (lf 12251154113550) (lf 28105874121) (lf 28105874121)) (lf 197903)) (node (node (lf 42281613) (lf 21246262296) (lf 42281613) (lf 42281613)) (node (lf 33201943223) (lf 27432884296) (lf 33201943223) (lf 33201943223)) (node (lf 31765017) (lf 23664293936) (lf 31765017) (lf 31765017)) (lf 217409))) (node (node (node (lf 51726981) (lf 26210235408) (lf 51726981) (lf 51726981)) (node (lf 46484105) (lf 8457464676646942) (lf 46484105) (lf 46484105)) (node (lf 25954185889) (lf 11700592989192) (lf 25954185889) (lf 25954185889)) (node (lf 12674635349149768) (lf 13079533877290) (lf 12674635349149768) (lf 12674635349149768))) (node (node (lf 23526186635) (lf 27691621434) (lf 23526186635) (lf 23526186635)) (node (lf 6589009423) (lf 7895341500241966) (lf 6589009423) (lf 6589009423)) (node (lf 5984586550283113540) (lf 11701117277196) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 32408969392) (lf 16380765699132) (lf 32408969392) (lf 32408969392))) (node (node (lf 9714463336047620) (lf 23123220496) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 63267503) (lf 16518473613370) (lf 63267503) (lf 63267503)) (node (lf 32405562057) (lf 5992633124538388) (lf 32405562057) (lf 32405562057)) (lf 213279)) (node (node (lf 21516594318) (lf 39872536) (lf 21516594318) (lf 21516594318)) (node (lf 16255314457) (lf 27702369356) (lf 16255314457) (lf 16255314457)) (node (lf 12180264743113754) (lf 41998396) (lf 12180264743113754) (lf 12180264743113754)) (lf 210255))) (node (node (node (lf 9293624183622660) (lf 21918935070) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 7931189803) (lf 8742238190362654) (lf 7931189803) (lf 7931189803)) (node (lf 28642218693) (lf 16373517940744) (lf 28642218693) (lf 28642218693)) (node (lf 29152811) (lf 12255704933424) (lf 29152811) (lf 29152811))) (node (node (lf 7259959083474566) (lf 16518487007296) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 23802500775) (lf 13768341875764) (lf 23802500775) (lf 23802500775)) (node (lf 6020685853485730830) (lf 15961736378380) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 13237654827085880) (lf 16380765722686) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 48050839) (lf 7050087903559696) (lf 48050839) (lf 48050839)) (node (lf 5514450355327091730) (lf 17072526508090) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 11968745254193172) (lf 12251946837012) (lf 11968745254193172) (lf 11968745254193172)) (lf 208167)) (node (node (lf 59064977) (lf 7895063669542936) (lf 59064977) (lf 59064977)) (node (lf 8471737899) (lf 8741145926484052) (lf 8471737899) (lf 8471737899)) (node (lf 52837) (lf 12116655366180) (lf 52837) (lf 52837)) (lf 221527)))) (node (node (node (node (lf 75399) (lf 203117) (lf 75399) (lf 75399)) (node (lf 60119717) (lf 32252157976) (lf 60119717) (lf 60119717)) (node (lf 8471211567) (lf 6694807132445704) (lf 8471211567) (lf 8471211567)) (node (lf 28625445) (lf 13491057494052) (lf 28625445) (lf 28625445))) (node (node (lf 10346570253) (lf 51206188) (lf 10346570253) (lf 10346570253)) (node (lf 8199099917) (lf 7895890987624492) (lf 8199099917) (lf 8199099917)) (node (lf 14114132549) (lf 8383657542163468) (lf 14114132549) (lf 14114132549)) (node (lf 123505) (lf 8389847126954032) (lf 123505) (lf 123505))) (node (node (lf 28089589389) (lf 53577292) (lf 28089589389) (lf 28089589389)) (node (lf 6697148857535630) (lf 17070110579764) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 15187877393) (lf 6485625849009166) (lf 15187877393) (lf 15187877393)) (lf 220075)) (node (node (lf 24872563349) (lf 8459661820870672) (lf 24872563349) (lf 24872563349)) (node (lf 10840642020722708) (lf 27699223616) (lf 10840642020722708) (lf 10840642020722708)) (node (lf 126615) (lf 22322116646) (lf 126615) (lf 126615)) (lf 220471))) (node (node (node (lf 9710085) (lf 199555) (lf 9710085) (lf 9710085)) (node (lf 8104935922943110) (lf 6767927609027614) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8740698681) (lf 11288263542792) (lf 8740698681) (lf 8740698681)) (node (lf 64872167) (lf 14315959656486) (lf 64872167) (lf 64872167))) (node (node (lf 7189451020506244) (lf 83508) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 23801973389) (lf 13217510224942) (lf 23801973389) (lf 23801973389)) (node (lf 8177645701663940) (lf 6485213263710220) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 15195218481) (lf 14318368225336) (lf 15195218481) (lf 15195218481))) (node (node (lf 75283) (lf 65111672) (lf 75283) (lf 75283)) (node (lf 15183667729) (lf 27428165686) (lf 15183667729) (lf 15183667729)) (node (lf 30253883081) (lf 13075775780878) (lf 30253883081) (lf 30253883081)) (lf 215313)) (node (node (lf 82060) (lf 11977603701784) (lf 82060) (lf 82060)) (node (lf 8668436978558102) (lf 7895894745720904) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 56994457) (lf 23664318512) (lf 56994457) (lf 56994457)) (lf 200005))) (node (node (node (lf 10231303) (lf 15419373043728) (lf 10231303) (lf 10231303)) (node (lf 61164169) (lf 8458014432464926) (lf 61164169) (lf 61164169)) (node (lf 25953923248) (lf 7330462296989704) (lf 25953923248) (lf 25953923248)) (node (lf 65393383) (lf 22845356074) (lf 65393383) (lf 65393383))) (node (node (lf 23529857679) (lf 32255041594) (lf 23529857679) (lf 23529857679)) (node (lf 14911036943) (lf 8458428896812078) (lf 14911036943) (lf 14911036943)) (node (lf 28105345677) (lf 11701129860108) (lf 28105345677) (lf 28105345677)) (node (lf 127701) (lf 16381571008572) (lf 127701) (lf 127701))) (node (node (lf 55913107) (lf 7189588442373136) (lf 55913107) (lf 55913107)) (node (lf 50684589) (lf 15420031537210) (lf 50684589) (lf 50684589)) (node (lf 8459670569720008) (lf 6696320571557908) (lf 8459670569720008) (lf 8459670569720008)) (lf 220447)) (node (node (lf 42286745) (lf 8738251655375896) (lf 42286745) (lf 42286745)) (node (lf 50688695) (lf 8741144852742220) (lf 50688695) (lf 50688695)) (node (lf 49759) (lf 31180511336) (lf 49759) (lf 49759)) (lf 218447))) (node (node (node (lf 20573393543) (lf 26213905438) (lf 20573393543) (lf 20573393543)) (node (lf 5372024290913567754) (lf 7189592200469548) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 7473132551373956) (lf 8386955540200456) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 6561189211801688108) (lf 7331017421516848) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 10876100109) (lf 51216448) (lf 10876100109) (lf 10876100109)) (node (lf 25682075303) (lf 32241644596) (lf 25682075303) (lf 25682075303)) (node (lf 32132402831) (lf 14312469995532) (lf 32132402831) (lf 32132402831)) (node (lf 65393337) (lf 8389851421921360) (lf 65393337) (lf 65393337))) (node (node (lf 48053911) (lf 8457462797598736) (lf 48053911) (lf 48053911)) (node (lf 24474633362) (lf 65073210) (lf 24474633362) (lf 24474633362)) (node (lf 29046966420) (lf 7331013663420436) (lf 29046966420) (lf 29046966420)) (lf 207147)) (node (node (lf 7894515137982608) (lf 7895338547451928) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 11052161375425562) (lf 33341632596) (lf 11052161375425562) (lf 11052161375425562)) (node (lf 52803) (lf 12254094320676) (lf 52803) (lf 52803)) (lf 211297))))) (node (node (node (node (node (lf 9733) (lf 221537) (lf 9733) (lf 9733)) (node (lf 84643) (lf 8458425944022040) (lf 84643) (lf 84643)) (node (lf 11122667829094444) (lf 12255710962736) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 117443) (lf 12666411184164) (lf 117443) (lf 117443))) (node (node (lf 52765321) (lf 14594742986782) (lf 52765321) (lf 52765321)) (node (lf 11980319310986) (lf 16515789252652) (lf 11980319310986) (lf 11980319310986)) (node (lf 20746823) (lf 14311933124616) (lf 20746823) (lf 20746823)) (node (lf 12885191691914286) (lf 14317294483504) (lf 12885191691914286) (lf 12885191691914286))) (node (node (lf 10876099081) (lf 15420057501768) (lf 10876099081) (lf 10876099081)) (node (lf 32124526223) (lf 17068231524404) (lf 32124526223) (lf 32124526223)) (node (lf 31998184590) (lf 6202639041701902) (lf 31998184590) (lf 31998184590)) (lf 31769153)) (node (node (lf 9855475836790792) (lf 8458012553416720) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 8202250803) (lf 8458018995867712) (lf 8202250803) (lf 8202250803)) (node (lf 45591) (lf 19892566036) (lf 45591) (lf 45591)) (lf 203057))) (node (node (node (lf 99979) (lf 205711) (lf 99979) (lf 99979)) (node (lf 10351222040579618) (lf 11978410581022) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 25954184879) (lf 11291504691208) (lf 25954184879) (lf 25954184879)) (node (lf 117445) (lf 6696735304340518) (lf 117445) (lf 117445))) (node (node (lf 9434640309031940) (lf 14591925725230) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 14642600485) (lf 32257400876) (lf 14642600485) (lf 14642600485)) (node (lf 5911824443228325896) (lf 11291505739788) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 29679209) (lf 13080607619122) (lf 29679209) (lf 29679209))) (node (node (lf 23794621065) (lf 17070935568468) (lf 23794621065) (lf 23794621065)) (node (lf 8386960790473870) (lf 58769460) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 13040392721) (lf 6486038165872654) (lf 13040392721) (lf 13040392721)) (lf 206089)) (node (node (lf 6484940155332744) (lf 6132958833949720) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 8470160935) (lf 30115151936) (lf 8470160935) (lf 8470160935)) (node (lf 31765077) (lf 22858987562) (lf 31765077) (lf 31765077)) (lf 198973))) (node (node (node (lf 43324037) (lf 205185) (lf 43324037) (lf 43324037)) (node (lf 48587431) (lf 13215362741278) (lf 48587431) (lf 48587431)) (node (lf 17071665) (lf 7329775102217224) (lf 17071665) (lf 17071665)) (node (lf 8671741968485542) (lf 12117473255466) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 10611335695) (lf 15419383005238) (lf 10611335695) (lf 10611335695)) (node (lf 23667755148) (lf 8457466824130606) (lf 23667755148) (lf 23667755148)) (node (lf 8177645701662856) (lf 8174063136557068) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 32409244369) (lf 8177092699136056) (lf 32409244369) (lf 32409244369))) (node (node (lf 23930153107) (lf 6766276462525456) (lf 23930153107) (lf 23930153107)) (node (lf 10703754299202576) (lf 30112530486) (lf 10703754299202576) (lf 10703754299202576)) (node (lf 32401366673) (lf 16374323247118) (lf 32401366673) (lf 32401366673)) (lf 211225)) (node (node (lf 10069198377858070) (lf 23393754136) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 7664855577) (lf 8741144315871304) (lf 7664855577) (lf 7664855577)) (node (lf 56988313) (lf 24738035768) (lf 56988313) (lf 56988313)) (lf 213321))) (node (node (node (lf 39657095) (lf 51191824) (lf 39657095) (lf 39657095)) (node (lf 12668049639560) (lf 27690310686) (lf 12668049639560) (lf 12668049639560)) (node (lf 101059) (lf 12662653087752) (lf 101059) (lf 101059)) (node (lf 33483510473) (lf 8176266186360874) (lf 33483510473) (lf 33483510473))) (node (node (lf 23529856647) (lf 34362) (lf 23529856647) (lf 23529856647)) (node (lf 14914706987) (lf 8459665847402542) (lf 14914706987) (lf 14914706987)) (node (lf 27971127436) (lf 12113446723596) (lf 27971127436) (lf 27971127436)) (node (lf 65400551) (lf 16386402865212) (lf 65400551) (lf 65400551))) (node (node (lf 77335) (lf 15412515334160) (lf 77335) (lf 77335)) (node (lf 50684561) (lf 53516346) (lf 50684561) (lf 50684561)) (node (lf 8459670569193616) (lf 11702191019028) (lf 8459670569193616) (lf 8459670569193616)) (lf 207141)) (node (node (lf 25946308241) (lf 7261195211407384) (lf 25946308241) (lf 25946308241)) (node (lf 33468804761) (lf 8740320487450702) (lf 33468804761) (lf 33468804761)) (node (lf 12391577405141072) (lf 6485628801799204) (lf 12391577405141072) (lf 12391577405141072)) (lf 217429)))) (node (node (node (node (lf 4650039322884967428) (lf 199017) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 84517) (lf 8458838260885528) (lf 84517) (lf 84517)) (node (lf 97855) (lf 6202088480577544) (lf 97855) (lf 97855)) (node (lf 100003) (lf 13491047004196) (lf 100003) (lf 100003))) (node (node (lf 3938827) (lf 42810398) (lf 3938827) (lf 3938827)) (node (lf 6588487205) (lf 15416273433644) (lf 6588487205) (lf 6588487205)) (node (lf 60661447) (lf 5850382732893196) (lf 60661447) (lf 60661447)) (node (lf 32409231023) (lf 6909217270168624) (lf 32409231023) (lf 32409231023))) (node (node (lf 4902734445166467080) (lf 52528712) (lf 4902734445166467080) (lf 4902734445166467080)) (node (lf 25681548943) (lf 16519547359284) (lf 25681548943) (lf 25681548943)) (node (lf 15187877453) (lf 14315163262990) (lf 15187877453) (lf 15187877453)) (lf 199555)) (node (node (lf 9857679021583368) (lf 8739762410133520) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 8201201173) (lf 8458293873776704) (lf 8201201173) (lf 8201201173)) (node (lf 60951) (lf 12116681580580) (lf 60951) (lf 60951)) (lf 197939))) (node (node (node (lf 68101) (lf 211321) (lf 68101) (lf 68101)) (node (lf 48062119) (lf 8737702704864286) (lf 48062119) (lf 48062119)) (node (lf 13219822918814) (lf 12665894236168) (lf 13219822918814) (lf 13219822918814)) (node (lf 29151847) (lf 12666679619622) (lf 29151847) (lf 29151847))) (node (node (lf 53811851) (lf 51207214) (lf 53811851) (lf 53811851)) (node (lf 8199096845) (lf 13767268132910) (lf 8199096845) (lf 8199096845)) (node (lf 27030030985) (lf 12665895284748) (lf 27030030985) (lf 27030030985)) (node (lf 29679153) (lf 23919097906) (lf 29679153) (lf 29679153))) (node (node (lf 28097979021) (lf 17072546181216) (lf 28097979021) (lf 28097979021)) (node (lf 15179472429) (lf 13218583966774) (lf 15179472429) (lf 15179472429)) (node (lf 15187874321) (lf 6486175604827150) (lf 15187874321) (lf 15187874321)) (lf 203021)) (node (node (lf 7612490269928584) (lf 7892177451498520) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 24878343831) (lf 7262026287585352) (lf 24878343831) (lf 24878343831)) (node (lf 25473561) (lf 22859012138) (lf 25473561) (lf 25473561)) (lf 209815))) (node (node (node (lf 51714693) (lf 26210232336) (lf 51714693) (lf 51714693)) (node (lf 61174439) (lf 7261196016713758) (lf 61174439) (lf 61174439)) (node (lf 17068593) (lf 6907837511914504) (lf 17068593) (lf 17068593)) (node (lf 12674084653025352) (lf 12667216490538) (lf 12674084653025352) (lf 12674084653025352))) (node (node (lf 4866635141830415366) (lf 51211318) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 6589011471) (lf 8458016579948590) (lf 6589011471) (lf 6589011471)) (node (lf 10891856397) (lf 6204150601765900) (lf 10891856397) (lf 10891856397)) (node (lf 32408981712) (lf 14319173532732) (lf 32408981712) (lf 32408981712))) (node (node (lf 11422411283) (lf 11839091005456) (lf 11422411283) (lf 11422411283)) (node (lf 32392961709) (lf 14182002491450) (lf 32392961709) (lf 32392961709)) (node (lf 32405562061) (lf 12116141563924) (lf 32405562061) (lf 32405562061)) (lf 218393)) (node (node (lf 25677872791) (lf 14588952209432) (lf 25677872791) (lf 25677872791)) (node (lf 16255315481) (lf 7895482965728332) (lf 16255315481) (lf 16255315481)) (node (lf 47643) (lf 26348652604) (lf 47643) (lf 47643)) (lf 212301))) (node (node (node (lf 70153) (lf 17068642594840) (lf 70153) (lf 70153)) (node (lf 15967660887176) (lf 8459663699918878) (lf 15967660887176) (lf 15967660887176)) (node (lf 5840188786643076100) (lf 14311925774344) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 8742248285587656) (lf 15965763981354) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 7258857692533894) (lf 14594751899712) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 14910508559) (lf 33331671086) (lf 14910508559) (lf 14910508559)) (node (lf 6020685853485732934) (lf 13075507345420) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 127609) (lf 8177093504442430) (lf 127609) (lf 127609))) (node (node (lf 40185491) (lf 24465402896) (lf 40185491) (lf 40185491)) (node (lf 8457467243092112) (lf 17070915889210) (lf 8457467243092112) (lf 8457467243092112)) (node (lf 11969020535546948) (lf 12114507882516) (lf 11969020535546948) (lf 11969020535546948)) (lf 202023)) (node (node (lf 50676377) (lf 8738938850148376) (lf 50676377) (lf 50676377)) (node (lf 65368729) (lf 32266313806) (lf 65368729) (lf 65368729)) (node (lf 59093152) (lf 7330053738222628) (lf 59093152) (lf 59093152)) (lf 214359)))) (node (node (node (node (lf 83589) (lf 209257) (lf 83589) (lf 83589)) (node (lf 10280715586651140) (lf 8741137873420312) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 8740695599) (lf 5991119685426184) (lf 8740695599) (lf 8740695599)) (node (lf 27576901) (lf 16377276037156) (lf 27576901) (lf 27576901))) (node (node (lf 44898955) (lf 16515802652716) (lf 44898955) (lf 44898955)) (node (lf 8199099941) (lf 8458291189422124) (lf 8199099941) (lf 8199099941)) (node (lf 14112034373) (lf 9776971914252) (lf 14112034373) (lf 14112034373)) (node (lf 16524812852398) (lf 14317301833776) (lf 16524812852398) (lf 16524812852398))) (node (node (lf 19499129481) (lf 16520106008652) (lf 19499129481) (lf 19499129481)) (node (lf 32128196263) (lf 16520084232244) (lf 32128196263) (lf 32128196263)) (node (lf 10892382737) (lf 11289081432078) (lf 10892382737) (lf 10892382737)) (lf 203659)) (node (node (lf 24870465173) (lf 27686640656) (lf 24870465173) (lf 24870465173)) (node (lf 7664323093) (lf 7895481355115584) (lf 7664323093) (lf 7664323093)) (node (lf 111255) (lf 11704633152550) (lf 111255) (lf 111255)) (lf 210231))) (node (node (node (lf 18092549) (lf 217465) (lf 18092549) (lf 18092549)) (node (lf 60640903) (lf 17063668115486) (lf 60640903) (lf 60640903)) (node (lf 13219822918814) (lf 21510543368) (lf 13219822918814) (lf 13219822918814)) (node (lf 64869095) (lf 15965226039334) (lf 64869095) (lf 64869095))) (node (node (lf 45423237) (lf 30115938356) (lf 45423237) (lf 45423237)) (node (lf 23801976485) (lf 12530313882670) (lf 23801976485) (lf 23801976485)) (node (lf 29178038921) (lf 21511591948) (lf 29178038921) (lf 29178038921)) (node (lf 15195230769) (lf 13080619678770) (lf 15195230769) (lf 15195230769))) (node (node (lf 6203464102779016) (lf 62998128) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 8737020433) (lf 8738942876680246) (lf 8737020433) (lf 8737020433)) (node (lf 30253883085) (lf 12663458394126) (lf 30253883085) (lf 30253883085)) (lf 206095)) (node (node (lf 42018956) (lf 7470927055968280) (lf 42018956) (lf 42018956)) (node (lf 25683650215) (lf 7895482428857416) (lf 25683650215) (lf 25683650215)) (node (lf 59093717) (lf 13080364874800) (lf 59093717) (lf 59093717)) (lf 219457))) (node (node (node (lf 69127) (lf 13426105548816) (lf 69127) (lf 69127)) (node (lf 61170341) (lf 8738939655454750) (lf 61170341) (lf 61170341)) (node (lf 25954181793) (lf 8385581150655496) (lf 25954181793) (lf 25954181793)) (node (lf 33483510503) (lf 13491852310570) (lf 33483510503) (lf 33483510503))) (node (node (lf 27821153931) (lf 28505319482) (lf 27821153931) (lf 27821153931)) (node (lf 14911036967) (lf 8458291457857582) (lf 14911036967) (lf 14911036967)) (node (lf 5984022775292528652) (lf 6696731814679564) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 16593398636720) (lf 14319978842172) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 9716666117399556) (lf 11976529959952) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 25950510737) (lf 17068231524410) (lf 25950510737) (lf 25950510737)) (node (lf 30253879953) (lf 6274108103346196) (lf 30253879953) (lf 30253879953)) (lf 215327)) (node (node (lf 25543392918) (lf 6767926803721240) (lf 25543392918) (lf 25543392918)) (node (lf 16257413657) (lf 7895895282591820) (lf 16257413657) (lf 16257413657)) (node (lf 25475669) (lf 31985818684) (lf 25475669) (lf 25475669)) (lf 213327))) (node (node (node (lf 9293625257364484) (lf 26213902366) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 5370334616419582986) (lf 32253730846) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 30789702341) (lf 6909211901459464) (lf 30789702341) (lf 30789702341)) (node (lf 15195216429) (lf 6697286402335792) (lf 15195216429) (lf 15195216429))) (node (node (lf 74257) (lf 16518897262656) (lf 74257) (lf 74257)) (node (lf 25682075307) (lf 17066889342004) (lf 25682075307) (lf 25682075307)) (node (lf 32132931271) (lf 18818824204) (lf 32132931271) (lf 32132931271)) (node (lf 65400553) (lf 14319986188356) (lf 65400553) (lf 65400553))) (node (node (lf 41758355) (lf 7190825392963600) (lf 41758355) (lf 41758355)) (node (lf 5516420680164066322) (lf 58769466) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 56994501) (lf 6697282644239380) (lf 56994501) (lf 56994501)) (lf 197931)) (node (node (lf 59081377) (lf 26883428376) (lf 59081377) (lf 59081377)) (node (lf 8202774059) (lf 30120394836) (lf 8202774059) (lf 8202774059)) (node (lf 54885) (lf 7330466055086116) (lf 54885) (lf 54885)) (lf 210267)))) (node (node (node (node (lf 83591) (lf 209261) (lf 83591) (lf 83591)) (node (lf 60115589) (lf 33325903896) (lf 60115589) (lf 60115589)) (node (lf 8471211551) (lf 7328125834763272) (lf 8471211551) (lf 8471211551)) (node (lf 26511909) (lf 14315691221028) (lf 26511909) (lf 26511909))) (node (node (lf 9432437527680004) (lf 13426113413166) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 14645746219) (lf 28499290156) (lf 14645746219) (lf 14645746219)) (node (lf 10890807817) (lf 11015017211916) (lf 10890807817) (lf 10890807817)) (node (lf 15195757161) (lf 16378886674480) (lf 15195757161) (lf 15195757161))) (node (node (lf 21647138441) (lf 54085198) (lf 21647138441) (lf 21647138441)) (node (lf 8386960926004390) (lf 54041652) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 13040392777) (lf 11701385712654) (lf 13040392777) (lf 13040392777)) (lf 222127)) (node (node (lf 24870464137) (lf 30102568976) (lf 24870464137) (lf 24870464137)) (node (lf 93751) (lf 7895893671979072) (lf 93751) (lf 93751)) (node (lf 33074285718) (lf 22322141222) (lf 33074285718) (lf 33074285718)) (lf 198969))) (node (node (node (lf 18098693) (lf 201607) (lf 18098693) (lf 18098693)) (node (lf 46485157) (lf 7893827524258846) (lf 46485157) (lf 46485157)) (node (lf 8740698673) (lf 6907425195051016) (lf 8740698673) (lf 8740698673)) (node (lf 62770887) (lf 6274935689863210) (lf 62770887) (lf 62770887))) (node (node (lf 73231) (lf 99892) (lf 73231) (lf 73231)) (node (lf 12117892221068) (lf 15416541869102) (lf 12117892221068) (lf 12117892221068)) (node (lf 7614145052117128) (lf 11288800413708) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 29676113) (lf 15967641958456) (lf 29676113) (lf 29676113))) (node (node (lf 13380115) (lf 7188076613873680) (lf 13380115) (lf 13380115)) (node (lf 10700453750265872) (lf 27696602166) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 32401366729) (lf 13488094214158) (lf 32401366729) (lf 32401366729)) (lf 216337)) (node (node (lf 75916) (lf 6415533324393496) (lf 75916) (lf 75916)) (node (lf 8668024526163094) (lf 8458844703336520) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 59093705) (lf 12668316446770) (lf 59093705) (lf 59093705)) (lf 202053))) (node (node (node (lf 37556871) (lf 16518884679696) (lf 37556871) (lf 37556871)) (node (lf 48587401) (lf 26885001246) (lf 48587401) (lf 48587401)) (node (lf 25953923232) (lf 12112909852680) (lf 25953923232) (lf 25953923232)) (node (lf 61198025) (lf 16378081343530) (lf 61198025) (lf 61198025))) (node (node (lf 27824824975) (lf 32241649210) (lf 27824824975) (lf 27824824975)) (node (lf 8468059687) (lf 8739903875619886) (lf 8468059687) (lf 8468059687)) (node (lf 54631108) (lf 6274931663331340) (lf 54631108) (lf 54631108)) (node (lf 117461) (lf 15970863194172) (lf 117461) (lf 117461))) (node (node (lf 40184453) (lf 8456225847008272) (lf 40184453) (lf 40184453)) (node (lf 46488209) (lf 16519547359290) (lf 46488209) (lf 46488209)) (node (lf 7895689420968080) (lf 7329639273875476) (lf 7895689420968080) (lf 7895689420968080)) (lf 198949)) (node (node (lf 42286737) (lf 24467500056) (lf 42286737) (lf 42286737)) (node (lf 25952611993) (lf 30118297676) (lf 25952611993) (lf 25952611993)) (node (lf 48719) (lf 5992772710976548) (lf 48719) (lf 48719)) (lf 221519))) (node (node (node (lf 40178311) (lf 13216058474526) (lf 40178311) (lf 40178311)) (node (lf 5372024291182003210) (lf 23398997036) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 8036082504795268) (lf 7331836686534664) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 12814822679287852) (lf 8175442357940272) (lf 12814822679287852) (lf 12814822679287852))) (node (node (lf 6581132809) (lf 14045667956808) (lf 6581132809) (lf 6581132809)) (node (lf 23802498703) (lf 33317483572) (lf 23802498703) (lf 23802498703)) (node (lf 31998451398) (lf 15961737449484) (lf 31998451398) (lf 31998451398)) (node (lf 65385145) (lf 16383181641808) (lf 65385145) (lf 65385145))) (node (node (lf 48049799) (lf 25807585296) (lf 48049799) (lf 48049799)) (node (lf 47802018) (lf 7191381591232576) (lf 47802018) (lf 47802018)) (node (lf 45651) (lf 13076581087252) (lf 45651) (lf 45651)) (lf 208171)) (node (node (lf 18979) (lf 8458288505067544) (lf 18979) (lf 18979)) (node (lf 8740173365) (lf 8742247048732768) (lf 8740173365) (lf 8740173365)) (node (lf 58987) (lf 6697284791723044) (lf 58987) (lf 58987)) (lf 213345))))) (node (node (node (node (node (lf 5639) (lf 200035) (lf 5639) (lf 5639)) (node (lf 85667) (lf 8739900922829848) (lf 85667) (lf 85667)) (node (lf 11122667829094444) (lf 5005819820644360) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 117411) (lf 12666423767076) (lf 117411) (lf 117411))) (node (node (lf 52769417) (lf 15419376713758) (lf 52769417) (lf 52769417)) (node (lf 23130358922) (lf 45115436) (lf 23130358922) (lf 23130358922)) (node (lf 54366919) (lf 8388192490790920) (lf 54366919) (lf 54366919)) (node (lf 6597218146260130862) (lf 15966568216624) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 10884489741) (lf 16519569137736) (lf 10884489741) (lf 10884489741)) (node (lf 25681548967) (lf 50364468) (lf 25681548967) (lf 25681548967)) (node (lf 107089) (lf 10189557213198) (lf 107089) (lf 107089)) (lf 29672001)) (node (node (lf 9857674860046344) (lf 26881331216) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 7664330277) (lf 26893914176) (lf 7664330277) (lf 7664330277)) (node (lf 42567) (lf 16375128553492) (lf 42567) (lf 42567)) (lf 204081))) (node (node (node (lf 83603) (lf 209263) (lf 83603) (lf 83603)) (node (lf 10351220965000198) (lf 6767377853209630) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 25954184863) (lf 11703821554696) (lf 25954184863) (lf 25954184863)) (node (lf 117413) (lf 6486041387098150) (lf 117413) (lf 117413))) (node (node (lf 9434640309819908) (lf 16516071088174) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 8200149517) (lf 33331146796) (lf 8200149517) (lf 8200149517)) (node (lf 5912387943877872648) (lf 11428944694284) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 15195755089) (lf 13492926052402) (lf 15195755089) (lf 15195755089))) (node (node (lf 28089588361) (lf 55658068) (lf 28089588361) (lf 28089588361)) (node (lf 90673) (lf 17074673999924) (lf 90673) (lf 90673)) (node (lf 15187876369) (lf 12113702576142) (lf 15187876369) (lf 15187876369)) (lf 208137)) (node (node (lf 7610840062175368) (lf 10878092065816) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 5588619561984091158) (lf 8742242753765440) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 23374361) (lf 13079559568426) (lf 23374361) (lf 23374361)) (lf 203069))) (node (node (node (lf 51712645) (lf 13420736819216) (lf 51712645) (lf 51712645)) (node (lf 46485129) (lf 15414394385438) (lf 46485129) (lf 46485129)) (node (lf 8740172337) (lf 6204150064894984) (lf 8740172337) (lf 8740172337)) (node (lf 119401) (lf 12254899627050) (lf 119401) (lf 119401))) (node (node (lf 10615529999) (lf 16517144830006) (lf 10615529999) (lf 10615529999)) (node (lf 89647) (lf 25815449646) (lf 89647) (lf 89647)) (node (lf 20748875) (lf 11288812996620) (lf 20748875) (lf 20748875)) (node (lf 32409244337) (lf 14318375575608) (lf 32409244337) (lf 32409244337))) (node (node (lf 76309) (lf 7892176377756688) (lf 76309) (lf 76309)) (node (lf 10703754299201552) (lf 32260022326) (lf 10703754299201552) (lf 10703754299201552)) (node (lf 30253882057) (lf 6909212706765838) (lf 30253882057) (lf 30253882057)) (lf 213273)) (node (node (lf 10069198377858062) (lf 12527360043032) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 16255315509) (lf 30117249096) (lf 16255315509) (lf 16255315509)) (node (lf 65385113) (lf 13081438616632) (lf 65385113) (lf 65385113)) (lf 214345))) (node (node (node (lf 43851399) (lf 13426107645976) (lf 43851399) (lf 43851399)) (node (lf 15967660887204) (lf 7895889108576286) (lf 15967660887204) (lf 15967660887204)) (node (lf 102083) (lf 7331012052807688) (lf 102083) (lf 102083)) (node (lf 65397481) (lf 13491862800426) (lf 65397481) (lf 65397481))) (node (node (lf 27824823943) (lf 99898) (lf 27824823943) (lf 27824823943)) (node (lf 14910510607) (lf 30110433326) (lf 14910510607) (lf 14910510607)) (node (lf 106063) (lf 12663189958668) (lf 106063) (lf 106063)) (node (lf 65400503) (lf 31972710460) (lf 65400503) (lf 65400503))) (node (node (lf 8139287) (lf 16512031156240) (lf 8139287) (lf 8139287)) (node (lf 63275697) (lf 54041658) (lf 63275697) (lf 63275697)) (node (lf 43603) (lf 6696732888421396) (lf 43603) (lf 43603)) (lf 208165)) (node (node (lf 30241275537) (lf 7472301445513240) (lf 30241275537) (lf 30241275537)) (node (lf 50688665) (lf 28508203086) (lf 50688665) (lf 50688665)) (node (lf 30255981217) (lf 11704338502692) (lf 30255981217) (lf 30255981217)) (lf 221525)))) (node (node (node (node (lf 69253) (lf 201065) (lf 69253) (lf 69253)) (node (lf 10277415978025988) (lf 8740313239693336) (lf 10277415978025988) (lf 10277415978025988)) (node (lf 8740697655) (lf 9638996088840) (lf 8740697655) (lf 8740697655)) (node (lf 30929945762) (lf 14315683870756) (lf 30929945762) (lf 30929945762))) (node (node (lf 11278859) (lf 51199006) (lf 11278859) (lf 11278859)) (node (lf 8200149547) (lf 45118508) (lf 8200149547) (lf 8200149547)) (node (lf 54365831) (lf 6202226456402956) (lf 54365831) (lf 54365831)) (node (lf 32138698415) (lf 7331429738380336) (lf 32138698415) (lf 32138698415))) (node (node (lf 9575653213215756) (lf 14183643782220) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 32128196267) (lf 17069305270324) (lf 32128196267) (lf 32128196267)) (node (lf 10892384785) (lf 21512116238) (lf 10892384785) (lf 10892384785)) (lf 199939)) (node (node (lf 9857679021582344) (lf 27418204176) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 7126927893) (lf 8739768852584512) (lf 7126927893) (lf 7126927893)) (node (lf 6165082517612825622) (lf 22053681188) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 199987))) (node (node (node (lf 3412485) (lf 213369) (lf 3412485) (lf 3412485)) (node (lf 60645031) (lf 23395327006) (lf 60645031) (lf 60645031)) (node (lf 25819966638) (lf 21510518792) (lf 25819966638) (lf 25819966638)) (node (lf 27577895) (lf 13078997006374) (lf 27577895) (lf 27577895))) (node (node (lf 38083205) (lf 26222821428) (lf 38083205) (lf 38083205)) (node (lf 14645746213) (lf 15416541866030) (lf 14645746213) (lf 14645746213)) (node (lf 29180138181) (lf 21511567372) (lf 29180138181) (lf 29180138181)) (node (lf 15195742769) (lf 16379155085362) (lf 15195742769) (lf 15195742769))) (node (node (lf 23798817417) (lf 58820192) (lf 23798817417) (lf 23798817417)) (node (lf 8737021457) (lf 16517131433014) (lf 8737021457) (lf 8737021457)) (node (lf 15192072721) (lf 12251141530638) (lf 15192072721) (lf 15192072721)) (lf 206093)) (node (node (lf 7612490269927560) (lf 8455127409114136) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 25684176551) (lf 7895344989902920) (lf 25684176551) (lf 25684176551)) (node (lf 31765065) (lf 12255731147824) (lf 31765065) (lf 31765065)) (lf 211265))) (node (node (node (lf 43330181) (lf 13424763366416) (lf 43330181) (lf 43330181)) (node (lf 61165193) (lf 7472302250819614) (lf 61165193) (lf 61165193)) (node (lf 11263474171670576) (lf 7330049980126216) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 12674634408839240) (lf 6697697913892906) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 4866635143709463558) (lf 26222821434) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 14911036971) (lf 26889195566) (lf 14911036971) (lf 14911036971)) (node (lf 14651005453) (lf 6274519346467852) (lf 14651005453) (lf 14651005453)) (node (lf 32408981680) (lf 15968447265852) (lf 32408981680) (lf 32408981680))) (node (node (lf 11415071237) (lf 7189451003418640) (lf 11415071237) (lf 11415071237)) (node (lf 50684591) (lf 14594320924730) (lf 50684591) (lf 50684591)) (node (lf 30253882001) (lf 12665897381908) (lf 30253882001) (lf 30253882001)) (lf 220441)) (node (node (lf 25677872783) (lf 15413589075992) (lf 25677872783) (lf 25677872783)) (node (lf 8739121689) (lf 8458432923343948) (lf 8739121689) (lf 8739121689)) (node (lf 42571) (lf 27959271484) (lf 42571) (lf 42571)) (lf 216397))) (node (node (node (lf 9804456457) (lf 42807320) (lf 9804456457) (lf 9804456457)) (node (lf 15967660886152) (lf 8741138678726686) (lf 15967660886152) (lf 15967660886152)) (node (lf 5840189336398889988) (lf 15961199507464) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 29153899) (lf 16378081368106) (lf 29153899) (lf 29153899))) (node (node (lf 7259957204161670) (lf 15418975371328) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 14914706959) (lf 24442858548) (lf 14914706959) (lf 14914706959)) (node (lf 6020121941324106766) (lf 13487825778700) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 31773273) (lf 15968448335934) (lf 31773273) (lf 31773273))) (node (node (lf 41759383) (lf 15412515337232) (lf 41759383) (lf 41759383)) (node (lf 7933291059) (lf 55617594) (lf 7933291059) (lf 7933291059)) (node (lf 6128138514200037396) (lf 6697145205284884) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 204071)) (node (node (lf 59064985) (lf 25809682456) (lf 59064985) (lf 59064985)) (node (lf 17068248624280) (lf 33340059726) (lf 17068248624280) (lf 17068248624280)) (node (lf 59089056) (lf 8174478674646052) (lf 59089056) (lf 59089056)) (lf 217431)))) (node (node (node (node (lf 99973) (lf 199021) (lf 99973) (lf 99973)) (node (lf 5263726381305709572) (lf 30104666136) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 8740695583) (lf 6202225919532040) (lf 8740695583) (lf 8740695583)) (node (lf 27576869) (lf 7331428127767588) (lf 27576869) (lf 27576869))) (node (node (lf 44899979) (lf 16518892019756) (lf 44899979) (lf 44899979)) (node (lf 6051088909) (lf 27425544236) (lf 6051088909) (lf 6051088909)) (node (lf 9816541705) (lf 7328126371634188) (lf 9816541705) (lf 9816541705)) (node (lf 32275012782) (lf 8388197859500080) (lf 32275012782) (lf 32275012782))) (node (node (lf 21647138445) (lf 17069861826636) (lf 21647138445) (lf 21647138445)) (node (lf 32123997839) (lf 17069842143284) (lf 32123997839) (lf 32123997839)) (node (lf 15192072783) (lf 6485350971100174) (lf 15192072783) (lf 15192072783)) (lf 209815)) (node (node (lf 24872563351) (lf 8458837187143696) (lf 24872563351) (lf 24872563351)) (node (lf 8201194005) (lf 8458431312731200) (lf 8201194005) (lf 8201194005)) (node (lf 126663) (lf 12116950016038) (lf 126663) (lf 126663)) (lf 213303))) (node (node (node (lf 9705989) (lf 219513) (lf 9705989) (lf 9705989)) (node (lf 24607805063) (lf 41445406) (lf 24607805063) (lf 24607805063)) (node (lf 25683385502) (lf 5992631513925640) (lf 25683385502) (lf 25683385502)) (node (lf 61198023) (lf 22308485158) (lf 61198023) (lf 61198023))) (node (node (lf 53811845) (lf 32255041588) (lf 53811845) (lf 53811845)) (node (lf 23801976461) (lf 6767929756511278) (lf 23801976461) (lf 23801976461)) (node (lf 31325522569) (lf 5992632050796556) (lf 31325522569) (lf 31325522569)) (node (lf 29678161) (lf 13081412925496) (lf 29678161) (lf 29678161))) (node (node (lf 7330463521249416) (lf 63014512) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 15183667757) (lf 25817546806) (lf 15183667757) (lf 15183667757)) (node (lf 32401366733) (lf 6908800389902350) (lf 32401366733) (lf 32401366733)) (lf 211217)) (node (node (lf 42018956) (lf 7893139524179992) (lf 42018956) (lf 42018956)) (node (lf 6697699689188502) (lf 8458432386473032) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 56994505) (lf 13492681738288) (lf 56994505) (lf 56994505)) (lf 222127))) (node (node (node (lf 3936775) (lf 13770105589776) (lf 3936775) (lf 3936775)) (node (lf 48581257) (lf 25811255326) (lf 48581257) (lf 48581257)) (node (lf 25952608929) (lf 12112897269768) (lf 25952608929) (lf 25952608929)) (node (lf 63296231) (lf 14316489177130) (lf 63296231) (lf 63296231))) (node (node (lf 21378702983) (lf 30107549754) (lf 21378702983) (lf 21378702983)) (node (lf 8468585999) (lf 8739766436665390) (lf 8468585999) (lf 8468585999)) (node (lf 5984586550283113484) (lf 7330050516997132) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 32407396528) (lf 15969252575292) (lf 32407396528) (lf 32407396528))) (node (node (lf 9716666118187524) (lf 6767375974161424) (lf 9716666118187524) (lf 9716666118187524)) (node (lf 32397157039) (lf 50364474) (lf 32397157039) (lf 32397157039)) (node (lf 32401363601) (lf 6485214337452052) (lf 32401363601) (lf 32401363601)) (lf 217375)) (node (node (lf 25543392910) (lf 7893826718952472) (lf 25543392910) (lf 25543392910)) (node (lf 10981929802819608) (lf 28507678796) (lf 10981929802819608) (lf 10981929802819608)) (node (lf 25475661) (lf 13494560786494) (lf 25475661) (lf 25475661)) (lf 215375))) (node (node (node (lf 9293625259201030) (lf 12528863702046) (lf 9293625259201030) (lf 9293625259201030)) (node (lf 5372024291182269986) (lf 33327476766) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 28641168005) (lf 7331424369671176) (lf 28641168005) (lf 28641168005)) (node (lf 12814822679300172) (lf 12668021796912) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 2285640201) (lf 17068653080640) (lf 2285640201) (lf 2285640201)) (node (lf 23802500751) (lf 47737908) (lf 23802500751) (lf 23802500751)) (node (lf 28105870991) (lf 16374054811660) (lf 28105870991) (lf 28105870991)) (node (lf 65400505) (lf 15969253642308) (lf 65400505) (lf 65400505))) (node (node (lf 48049811) (lf 7261194137665552) (lf 48049811) (lf 48049811)) (node (lf 5516420955041973266) (lf 17074673999930) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 56994453) (lf 7330601346556948) (lf 56994453) (lf 56994453)) (lf 199979)) (node (node (lf 30241272465) (lf 7262019845134360) (lf 30241272465) (lf 30241272465)) (node (lf 8471209515) (lf 8742245438120020) (lf 8471209515) (lf 8471209515)) (node (lf 54887) (lf 12116667949092) (lf 54887) (lf 54887)) (lf 212315)))) (node (node (node (node (lf 99975) (lf 197999) (lf 99975) (lf 99975)) (node (lf 15691169481860) (lf 23126890526) (lf 15691169481860) (lf 15691169481860)) (node (lf 8471207455) (lf 8383657005292552) (lf 8471207455) (lf 8471207455)) (node (lf 119525) (lf 15964958674980) (lf 119525) (lf 119525))) (node (node (lf 9434636550935556) (lf 13767291998254) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 14641550861) (lf 8459665578967084) (lf 14641550861) (lf 14641550861)) (node (lf 14112033289) (lf 5991532539160588) (lf 14112033289) (lf 14112033289)) (node (lf 29679213) (lf 12668290232370) (lf 29679213) (lf 29679213))) (node (node (lf 28089589385) (lf 54101582) (lf 28089589385) (lf 28089589385)) (node (lf 8385998717799566) (lf 17070915889204) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 15187876425) (lf 6696732083115022) (lf 15187876425) (lf 15187876425)) (lf 198921)) (node (node (lf 29173822101) (lf 8742236311314448) (lf 29173822101) (lf 29173822101)) (node (lf 8470687283) (lf 8458843629594688) (lf 8470687283) (lf 8470687283)) (node (lf 111193) (lf 12117486886954) (lf 111193) (lf 111193)) (lf 201017))) (node (node (node (lf 18106885) (lf 213919) (lf 18106885) (lf 18106885)) (node (lf 48582309) (lf 8456777481874462) (lf 48582309) (lf 48582309)) (node (lf 17071677) (lf 7329637663262728) (lf 17071677) (lf 17071677)) (node (lf 62770855) (lf 6486041923969066) (lf 62770855) (lf 62770855))) (node (node (lf 4165213707) (lf 13218609922102) (lf 4165213707) (lf 4165213707)) (node (lf 23667758244) (lf 17065815602222) (lf 23667758244) (lf 23667758244)) (node (lf 8177095005538440) (lf 6696319497816076) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 29676081) (lf 24724404280) (lf 29676081) (lf 29676081))) (node (node (lf 39660179) (lf 7891764060893200) (lf 39660179) (lf 39660179)) (node (lf 10703754299202604) (lf 7895892329801782) (lf 10703754299202604) (lf 10703754299202604)) (node (lf 28105872017) (lf 14312731080718) (lf 28105872017) (lf 28105872017)) (lf 220433)) (node (node (lf 42018956) (lf 7259958260816920) (lf 42018956) (lf 42018956)) (node (lf 8668436978551958) (lf 8740319682144328) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 65389273) (lf 23932729394) (lf 65389273) (lf 65389273)) (lf 206149))) (node (node (node (lf 39654023) (lf 17068640497680) (lf 39654023) (lf 39654023)) (node (lf 61174449) (lf 7262020650440734) (lf 61174449) (lf 61174449)) (node (lf 25953919136) (lf 12250336224264) (lf 25953919136) (lf 25953919136)) (node (lf 63296229) (lf 6909216464862250) (lf 63296229) (lf 63296229))) (node (node (lf 27829019279) (lf 32263430202) (lf 27829019279) (lf 27829019279)) (node (lf 6319525391) (lf 27694505006) (lf 6319525391) (lf 6319525391)) (node (lf 27971127436) (lf 6486037897437196) (lf 27971127436) (lf 27971127436)) (node (lf 65128660) (lf 27945639996) (lf 65128660) (lf 65128660))) (node (node (lf 55915157) (lf 8737700825816080) (lf 55915157) (lf 55915157)) (node (lf 63267501) (lf 52465722) (lf 63267501) (lf 63267501)) (node (lf 8458639374389392) (lf 11289886738452) (lf 8458639374389392) (lf 8458639374389392)) (lf 199973)) (node (node (lf 50676383) (lf 15413589079064) (lf 50676383) (lf 50676383)) (node (lf 33470902967) (lf 8742244364378188) (lf 33470902967) (lf 33470902967)) (node (lf 48671) (lf 11429460593700) (lf 48671) (lf 48671)) (lf 201041))) (node (node (node (lf 20573393541) (lf 13426109218846) (lf 20573393541) (lf 20573393541)) (node (lf 23533541003) (lf 23100680236) (lf 23533541003) (lf 23533541003)) (node (lf 8036632260609156) (lf 8176261622958088) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 12814822677714988) (lf 12668034379824) (lf 12814822677714988) (lf 12814822677714988))) (node (node (lf 10876100105) (lf 14183106911304) (lf 10876100105) (lf 10876100105)) (node (lf 32124526247) (lf 29748) (lf 32124526247) (lf 32124526247)) (node (lf 27971652750) (lf 5780426573490190) (lf 27971652750) (lf 27971652750)) (node (lf 17144228196536) (lf 16386402867304) (lf 17144228196536) (lf 17144228196536))) (node (node (lf 6414433838244998) (lf 7191375148781584) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 24474633362) (lf 7261750335934528) (lf 24474633362) (lf 24474633362)) (node (lf 48729) (lf 13488899520532) (lf 48729) (lf 48729)) (lf 216367)) (node (node (lf 20003) (lf 8739763483875352) (lf 20003) (lf 20003)) (node (lf 8740173357) (lf 32271032416) (lf 8740173357) (lf 8740173357)) (node (lf 54851) (lf 7330603494040612) (lf 54851) (lf 54851)) (lf 215393))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4058572636990a1c68c2635a984640386f200588c62ff844e63e8ed27938e1a264902e33d500f2fe86e21128c033b48e1a40b8cf11bcc36a62d84b2641990a35a8c2660998da11f988a3179ede1128ed23b58e1a3888f027ad8f1e403867e1a087c21bc8c0221e81f209d8cde63b983a0b1990e1d887667be5edf0da98b612c99066428d6a309847e6228c5e1ce874a63b9eb63868ed27b7844e02d98397b7c40a04b861a1445eb73c0901a7b7501710e952a12c990611f988a3179ef613898c26279eb67ab86e23bb8e223b5844e005990a309901510ed52a13898c27a18096029843a0279846448d8fa609990a27289a24485e673c2844a53dce2a3b6529f102843e31498fa642836a62d982627289a253d929d405dee23388efa3008e2e405552b145840a79995297bdc4e2630836a7c29ef67965f0f26489a279398f97c2c58e0da98b61029eee633847e6229f071699f0360e9eff04b85117becaee2bc8b3a25f89f723380d227d8c7a2485ef711f9ef36339eef1c298d97bad8467b9c2821c05ee333884ed7b7c67e325887237698660cd87dd7b6c88e7b5cd7219f5ed323798f97abc5167ab5ecf62798b679685961da98ed7add89e145836a7ad44e313898460a09ecb10287017b1c67e7b0ced241d8f017afc2fa1df44e30a384e26279e7615c837979dcc4e1029e75799c096609836a62d855664244e3799873a1389e797aecf021a05e7b1028c4e10f80261bf44e3138836a62d851679e98ce11f84b279699066428ce23098d6a13b8eea386902e7895eb711f84b26229e5a6418c5e1128ed63888eee7abc84613b5eab3098d6a33c5e8f2498ca17a2c89a19f5e677999e7a6335e67138836a62d847e12c988a7969906317844a3b58e223bb990a338852613b436b12898ce7a3984679e8369541ced63d5d07a3bb436b11e836a636484733899090dad50663b8c4e0da840a21187e279d98c1211c40a0da988a54198ee7a2989e79984a263388761d183fe7aa85f217b990e60e8c6202d84563b68e2a3d588457aac40a3139ea9799c58e1749e657a2c36a12898ce54198ee21d988a31383fe10285ba1f99ea6047853620284ea7a68f49541c36a64298da7ab989e14e9e8a02580a660998fa27289a25415eb3102843d7abcc4e0da840a17a9eab10f840a00885097a9d826025843d090c6020905ea323280a631488f97a7c8ca0298c5223f424309098657a6d0763ba424309086d97a5d8260d998657a4c0121ba5e8f0279e8b0da9e871029529394cb2a1df436b15d856a64298da609989e394836a63e8c5279b98462bc88ca270890179bc28e0de4e5f3fc8e5d13dce5a4158f790dac576609807264289a215a989e0478516102869211e84aa1ae988a6418c5e0da8e1a79b436b64298260478ce210098da3b48eea79884f213d983a16e87ea63b98c21c080360108282075839e0da4e530478ce21008516102802601680a663e89a20528e523868eea13d87ea1c098c17a0c5ea1405e7f40d9e734158ec1449cc3601d842d448d50644987121c798ce61f9e7210f98b612c847e448990579cde726119e7a12898cd79ec7266365e771c0802610f5e73027952b313843d53dc12e1938c8e449952a142512353d988a323864e5418c5e163912244980260168096609929e79c989e54ac62254a5e730479e6e3868ed23ba844a13a873a1b786f66305e6f394814954ad90e3548daa54a501338a901230054f7622912619394f67969e6b1699e6760e812e142529f609864e60e826e07c929d2f5cb6a2f55e6310080b616f844d63dce6e079d0823a841e30788032079582b539933e06297d54c0d87e636872e611506f4c0982a41b8a3e28493214c0d8f641b930a286930163dd8f65d88a1e5db58f72938a365d658ab62a9d8621f9d7562ac8862249d9960fd8da22498cd60aca5a2908a2a5e7531328f8c9277c506f4c4931628992fd41ac0b2317844d3e4c4da1328c463364e3738d8f9260f85c662a4f9317785ca60a4e37625983617398f538cd06a41b8e3238d8f923a6894e2c58315797d0523e45e5b62298b6164989d795cb7a2aa8bd506bc1ae0e95e532da8b39764cb7e2f65cfb29a89fd6eec3fe0fe84026ee498b2628d8235d9d91262dcfa3599cfd25fc98a2c8897d793c8ca2bc8c4a240535716381864d55e4b2e283554d5d34a0639355329d07e3f14ca33298be63285e4726389a93edce363ed5e432de8a762f45e3f2438a6627f5e3b2438a0578dc90e29d89fd78cca8e2f45e2f0c69e2b3a890823a2435f1f28b8e0d6434b0d78b2a0d24fbf3dd907a3ef5e273388cf1788cc5a3398d0d787c2ea0ec5e1b18b8475785cc3e3365e131b7874d783c10e260566b1b787fa1cc560b20b9e092e4cd4e3509dc52bfcace2bf8b922b853db4f69e0e59a878a58253db4f693b61e193a1783c79e1e495e9782c2d60e25e07643990a35198b5780c09e10f59830a086fd61ec3fa109582361e806e019982161ed9820179879) (ReplayFast.packedGroup 6 0x10e836a796988a62784021eb98ee1d1844a3b58e223bb9e767ab87e66364e2b1008ed23ba844e00384f11ebc2aa633843a0da9e5a622989e100952a62d8e2a6438ce6395844e00384f23ba8e1a3c087ae10e990e0da9e5a54a98b6356867d395d52a0da98b63b48e1a3c098da781888e19f4e2b0aa836a633843a796988a627840254a86f21ce844a3b48ed63868e223c08eee38a983a048950938ac73a102929e00d87012fdd07a39542ab633988a0aa873a1d086f263047af22398d910fc67e35c99090aad88a0da98ce10e9e5a627840254a98b60aa800e1118ed238698da6428f027b642ab42584326228c626438c562fd8bee2f998ce10f843a0da9e5a627840254a801662d840a38a84f26308eea3bb8e1a3888f023ce8f723b5844600080aa02d983a4a798ee22082aa19f87b21eb984634d8dda0c082820b18f920158ad224988ca7b4529f10f843a0da9e5a54a801662d8632554889a19e955607a884e07542ab622843a0da9e5a627840254a8bee13c8eee3888ed611180120008eea3868f3a3a084da31198ce00598b622087b237682aa36f50976228c626438c562fd8bee2f9836a1368c46633843a796989e100952a00598b64a7805a02580a6609909663e94f2047863213c98ee3ba88821d18e1a3c08f3a3dc867e1ec8d363768f9224988de4aacad236f529f0da84da3119eb110fc43e558929e630804210e836a796988a627840210284b26418c5e112873a1bf443f008840a4aa836a1368c4610f5e6b643863260e5563045843a0da9e5a627840254a95614a7c11610e836a796989e100952a4a795633b58e223bb95094a7c11638a929e10e836a796988a627840254a98b61129e621ce87421d2983a63398ee07084b218c99066438d5233984f23ba8e1a3c0956138ac43a0da9e5a622989e100952a0058bee2fc8c5e13c99063bb8ef212c8e2238a98ce3b58f221d09e92111556319f8872218550b21184f14aac11610e836a796988a627840254a92aa6428582338812613c983a4b1cef253d9e614aad90a10e836a796989e100952a0458bee13c8eea3868f0262d98da6228c5e64184b27b698cd4a7d29e63384b2641843a0da9e5a00598b66428d6a558529f045843a0da9e5a622989e100952a005929e63087426428ce213c8eee3bc8e2238a8ed63c8844a1118bf27a4529f0109ec94a6cce66434e17385801938bc5b219f443b38b836a102929e4aa8c4610f8096425862218698ee7818439425d82654a80160da98b660e826e07c929910ed2aa121988a4a7858e10e98ce54a836a62d888242552ab4a78e2e10e952a005836a62d990613686166438d52542529f38b840a79a988a12199061428e2e54a929d38bc0160da98b615c982638b92aa04b983a7c9826e07c988a121990635f8dae4b352ab38b840a1444e2f0da98b610e98ce636888e54a858e38b8622184861a781988a63b909719f9ec27c24e2f163836a62d843a63398da2238572609952a005983a09b81f2425867a3c08e1a3b48e2e62284861859e0636892cd38bc58e7c280b663b9f0e113443b54a836a62d840a11f84b262299060ff8c5e38b843a4b1857263698264aa8512187862263b983a21e80b607c844e3b490763c086794aad2c615c847e62284fe04b92a94b1c4b2641952a102850e4a7c02204a929d387ce1e006443b12c99060da98b66438d5254a801654284b2641836a62d990e354847e62292c638b801615c98da6429f1a368982610e98c21f898ee186983a09b81f24b3443b12c99060da98b63548cde1029f2221e84397c8c4b26418c2654a836a79998b54b1d2c612c99060da98b66438d520058da257d52c754a80167c894fe60e80160da98b615c982609b81f24b15f2779a85724aa5f231029f1f04b8622144556336b95617c6c36a62d84b2641990a35a847e62280166438da216a95614aad826005836a62d983a09b81f216992a979ad52a005836a62d840a79a94f1542cda25425f170e881d57c4c3fe163844a113874a02d98ee18698397c3cc62187990d7c2c58e0ff8746112844631880b6643862260e5f073548c957bed05640d5ef77b086890aacad20aa5e031029e017bcd0763c64e3b38e8e9d7bbc62a63b5edf0348b39240c8ca2405eb738a8f4e2055e6733c867e4059031448ce56405d07a3c14e2f163836a62d840a7c14017005840a313843e0098702630809e611809660980a60da98b6642855644846f310286f910ed8ee1d486f9005d90a00598c214586f2636401710e8e2e005989e403c7ea6364e2f10c851610e80160da98b615c990a63698261bc98c21c69eee7c286de61198ce11f84b27c3988a6418c5e1128c2635a8ee633f8bff38b90391bcc43a00587fa0da98b61029eca0a098461c998ce11f84b21be988a641873a1d498ee3178d6a1689e6619f44e341d8ed110ec40a0ff840662298c211f98ce63687267ba401713898c27bc9ef613898c20da98b611f84b26229906317952a10e8432)) (q (ReplayFast.packedGroup 6 0x63b8242630902213e874a1cf988a12298cd13ec43a63b858e09098c2005987e0fe903a64385f217f860a627988a60e87ee02d812213e8ef24158eda111503b3188c5a622849264150236428456408990d115c43a63b858e09098c2005987e0fe85f217f860a627988a60e903a1d280b63bc94f61155023642843a63b858e09098c2005987e0fe902241e8eee40e989e17b85e660e988a02d874a1158f1f3b690564118f1d40ec3fa1fb85327b85023642858e4108f1f34f8d09395caf236f47af3528d0917dceda4159046342443b005987e0fe843a62285f6183862a18998b6627990e60e851a3399ed23bc8efa4158f5a3b0903a1eb8242630801661f9eb61c798460fe8426016807e63e990a7819e4e2648cf510ec43a636443f0fe8ec23b68426000844510ec43a6278242630801661f871614a843a10f989d10ec242630801661f85ea18798b66438c627c48ed241d902e3ae900e6438242630801661f83fa7ad990a7818c363378cf6109899201f843910fdeb63ae9076005987e7ba9e9279a42433958016090843e1324e2b1ce885d10fdeee38a9eb63ae90763ba82423958416005987e0fe843e63b876a4a68706408851260e989e7b48f1d4a6c43e63b9eee38a9eb63ae90763ba801661f83fa183862a1899eda627502313a84dd38ac24240898b510fce56633824262d88827bb801661f83fa10f858e38a989e185990a7818c36152867e405842138ac43e1638e56633824262d88827bb801661f851a7ad8eba3af907641e8eea3c1867e781862e60e929e636443f39598ce005987e09098b638a989e16588821469eee7ad8ebe41e8f0610f4e2b39598ce09098b62209eee005987e38a929a60e94fe04a982615181f2540deb6405867953fc416144529b1059efd405d0163af4e2b09098b610585ae7c045031d18c627aa44eb31c9f0d090deee63695627ad8eba41d8ebe41e901e53f989e38a990e4a68d8e005987e140988a7a4983a13a983e61988aa090529b1408e5600584d5140c41663695627ad8eba41d8ebe41e901e53f989e38a990e13a8eea4a6876a1404e2b13a8eea4a68e566338416005987e0fe8ce638a9ed2622983a1da849203384766418c5630b8de23528c9553fc4ea60f841617a850553cc12a7a0529b181929a005987e0fe858e18084f204898393c7d90e140cc7e3c744eb1409eee63b84ea6418e5660f98ce005987e53f88863cf950220d869e53c4503005841660f8e5663b84ea135850264244eb124988a636841660f8e5663387467bb801661f83fa5589eb63ae90763b484ea6279f0a1415f0f0338475140c01661f8532158989e60985e604a85017bbce56633801661f872a6119ee71059ee57bacce638a5edb643983a7b4cce6173812213c5eb7005987e0fe9eb57a4c0b616f83fa7b4844e2f98bee1089e927b25ed30fe8ed23b5907641e8eba3bb84222fa9ec97adc7ae108583f1458e56633801661f83fa636983e1c8990a30d84227ad8ec17b3c1d60328b393d4d04a3d44f3f0fe8c2e37884221ec8ebe41e8f3d7b2c12216f84f138ac5c23188e297abc39e0755eab0fe85d61125e5b04b9e5913aced23ba84e97a9c8c626888e17a4de9a3ae4f7f3fc8f7d796c5ee14255f71388eb91bfc4161bf4e5757d8416005987e0fe86fa1ce87521d598ee6229e5a395990630b8c5e1098eba41d8ed2114844a02d858e16e983a7bf989d395c4be3955e5b105801661f80767ba5127449990957dd8da558c01661f855e64244eb16e87e613b84ea2fb800e115555731a8c1d54ac56e143550b34e90954c0c91601546f710586f54a7c1224a74e5739587561be470710587054a7c01661f85420fe84f23ce8ce61f99eee643470701087053c7c6f611d4e5762d84166228e5616385a67c09e59395d8b63c790763ae98da105801661f83fa1508e566428c3610884264c0805a01f806e660828263e98263128af20b18dbe0d9835d3c7d88a62d8f1e1be50973378cf13c7ceea3b48416005987e0fe873a3c784462fb8c6200380b6643983a40884f27c7989d408c01661f900f15098d91bec4161be4f933b0880b4158f4e2024f3b0fe851a13a4f1f005987e0fe873a1d5844a62246f700d86f5395c75a0a186fd211cb6e2ce47af30d990910ed8fa005987e1c798460dac0a279342ab103801661f98da4c08716630875666040170da98b60aa847e63398da2238016121990610e989e54a990a3388d6a3099e65005c43a627836a1eb9ece630900e0da88460aa84860058dae57d4e233c28e1b41590211ebc2aa10e989e0da98b610287ad211c2aa0da98b61218d7e64147af167859a643983a31f80ce78642ab54a843a627988a0da9e5a0aa84b26418c5e1eb8e2a386902e62d9eaa64247af10e884662742ab10e836a796988a627840263384da31182aa1eb98c21d0844a3b58e223bb8f1e395843a627840254a80161029e02611827a1ba8bfa13c811e7a94e5710e989e100900e7ab47af0aa98ce) (ReplayFast.packedGroup 6 0x40cc3fe7b2500730c9ea50e3cbbe0e344470ff84451bac40e786440710186e9113c3fe113444b0ff844913cc40213c44ef10084ed236c8c623648df23188dd238c8c62384ae72b38ae5108c3fa10849df2ee89dd2b8cace2b843972ef83950e1cbbe0e143932ef8391279cbba27949db2ee89d9278cbba278442b0fe8429107c3fa1074fd74018fd5006d0560064e474158e45387d07a3874f7741e8f753afd07a3af502b41e90313e7d0523e74e7b4148e793f6d0663f64ff341990613f7d07e3f74f9b41f8f993c9d07e3c94ba74208ba53d6cf5a4134fef3d690293e0cf5a3e04e6b3fc8e69392cff23924feb41290893d0d04a3d04e874128e85385d0763854fe741d903d399d0763994ba73fa8ba53f7cfee2e94b1f3f78b1d3f8cfe62c74fdb3f68b1d3f5cfe22c74e273f58b1d006ce260065f8331784530ff84517dfc2d60e2cbbe0e25f7b2d68bcb2ed8bc91d6c2861d686fd7ddc3b60b783a9582cbbe5825f2f2e39f2d1bbc7ca1bb44eb10384e97b4c4027b45e5b1049e597dccc4e36f48f323288f123fc8ca23f4477103847523dc8ca23d48fb23288f9248c8ce24845131048511141c412141450f104850d142c41214247031058701660c416660435f0b9835d403c3be4035e332de9e310d3c0563bb82da0d35e4f0f99e4d7dbc1660dd5f6b0bd88560ec5f673128c1d7d8cbaa2fe5f5f0d8881a7ce5f5b2448b397d5c1ae054822a7d4c0560ba83a57d3c3862e889dd3f1cffa41f8fc62b6cace2b65f4b00d82c5115cb5a2ed831a6338455622c2ce6225f470a88bf97d0c3720dd82c20ad81520155efb2438b393dec2d22fe4e9b7be8f79321c90a791894a3218f99251ce9a2515eeb7ba8de57cfca6a26e5f3b2ef82ce0e25f373a483197c9df265534f8f38395493dad0663e34eb33ac8f6a2275f335538e0a5515f2f37387ca37f43cf0f39e4d7cac31e3e14adf2b38add7c9ce065525f23242894d7c7c31e39b5f1b37f8c6e2ce5e0b0b383113dbcbbe2109e0939fcf6e39f5f130c28fa73a48e750c7d0823e9430b0c78b0a0c24e9f3a78bba2788f6e3ee43c70f19eb53d8ce923d85f0f32a8d9d7c2cf2a3fd4eff4148efd7c0cc9225347731ab88b51dbc76e2cd87717bfc2ce2fe43530af82e62dd83517bbc9f20785eeb329905d03fc0fe03d80557b8c6d623047f31fc8f2e3d1d07e3d15edb2b388d62b64f2b4208f29753c8d67535eb72e08bd93f4d0823f48b1d7aacaa67a5cb7a2f44fb34148fb17a0c1662a889c179ac0de0c65e13371878e7845e4f2ac8bdd781c1520dd5b8f2a28a05643ca9a2f45907037830d63ecb522958bc93adcf6e3ad58cf3ff8e934198e91630cdca30751270b4883a622503b2ed83622f28ff642082ce20f90393a8d1263a8588b2d68bb60d898460e24a730598a7226f488f6e3888e6da587f0a38311619c3e62f6584778a831160fc2ce3b6583b323878237f582703789493b4cbaa2b382ce2d68bbe3b455631b79d49540cb8e0d454ff0a383714a7c7822fe51274208ff540ecea20e2500f21382f60ea46ef2e386ed06bc2f206b41a306883a53e2c79e3e24bfb2d38ace2fe4f373db8f353dad0063da4f930f79d913e2cace2d382ce0a883123a28e8e420907e3a88fc60e28b9a2b84f4b3738f3b2e18cca37f4f232df8f1b0fa8bd93bbc2ba0ac80553bac90e2614edb2ef88260d883893b4cae23f1907e3a98e8e3fe83860c381fe2f247331b787313b0c9523a6cfc6321d07e3e24bfb2b88312203cfc641f8e8d202cfc641f8ea51bbc2e60d446e706282211a1cdb2307467b4018eb113ecea24208f5d115cb5a2f2442701f842510ecb6e2bd442f2398af50aac7aa2d98319090c0e63b4907638f40133218c822ce400b005987e11598b6403845662d82aa10b867a10e98ee636887a004988a13e858e09098c2005987e0fe868661186e6002880e3d290763ba84ee627861260e81f27a5400b0fe8bea2fe80091b9c45662d842e10e98ee636887a13e880a3c8468710b867a005987e0fe912519ec42e10e98ee11598b6636887a13e8f9110fd0063a6442f09098c2005987e1c598d90aac45662d843a63b888a0aa4013005987e09098c210e98ee1d284fa16383fa7ad8eba41d8ed23c6844600486e50aac4fa11598b610e98ee1638242630801661f83fa0aa983a10b988a18b8612643989e33984ee3bb907a3c18d5a1a1442f1d2867a3c290563b6843d0aac45662d843a63b858e09098c2005987e0fe82aa622874a02d867a7b084450aac42e0aa98cd10bc45662d858e09098c2005987e1c395010aac2aa13e845662d858e09098c2005987e3b0990e185989e0488f3a3bb907a3c19039002c42e00286ed3b0c3fa35686863c28f0241590763b08f2240f929a10b800a1bb8bfa2fc8d094a6cbe62fa8d0940ec45662d858e19e50233b0905640d8cf113ec43a63b824263087e2636445711584f93b6cbe60fe8eda11244572fb902264384566425023337990913ec43a))) (q (q (ReplayFast.packedGroup 6 0x4c487d238ca1554c4cbda2f78b7a093811138cd3b213180da1f38376415885220687b6660828e1f487825de8166058824e042836a2f798c638c93124ed954e4f98e8e4da53e73c98ca61cc96da4f8cbaa2b8473320087314dae03250e531354f968938cd8c638c931252093e65ee942632493e14c4d8c64c4936a32496624f8ca3e3b0536b52097fd4c4d3125ae978662294b54c4d482856968938ce13e4c4936a38c97765ac988a52c4e333248de638c8a3e29497a94dad6d65f8988a53453134fc936a4f8941a33a9311631d8c66158b562d98b5e4f958c72d08b4e2d193e5615d41e2d697e55ded3b21f3965e0b180364158112243977a78f8a665e2c63227e577b1f3965e0b180364ec811224387d20dd9f72010905605d88a215fa1221878a094ecc7d27dc88a241593b218984d230f8dbd598d4825ee53b31f3965e0b18052013905622893b2347862a134954330f8c1d4ecd3b2282532f4cb978251f93325088c9203798c54cbd32e50696d65de80de1b798554ecc7ce59782c6014804e415885216388a21ed99820a387d22c8891a2438bda3078c2230f84d218393b154fd6e65f995425e297b61b78802753548338096f250d988a53a53b3228881a1e0887215fa15654f94824ec8e025bc9d5655253b3206878238093b1520e15e4edd662520988a4ed615f15f954e5bd9d571b788026fd9c8e7399d567579d5a1468d7e3399e6554fd53e5b99686857954154fd68a856953e5b8a15f20086de6fd9ce61529d59856d6ea5e395461b78c922009d55855e14e59561536d09b4a1c59b1580dce0253a5057415965f0248375415c8a21f387b61f482c600d8042013805209f851221b90560e9547f5a086de5b750570dd905636f81663018c4e30f8c4a077847613489ba299a035415cdbe3018c4e30f847615f84d241581754ecd3b251f988a5975b336d085926cc614f5928e02594614b0b49e11851c2d20c461432358add84fcdc65a0613b37193b984dca822f761331ad858984bc3aa0dd82ea84ac0920b161272a68bdd3d5cf563c16123186857d847c90e29e898523bc8ee0b08439846deaa2a69fed3d2c7be3d261173a8a0d9844cb863328975843c022044610b21288b5841cb46269610304b805583fc66608860fb2a08d1a36a60f73a4830d83cc84a1dc60ef0a8a0eb1e28311839c12a14260e31eda0df1b388b524ac92a37960db2ea8bc9835cbaa2ed4ed354883ea3b460d30a8950d833c8d676a60cb21081860e460b720e83623fd81e67df60ab20f838d3b4d522551953a4dca0aa82d951e54383620a88ed13dbc1e63db60c70259eb1830ccba3318c1d82fc69e22d603f062a03e27860bb3358dfd82dc3be50f60b3062821582bc18a0e160ab0f892a554de0aa4da8b5a54d60ab2d38b424db60a73e08ecd828c1c60e9609f020a0217e9c18a7ee49b32b69fa626c609b2ec9e467e98ad9811e0460e148f331288f1825ccd22a98985824cc6e785608f24389f934ac62234a608b2638ba5821caa236b608302688f53f1c8d62ea8b4228e8fc62f2607f026a07b31288fd81dc90a54a60732e38cce1f68dfd06cc1b2015606f07081ca01546eb03386e97fec90a7fe606b29b89b9819cea22f260631f681020d241a30b781a206b8eed330ccc2307605f2e387da0d5605b3148901815c216814c1320de604f36c98c1812cade3298ffa2f260472c589dd26ac8d226a604320e83627df434f0b8834d80fcba20e1603b2438ac13a7c2ce0628e9e0c4603702e811205b80860db4ec32358bb23b08add80cc2d21e2831580bc09a23e602b0b3818a0c39fcf3a49fcd809c1ce0e9602304981757f0ca7a7f05f932a99f91807c90a062a01e7f35e1b7868ae1807cf6a253601b2de8bd9805c8d20a38af5804cb160c6600f1198dd2322600b3738dfd801c08e044600304c89c57ffc0ba0445ffb06290617fdcfb23ab5ff354289817fbc9c226e809a23f5feb20383097f9cb1e797894d7f8d02a4075fdf02181117f6c4663225fd702089bd7f4c15a26f5fcf3aa8fae4185fcb3858eb97f1c08205d80320445fc324389fd7efc2d21e683197eec90a277507702388f50bec2fa41d5fb72df8bd17eccb222f45faf3348dad7eac1e60e149a72358ade2699fa73e78fc97d4c1ae08d81520579f51251cbb223589462b749db35689d97e8cb6a2f65f9f2df98657e6c2ea0155f972ca83a57e4cb7a2f85f8f31288f97e2cbca3fe9f873298ae11a3d87a405868d7d5c98e2775f4f2e889dd7b2cc2e61e5ebf0ba82897a9cc4223e5e1b203830d118c4627af58fb2da8bd1254cde2254566b0298c527ac552b26389d9542cb2e37f49ab04c89a9004c012373847553cc80e2b7508b116876d420c90e25d507f021808e2bd507b0318b3941dc2ee015506726989da0c78f95418cbba7d350570ee9f5538ccb6238c503b2d690393e2cbbe3e247af31687ad414c78659a4bb72ed98f9109cc3a109504f3099509412c56e53c503f1049529) (ReplayFast.packedGroup 6 0x2e796395aec6ce82196b332b968732f8c1d042cfda5928bae1cc963e2d587d25a18bca8558a4a2858a3a4b5963a5888b6e334810a84756873de8ff6079a04257f567f2a48dad58fc7d25954fdb0fa963d2e7ceae3ec8eaa2ef818a2428fda2e789dd598cb660c4563f7e8873158dc45e322442f2db842d58bc28a015561f614893e6db55fb3fc8de557ac0920268af5537c12607754833268e333fb8ecd1ccc7ce38c87324e952d30f883711ccce32520873259252931fa9b3d3edcb2a2cc89811ccc7d21cc8e323ed87b657a963e2ea82d22d6878251e95fa51a883a0d89f7e3a98eaa0798ca63a48ff60c6a0da2b68a0e03688d224e961e25f8cd25938a462978a2e58b92d229c96353edce3259092923ed82d23718baa2d68e321cc878251e966257f946e4b5a0423a98eaa0798ca63fc8e923fd8ada379831a8368bb62348c8e0368a0e25f96214a4c8a64a4529f025837d3edce323dec7b657b4e331e08e324a78baa3ed82a23de8e321e087b61cc929e3ed82a23f5947a5214fb71f38fb61cc87b651e94dd598c6ca59754df4ee93664cb93c1533c1620df529f1ed8fb61cc947a5b796824cb94d53edc7d25fd8e321f487ce1ed943a5a482d20a88baa4a74e3352087321f487ce1ed878238c968650a97e60a88b4e51e94de3ed96e5416e0a6236467b20e82d641683623cc867a0e54e3352087321f387b638c93ae51e935a4cb93bd38cd4821cc87ce1ed966238c94ce51ec3be0dc42eb0ba83a938cc2a224c878259f96b20c48e8a3ca83720ef947a5238e3278456b30b282d251e83be0ea567f2298371598c7ce52089321ed87820e082ce59882a22fe83122e68e8a0798e327ce566359f932e5b4565f0f888bd579cc9a039955b392902554fc9f22b054d328594b726389e152cce0250d54830fa92914cbd05a4cba04151fcb7a82554570bc9f991fcc6de20e87f2416541b1c59ae9505cbba2429fe54fccb4a7ba8ae14edca9e2f7536b0368979416c2d6416532f19e8f314a4c7320dc49b32ec88d626c505b20e9e113edc36220e82d66119f7d3cdc62214247331f387d221c873222b836644992921628ed21438f6d38cd05a3cd8fb62ea8e323de936538cc83a0b58e324f0505b5a093ba5218fd65a24f373cd96e93dbcf6e4cb905a720855a666532f146854615099a54a4c74e10d8dbd416c52a14b99c13dbcf6e6f9997214d9bc13dbcf6e65b854e6f35057146854a1509cb53f8c52a14c9d113dbc5221479979269c27e0bf492b0079f491d3c09e7a147331f387b61f487821cca12e3f88bda22f8b222cf8b7a1ad86ca1b384ba12f869e59791261428bde283a12e660828e0b18036075837605d9cfa24a8e36269874d38dd692276957e20e9459276c84220d949124acd2e5068f6e4da892a415905a1b789da324945e20d9d65276d4564a4935e0378e3524ad666524932e2ef82d624a89d94dad4ba59c96be416c6de20e9b813dbd3a657f946e5908bbe0d882ce0c4892a3a2955a3db95e5415d68252093b93f8cfe21f391261ad869e14287821ed87d20a386ce41584a2416512700880420b1505b1ed9982416a14e380a15255295d613996f1416d05a5ba505f1b79b81416d5ce551964a139a151415d80252c96913f8c73222f4fd72ea9efd3edd6825b794d644994213cdc83a53849332d593f124acace24a8fc23f38ca63f48e3a417831624c8de538cdf625ba4b070b398467ce47331cc905622887ce1f48b0638c8cbe36f4e3338c80860b1803604483760938dad2c1ccd22c18e33367862a7dc84d12c1dfae2ab8a9233484ae02182c6010837605d857e1878d9d2bfc0a22404ae70378455269cb122c1943a5f789a65e547334158852228881a1f387b60a387d21e08e324da8bda2f78b3e2de873250e874e2c48a0e60197f65f797962698a9e24b97c5269d4ee4ed934524bcbb2263894635889a51d3d69252d94ee59596f65fd97de5e58bbe1b78ace242892e1d347332f7828e5068732276d4224ee8ace50d93ea4d994123248bbe0b5890a416492f3cd8fe11ccc28e2f7941a28399821cc96820b496425b797f25e0947e53597ce7848bbe2428f323ed8fd62e789da60247330a38bde50694820b487320b4941624a8ca64178de6324965278496f124acace2bf8ae624b83163a28e3a3f4907224a492f24b893e41654172b38f2e3cc8ca610f8afe2b9831624b8fd51ccd6225af86de7848f2e3c98ca61cc87364f9952610694165d954832b3968e59c967a521890a3248bba0b3905b3f4905a379541b2838b12371a13e84e967a521968e59c8c9225196762a792da4edc0de80a536b4158852228881a1f3828e1f487b61e0936a50694824ed94b352c96f552dc2d60b4936152cd4ee4499439506d8020a387825a293f253897ea5ba82d61b79e123cb8f2632987321cd93e6551841a5ee941705c85894fccb4a2d994154f9cbb22b853b331b8c6a2ce536b1f4a1554c4d78a27f4e331f3965e0b180360dd93b2)) (q (ReplayFast.packedGroup 6 0xdca12a0dd62976fb8fe27225a476a19a2a14a9a4575ac1560dd5c977259cc275a87ea7685c978a59cb61f89c958a5c7ee1f99d598a4c8ce2ce628f7e39f990d3cb2a0d3628b0b682898a1c416103877973dc82673d6283261897a310890103ccace2ec8fdd03bc0ee00080f13b0ca3e3248ec189fcd1a82350f346691963bb50ef43b90f2015627b2c88be189dc2a225162730bd88560ea61432eca1410bcc2f209f805573dc81e521498b2629cf51fcc3621fc5f530959f51068c3ba0684ec32d18ec1251cb4625162632d9a2615dbd75a5db60a728ba0a57bacbaa7ba4fe31468fe1615c93261560cb0b5a0c97efcb667ef61ef312a1ed0c9c0be0c944270fe8425412c412412500701c900589bc2a22d68baa2b88fc20799f39812cb422eaa04989acb6a2bd62670f79eb506bc3ba06b5e570ed8371256c3e67954923031895a24850672639065898cdc61e68de583fc0de83f488f263a0b121ec88e21d887a6d8625f75f99ce2689d71894c1621605ee30f883760f89ee2894a25b3068c12302a257086926d894cbde09688c1893dcd674a851e76f62130f888ca7e68c0a36f8b8e4b488c222e86aa8848376092835a0b7886d892c3da7ad62472329f3d890c8ca05989c577dddf27498d4677d623f3498a0988ecc0a36f62372ab81052e2c8ca2338b8a26062332338dfa37b8b3988bc696842622b3348d9d889caa288162231b388c1887c41a602855e7e2621b29089b1885dd8e15f5e0f2e288ca2338cd2783620f7419a7a1669ca9487ca6e88151ff2839d46881921e2858a3a47f521f4878a2247e620723289b97e6cb767e6410723288ce0418b8a25e611347d8e0a49d60cf23289c57e1ca128335d4723288ce8445c130d89ae9086dc123838c1e88191f675183723078d3600b80520a3927645e8db649482c62d08baa1f58b8e22e88c2193a20a0dd81328838d2688486fe21b9c060b78d560e9835a05e823203690ca0869f8639c62131f58dce0b99f2e0d79ee61278779883d17a01488ce181884a1aa885218086fe46690ca473911e28286de684923d757cb8e2338dce0b98b39751cc1e47d8c1e0f883da49d917a36d92522ea90ca4388a5e0a89ee96badaea0e25a130629a11704d25e3075c077019d4670487167605d471c3870a70a5c077019d461c89d5d882c6b67ac6207380925d880d1d623591d987fd23648688d649461fb15285321589cee72699ce40fc12a40f61f72a1a1f30f98bdd420ca7a42061ef2bc88fd330ccb633061eb3198c1d3cdc12e3cd61e7007803205d61e34bc97162909705877cd1630761db219845a1de61d718a84d96b8c0b66b8506b0ff9069874ce3232561cf86f8429872ce0a5ba61c757d8445870c3627ce61bf3928ec986ec9d6399819986dd29620992e1861e18652b61b333884f186bd5da86ad5d6869ce02573558705883754abd58606292ad868ccde33d619f07b8139866c1ee02b80e1865c1f24486193354867d863d5f685d57032d49701862c0b285c618720e96ad860c746112445302c8451108d5f6108617f354a17b3168c9985dc0b6176a173318844d85bc126076616b02d8c5e113616704b8511858cff6836cb42836615f3918f09856c44e854cc9a84fcfee3b9613b02e81d984bc06e10749a72e38dfd0c9c326269612301c88da13d813d847c06661e61172599ea16fccce616786823d584f1448c0b66fc41431a091220505bf33179ae316986827b0844d6abdaae6b8872e6fc5aaf1c687166ab60b32428a22277579f3418a2e278576f5db9762288979d5d6ca465d660a72868a265d7575b28b8a525d6576f2858a3a5db6097344891a27e6087287a0b126ccb4626c603305c837980ad9c26f985627445d8f141851204a8589762c08e310896e23e5cf77639cf635a9d897f9c6c21a58d257e6c2be2bd565f1b5965d602df9a60299a614c9979602c53e6025f9b67a9c2614b9cb57e2df8a14d855a6f85f8b66d852a6635f7f14f9dbd7d8c23209689fd7d2df4a7d89cc214d99f17d8c53a15999a97d2dda2729853e6765eff3588c2633b5eeb2d09f89759c6ce1cc88b5755cde26735d4f39f90096bacb4284558c71c79ac9611ca6a2f4580b1589bcd510c83a20d9441557c5f2141537b55784e657c53774de879a1e393754ded37a1e995511bacc7e1ba57e331a8dd549ed27a2928a5e4fe527b4a08a4649e57ab25d84c625e563f0ef8375042c7ce4e9810a51b917645e963d5b6cd12367563f5b6963d5e2c9e25decb962f256db1ed87323f6964a57b82d2380977a22988a221495665948dba3078cae36b8d9e2838d023448c7631e963a2d687825b6947a0dd92d60a382c20ad8aee06383122ce8e8a0bc831e01594b605696315decfda1f4a1561b397770ef88bd5b9ccd284756db06b9f415b4caba5aecdae27c8d9d3dec09e0298af5042c10a3f6964a58f8f7a58c917645e82d63718b561cc87d285586ce5ae92d636e8c1e57f8cae810967e36b96222838a6e) (ReplayFast.packedGroup 6 0x28889ba4c388d210b93322b38ada3f081e62e989d20e146430b392e20d88b5652d817a06492c219093327ba82a24b546431ab90c24328dba4b5a1de4cb864221292d952dc3863ab81e63ec8ff62f2a0da2e5933282c842e4c340f30b3836243090ca2ef8bae2638a162f2903a3fd8ffa4b081e654a80f21aba0420e19f3a34093324b6817a206864611c8ff336e8c1d2c9c3da2d58a320628b264f082ce3fca41a04ca2620e18b9a2e88bca3fd831e1b3a03e82c8d025af8a923694ff32d582ce0628a325b28bae2f28ff6079831e1b39ffa52d96be340a2292c9c18a0f683622c99fda90681323fca422898ca322d58eae5e2a41639e8d02087864e8da4ff30d8818a3fca0420e182ce4ee4ff328c8b563aa8eae079978a3fc8fb239e8ff6340821e2f2864e2e58da6367a0b22a48c8e59ca2624fa5fdb2d58362901818a28c940248d92320b383863ab81e65e28fb23fd8d022f2a0da2e597ae277a0b2241976658c8cd236e932e3079fda59d4b270f683620628a322d58dda9038b26374a41a04ca416908c38e907c81a838641728c8eae079978a3ec8e7a3fd8d020878bca1938b9682ca415906c9c22a4a411905cda63678a9230f921a4858c1d2c9cb2637597e231d8d9e366864e2a4a41204c836626d821e2bd8e6e39e81e6400a0428369681904e3f20de640f2d58362901818a28c940248d92320b383860798ff683697ae36e9632307932e3749675901ca322eb8bca3fd81e60c7a405902cb9a2f26407263a047062a04526fc8e610b836626f45e319584e617864033fd9f795e2ceae0798fb23fd978982ac18682a5faf095825236b49ab5a9932e581426f09b83e2382966e583932e5ab426f0f8826e3828e025c89e825d446b30a88fd509bc3e20f58e0a4f782ce3828e025d48bae2d596ae0d8a40256386b27eb826e5c38a3a2f28ff6079831e0e28386206817a11686463408d1a81d973509bce0a38097521ac82ce2eb8b562aba4065cd960e2638a161e98bca1158ff63fe8ffe03681e63e68e920e19e0a05e828e09b89aa10e5faf38297427eb970e28e88d681282a25835faf3828e027eb9751901c90e06f640338296ae38097522eb903a28e9fae5c35e6f04c9e6d7ebc6d22ab9fad8a8c7a68a841a70698eed464ca4646463ff05ea0a909cc13209c63fb88991e98fdc5326d263f3271a1ef028a1ed55ac82e55a63ef1ff880657f63eb3d68ee5248c9222ce504340a90413a8cea2870427309a827205e8a0e27763e720996bd21dc8762209b658f8c17a78f63df21e9b956e3cc4a24041bf06f8d1a6e363db2428a1225263d73ee8eb60e163d320f958d78bc2ce78b83858f3c9b682063cb63d8221876e1da1dd556b20c95698f1c0ce0755a1f0629a1d81dca1281d63c32399f998efc92a7f763bb1ea8b0589ee27a27e63b729a8be18ecc1720dd63af2ab8dad4e3c7961e887aa4e35ff72429ff58eac8d68e96383263a3818e9cb4a2ec8ad98c8df9a8a382be8c863a33749f597fdc18a2639ff58e7c57206c639b0b987c20d5537f061818a4df63972a098f9396d4f6396494724289453e8c45a13449af29381363e889ad8e4cd1a2805ff70e49ff68e0638f2879e458e2c65e087638776a89a2678638328789dd8dfca422639fa525ecb7a2438a7625e530323393018deca8254c637729082253e8c21e39f8fa1578c7a61e695e18dcce6e087636f2da95ea8c7636b32b8d9d7d7c1e67d7636720c95818d8c1560be49af293813633a89ad2c3cbbe263818a287a2a60e18b0e3f78ea58d7c98e03c635b41a80b2090635706283867fd94b5894c1628395af31b1a25154ac98e0c78ba62c395296abdaae7029d3e1c79af18d4cc7e136634f3048dd68a4634b3038c1633663473028c1233653b34ec8cd988fcc12233a23d2bfcc062bf634300781758cfc1268cec0ba075434b0af9f9a0f687ce0d2810e023a28d8cdc7321b2a3298ccc7321ad88c1816c0a6816632f23da082028837d8cac3ea2304fa73e982218c9c126075632302683798c7df8e89a631b259907e23e631724588458c4c40a10485798c3d6ea20e96894ebd32e4eb5ce373b871a738630b2c9a3072ca87797a9c9627a963031b088c16e4db926a8830661a42ef1db877e0bb87018bfc56e06c62fb312809a24062f70b3a0ad8bccb6e5b947373c9873506cc12a05d41ab06a81b18bbc46613662eb5ba883e57362e7314a0c58b8c6c236962df20fa1c18b6c6c222d62c34f0a2c220f93898b0d2864f0a2c24e262d7061865608762d31ab88bd8b3c7821dc627f29ea27d464ca165cb42f30ea83ae04982f1463d18e464805580ec98280e897d8b2ca02282890e2b262c728e93098b0c3628afc1860e360570a3830681562bb1e996458adca560378bae11562b320b88265995cf773d94918abcd0652d62ab00780220754eeb2de8a763ba62a7263818a0e19ff627762a32ec9f458a7c2b60b080550aac8260b3a1c278a82a98a6d43e54c818a4a9612b)))) (q (q (q (ReplayFast.packedGroup 6 0xd8a42e0e18e920628ffe5dca0d65f34ba703c8ba636d94392e9cba20e08bc207a83f603c8b5a2e98db649c92765e58b26908846e5f74ba70b38a9290a89be49ca42278a8ba5480d206480959230786ae8779f0d2d4cb5211b4ba723988ee10b8b6e7f4828e0ad93024da830d11bca56062846d2e8c3822f081ea0fd80f24f091ce47196f62d6a4325af8b868e296f22978db65b7a0da2e896ce78f890e299817a82f8ba58e2cb862a4a38a1a164334f08b5a0b380f25bd8a560378db65b7a0da3ff8e920c382a257f5673037967248e959d88aca5e295979182fc0da88a4ba33fd82ce2e895828ff881a1f4a0bd90bc3620b38b5a0e1818a5dc97ce037830e0a89639542cb22542642b2dc8a9233288e625d8b2e1f48dfd907c7be83c63e3908a3e2907642390897dd909e0425a46423062a41f0d883860b39439905d2fa3839341903cc7e34961639038a5e5cda1625d0640f5cb973e8f5ca32858e3fe85863c35fda3c25e549e3062a3d6278446f242846d8ffca3257846b31e286b18eac2a27ba60f73ff82a283d506328c818a2d48bb62428ff611b831e418639b28c97d98e4cbb628c97718e2ccaa3728dfe22b8dad8daccce37f597b15599798bccdca37f62cf014802e0b1626311784d9695ccb237f4ba30c781e606483862e8979d64bd92e0819a5588accd6261614f78f860a09b5fab39b8b9a7ea4ba70b3900a39f8ffe3a48ba60c660df31289b97d3c03e01288ce07589fd578c31e079818a4f8c3920e38b167d353ab0b383914e4cb564f8478f57893921e393a982ccc7637560ab061a389815c0968e74ae72d58ae5596c83e5965a531978186694603f2468c1d7f9c33213656ff28c96fd4b9dfe64b98a5e5c25fe72958a524bd5fdb2a489b97efcbaa2b6577b33489755b5c10a83755c32468c8926fca6626f552b0a39ee952dcf764074bbf0628bbd40ec4660bb4bbf80f8b162794ba7815830d178c36282a426f299a08d03cce0238280f25d480f20f68e0250d82ce09b93422e996f20d885e22838a4a29597c25e4923278f890e26fa08e552817a34083863ab8efe1cc8642575931218288b5178ce0203c96f20f694362ef968e17897c22eb903a48e95d5178c0f238083da09b93425bc8bbe5a38ba63829232178923b21287b682f45e35bc836250d82ce575818620f83866ba8eae39e8efe178523305c89c2299a411178d5d650d954a17886565e490c303782212efcbc24cba14d178ca6626fa08e5b595c23b48d021784ba70f680f209b8e0250d93425f68ba60d896f12e9c18a28c82ce2d5a4060e197c23aa81e611b8e923fd890a83697925fc842e594828e2b9c7a678249d32eb903903cce0a09b80f24be91f2376a11227497362c997222928e0a03c89d25cd96ae09b83822f083f62d597222eb8bca3fd8ffa0798ca62b9970e5c8a3228ea97412b9c36289f9fc28ff958d274ce0a03c96ae0d8826e4be83822f083f62d58a32062a4065c8a41a04c815a05c83661438ae681083860e3966e2c5881a20f958e2748ff6402831e39f89e60878d02193845a18e49d328c8e0a83697427e688e623489d25c34ae7079846e3fd890a836970e10b9741274c90a28c8e0a2d58bca8368b965d0a0b22dd8fae3da894a036a39911bceae0798fb23fd977a27740f309b80f211b90ca430932a2c983da09b846e4a182ce03c932a4b890c24328b564c78bae2b98a0e8258c1e36e89d12b9cbca3fd81e6810a1c290792d9274d2d68a8933111bc0f20f6846e4f091c647396ce2c982ce5b38b565b28bae2928bca3fd8ffe0798e922749666838881a21283920619581274dfbe83280de560a27e5af446f03c83da2d58362274a41a04c816e05681720d9850e2e982ce11b8a0e2f18a5626e88d23128ae62b48ada23f8fc23f381e638e83867ce817a07f81862069fc20c6a2ce56f4ae78818ae68258c1e485842e4934ba750490e24378b2729ba06a8259f6511bc3622c9817a0618bbe48e923e56f86ae2e9a0427ce967a20682fa1dc86361d5846e58b4ba70798ff68368ba52efd21e29ba06a825a39231291563074ba75f3923a48f95be36e8c1e1b3a1de8da4b270b383863ab81e639e8ff60878216836864e0378ae64878a6e81a8da636b8c4a346a1ea44c86564554ae75dc842e5f349d32b98a0e2928a565e9940248d92325d9a096274a08e307952e30f9fe636b4ae72c9817a0618ae650490e2437938a1ab8d1a282891a3078c3e3674ae70d882ce2e9a0427ce881a2ef8bae838967a55c9fc21dc96721e08ae52efe0e259d4ba72d58eaa0798e923fd8bca2eb97a67f096325d987a679a4b270d88b562c994022eb8bca3fd81e6810838e90793b92c9cb560b383860798ff62f2a0da2eb97ae5e996321e99e2e03680de8bc9765274c9d205e818678e8d1a56c49d30b383620e18eae3bf86ce3348daa3408d1a56c864320f85e103cc3da09b8b562ef8b264b892860d882ce03c931e906815a05c836614386422838bc6) (ReplayFast.packedGroup 6 0x7fecd8225093097f4d7566018e0e6005fbf5d49f933818e0a5ff5f2f85780ed7bce1be109467b591867a5b84bf3753821d101c4e27bc84522fc84057c3c12e1425c130f99fa10bcc3660bc579f7dd83be51e82ea5e7597302b805e07b80e559ecc2631789423598c99463cc2a41a88da3dd8ed544bcc3a3af8f7659e842944ac12e186851143cc0ba044802207745471519971412c85e0ea42bb7c382b90d7c2d670442bb0f687d623086b60f687d62308db20dc82ba22e83764129ee60ac8b8e899912a0d7900e0b788520e9835a04980ba130838e372918e08690f2455917644b91c5463d18e7cb91be46d86857cbdf2e1a1914e44b916d7cbd15245c912f13988021b79c8d0d7c7d622e88c21a7835d44ac3da1f588c236c83720aea20a7b9837622e912a0d78606212950e547954a5459c061b78d3e6e1435f0d7886d44acb8e1f583da89982de0e9835a02e8126130838e372912a44c821944ad12a44b8eed7c3c3da41843530f687ba0d4598f58fa0220e9491f27e8a0224781d565ec0b6169844d151d97a663854215199e9663d97a672855a80a597b157856215299c165cd98e65e9972159a02965ec55265e598f6fb998e1539c254e3c8724e393d97bec3ba561469b1a6a1de3675e3f0c781e68115e2b2ee8bae8225e1b296a0fd430ca564305cf7292a06683257cf04287dd5e7e12a58f82c20bc578b0f09f915a0cff62c2567f0f083a959ec2a223755930178c26268930324f88d9418c7d28884f5f07a92e65c18a5a5d1438f1f589a50d7c35e1309f2d0c3c362209838d089c2260e181ea03c83820c383da3d78db641897428368a5e5d4506329b960a8258c0e00aa06a23fa27e4184f5f0f69755089c30e0f68f5e3fd81e64c0a0425648b8e4028e7e3fe8ca60e181ea36d9232548960a59b82e61f2967a4b9822559ecdce7be42275d486725d09eea2e9828e2348356036a002089560b4878b25564d17e2c0c2e63738b014c0c30e0f696ad3d7c30e0f68bc703c97550e1d3020c3838628c95925e296822f188260d88a5e2958a3259ea3925f6960a33281e659f963a3d7864e1fe8786227578b4c0830e0e18a322958a5e3fd81e65e2a04259ed7725f6967a3329f2d5e2c3865a0ca325b355930f697352c0c7ca8a143874c083862c0a0da36d97cd2c0c30e0f683864c08ff60798b02810973659e8e0e7cb8cce5f64b030e196cd248d6ce20997350e1c30e0f693020628db60e1a0da5b789222c28b522c08d025e09592858967338397f1564ca923328d990e1c18a4c0830e0f68ff607995e220695920d8a04217888260e1966e56382ca37387ca59c55933fd95e20c383da564a3665ab55933fd830e0f695e24c095921f28dce20682e659cc45a1df4923209883a5d0892259b4b0b0e4838e2c2a4092efc31e0798bbd248c7ca373881a0b9877e2e39f9a0af83561198921564e2b25ab4b033ab978a3ec8b0227953030c380f25bd959228c9301564c0f25f7530303c83da56493023fda0da2d4a3c14c0c18a0d893020e3559357893032099755418de3e2999f4e1a1803a01181d53bfc7321f74e53286a2ad321e2b273d4ba72d09fbd289cb4685047071da860e1c1851124bca2624b4b9f28a8b9d2e8ca2a7fe49bf2d39e19190ca12321446f2f0a25910bce5237f430f0e08bc207a83f603c8ba22e9830e50e9436297842e0798ff68368db6508442f07aa0428b0923a4ee430f2e98ba20e08bc207a83f621c830e10b8db611b8eae0798efe3fd89be78f826e48c817a3cd8d023b486424188a5e575a14e18c92031f488b5418ca6609b9e3e83697f2571867285386327479c861f99d0926fc9be297a39926fc1e63fd8eae3ec8b5a8369f7a5fc97ce2e5818a5e2979e3568d4a34f95c6335869e74c446f0b38362178a0420e1817a0629e3e59e923a56f442f0c383822f081ea0fd8b5a2e98ba203c9806297a3e23aa8eae0798e923ec8ff68369f7a5fd8b9610b89be0a397de5959e0a062979e1e295da48e96910c3c3822f081ea0fd8b5a0b38ba62e8887288a906236d93023aa8eae0798e9239e8ff683697825fc80de11b830e5f3828e48c92023b4530388a8db6178a042870967220693021ef936a3738bc236ca3aa0bb97f249395c611c82194dad23a55953032d682ce5a095ee83da0d9418c0f25e580de2e9980688a83822f081ea0fd8b5a0b38ba24188eaa3ab846e3a48e7a5f7830e48c828e553920319ca0520895063178a42648e95d92e9cba20d883822f081ea0fd80f22e9906250e90e243794222d08b268e294124fa818a11b838e810a2c220693ba1ef8771418cba62e883822f081ea0fd887203c8b5a906836605c816e3b490622a49fda88188d24808cca3d2a38a59f86fa7a1917646588ae1e29aad480d7f64da880a7ef5063906816e04c8b5a0b3906236c88fe81a89ba4c08a0e3ab81e639e8ff68b5a0da480846e5f3506303c927249d97f65e58b262ea90625f7536b178a42289f95d94c0c2ce)) (q (ReplayFast.packedGroup 6 0x4dc843f0b49e123cc843e61f94796edd54e5528e025514fa70378fa679a5b936ed9bb26e4a2661f75b936ed95226ec9b3a1e087c21d887665538e064dc95226e49e5224198fa283954a7aaa3962ac8a9a54995324a9952e19780de063898e0889f1e2775b9354ea02e54382a25529eaa2ac8a9a54992a66e4952d80bd5222f7950e2068f8a79ec3c250f5bb75489f326ecc7d21f19b3a163885d6e4c0de7fa5b872eb8bc96cedb3a1f487c66e19d920f088616e1db3a1f494fa5519522383954a33386a6367913244d8d161a15b5b0a89b5736d95396ced4fa6ce954e6d59f325485b5704287b62149b53545943e4cb951d6cedb466ce95216d1c7322299fa16cec81a21ca2661f78856543954e4dc943e5478e063e282aa552953a7aa98fa5498ab203792a56cac0ae24f80e65568ca1247c91e0785b1726d9ea5114e2be114a3dd6a8cc4280b50f331780b616f9cc5114c45243c853a145984a8b99b996a5c30601880e964ecc5e64e59673168c9a658d01a13885c241a593b326a13e7984f731459939114cc3243c852614ea2be145a3de6129b6602584a212984aa11e9b8a6179ba26cd806a24f80b2317995a16f9a16049823205d89924c08f723df8f8213890263938452327879a03a595b317893e01a8c32463906a33aa151654c51659a440709e840543ce2be43c9b15653c0b27e0593b311a0c5616cc5e02da159613c966564e0aa04450f31458f671d38c4e7a1a0c601680a60228f6643c984e12a847a12895926d69aa26ec985a6ed9b926ce840204788c631780b203a8e3e1388e16114827a1ce9e7a6e1559314f9a966d49b566d19b2a24f95920c180b2604cf8239380e93d9d93a3d9996a658981212a847a1288c32659994e656893e31780b20c180ea3908e4e3dd8fee2368cea326584b612995e654853a65a63df6c59b2614e9b1d8afe2be157a3f58afdb5a14a9ba5655e2662b2512f407902644b8e4a03a586b3179cc5613d86a14f984d616dbb624f9bb1612d84a6d685366e9584b159853e6d257bb24981115d9d7665ee9b5a1479ba55eec5521499b495d9db3e6dd853a6d950f343c855614f9b3d43cdb5a1489b753d9d95665a8526654489f8afa3e28f7931e89994025b2889e5318e0a0aa97ba0379eaa5d9489f38297ba0f0a3de4c7a42656c865e90294021ea96ca208a01a5d980de38197c22f6a1362ca8bde5e983a6283818e43c8222614985a39d8e7a1288e923d9984a58c830a1cb889d909e4260f0a3e1909d6ca89ca40a50087aa376887258c87de908c7fa6e263df382a3de5ee640b0f1a3e338297b98f7de4e8afce065f04f633d8889d054c8260d8815182ae28e23d602717ea3c54f8c3de8574fab3ea8ea64f85ff32e19ff1540cb8637387c682e436f7f78112020836d2ddc0de28a82150d5d4562ce42bf0af8b760d54273242898e09c9e45071c90a28a89e5068e26659295020af9642071950245e917606892d5071c1c6540828e28c9ee9071c1c658e550351e95028999f89540c3b60b787da54046ef0af9e55071d17a45d83b60b783a6071a0263bb83b60b783a6074a2660ed9f7651e885e1bb9f89819c82e20e96a5178ccd68f742db0b698f682a44fb1788a4a819434f15598e10b6c8328af415f22784fa60f41531e782a22c140ff0fa9fa103dcb8e054815e0d380f603f8eee0b695010d3c34e0d663df2e18985851c9f234b476f105840e1db530330a930140ccc6233985c28514bef1389e9a7988bee40c63c372c9c6a16f9a818e6c3b60e95cc7113a13e325589f731893e627582301a98218e4c8e626e638b05ca419809c2e2809404700e8046077556b0b7a0bd51cc66a42e544b058850d511d56a51294722089445512c81e20a944913dc4f6052612324fa12155ac82655a556f55d944e20e956d216c2e60b788598dcc28e8d9cb6285062d703782a98b4e2d22e49dba34e9dbd8b4ddc27728d667734fe38b490563f89c818b4dbe670985266f343470a394790cbc3460cb8b398b0c5aa34342f302482f18acc3be22e62af214a2d122cc8520ef88b18a1c6c28ca622b2a09fb5888cb7e882c3c22f661bf0bd967d868c2d21e68311846c322837c27e0b1507f2a6a0de846487b41fa31d21de3de21e88766e2618f19f8f0a53da1754b1d2c640c6163265893a236615f2e08be17f4c7ea6e587e21fb9b497efdfd27e4df927ef8e025d247eb1f887ea6d35f8b595960e382964965be18e10a580b6029f8a159853a65b5aff351a1a101ec07a01d807e6bf407b6ac807a7065ef301a9ef20394ef70489ed20668e6a3bd614f30b8429101c7421014efb3b98efa851c44e00384f1850c7928515e6b2d89e6983fcbae2929f7983dc17258f60d73468da5832c0ba5375a9f6a799826de60bf0ee83a5618c9922b488d68cb98612efc18a2efa3717fadfea28942a709e82a5822e02a80e8ac981ac9122606053012802e05d6047011802a05d6043312a02d80acb862df8ac9800c03601081dd) (ReplayFast.packedGroup 6 0x56c9aea0b59d5e466410748f8a0e2888a3247f920e04190b9643c152438590705480524389d5e0ed86fe466917a1e186de1f69b79054cc1a3048c0a054a222086990656c926e47f9eea0a89179641c152888925d609c2f6012803e89c81de0e9568336d9245481de5e8f6438748f804a00f81ea28c818a2d48386076a0da68692062a4924559fca166e1415344795b22d3815245e55c72df990d2abcaae75155b336d925155ccdb6490554b0378311551ca9a881553b0fa967e58f83a6214823653755338afa3dd54bccde30d8cf279fa11d549c18a56f55234d094ea06297d92fccbf22f2551f57388225ba54178ba94e14e2dd4e430513303c945d3f4cfd25d450631e99f453f4d4ea20996f13c6c2ce44c4ec322d88c208e86ef0e7861a8ce43cb26da0a90d1c3be06b42b30f295c906bc34606b82b2214a1a906bc1ae2148db657641af06b88520ac95d506bc34621495ce57181ae38095d906bc8520d195ce06b92c229795662ea8b42214884e55c8bca3ff8e920ae947a4e2828e0b4a0e90d1e01a0d18852567434721483463c895d90d1c8520ac95d606b92c21bb8f1a56ca24a4e280de0d18ec13c6c8523c6a24a4e24f1b213885255c8dc60ac95d632481ae4b08a5a1bb8b462b382d2037941656f8a6a2f746ef7e8885257143172d1831628942b30ac83d284d82b20f486ee0e98e272ca8f191bbc1ae214a0020aca2660f49fa284a433f049a342537431324288d6263a3da7ca89dd0acc3be214958241883120b7a39a1bb884e51e963e02482b20499f7288e8dbe3018c0e30f8dd601580ba03380d22ce833e13543134188852573947a0a3884e214881a55c95da4e28b561e682d20c48e8a3ca9e125594b1f3338d9d09cca122428ace2ec88d63898fd22c78f9a3e18fb209c41af1b281ad0f2ce0257541af06b83ca23088521cc91564569f41543c85686f543f03795453b4cdce1f18ed14e4cdce33387c637f53730ee9f6d3c9c8d66094ed32dfa369341c60a1b64b830b7a39910fc43e2e08ed25498b7a7aa954a3818f1a5484b832e0950e3b4843e34183c25a0943e03782aa5474d0710f93925434b8334193723b48dda10f8b828928bd25488f268de9549543c43e7e88d063b4a2662f7937254e95322a18a6a2a092a654b954a037a0d23b04d0710fa2665438d064dc550f10f8a0e28a96822f74d0710f8d065a09fa22428ed24a9953a79393b6552952e324a276543568310f83e64a94d073b4843e5539e7a341554f0378b5e0b3a01e3789515341c0de2428ed22d78d063eb8f6a253894a324954a10f9fa25a088d654e4d07242943e10f8bda2ca8ed2376967e0e9817a27789e6263968234194fa214954d341cd06552568310fa12654b554f7c9952109ce3da03682713b4ced255355471e79b9154dc79e0a89e09546cb6264155170628a2a24282ce7f39e6944dcb7a3c643970b38186786839544ccb62037a01d3b4c43e2dfa20a50fa2663b495193e3c39e0784ed33c8843f3e3843e5458ed22e38fd644d91321a14f8f54595463b482ba3e39521545df325488ed20f69f326ed9521544cfd61a14b530628b528ff96813f5cdca32a8dfd3ccc3e22304ed35518ed25488f327cc8e0e4dc953a55295125439b5a3f592a67baa0f228c8b86332908254c4fd710f93725439b5a3f5943e1e783ba908951d3f5d372543879e3f59539544ced25489372383954a3cc953a54d9f3210f88d25448baa543879e6d6a04a2b78fce38ea1420c495160b28dce3ce952683c8a2282f81ba54c55133b495223cc951250f4f3336d9f313b4c8726a78ed236d9a9e0ef9b561ce8f325435a9f6d59bb64dc950e6d6950e1e2843e1ce951e1b79a9d6edc43e23086ce6ed5b575459b56403943d1ddc7021dd60f34a98a565495b576d59545786d8f67865b5710f951684f9b5654e8db683c94fa54793728b78eaa3a49372553950e2b9828e03c83716d5db566ed613f21c8ad23b4937210f88ba206951e0d8a26e543602f79f842573dcbae73d530301a93017fdc03e01482fe8a44f631e48f6279a4a972a589c1794dc5269385be7204643235864178bc0860b15bb30b49e696e4c2a27fa5b5351e886d6d1c33e0ca8b396ceca7a823598f58f998e61fc0920dc53930fa9521414c2a24e44eff3ffa0fd0c5c80e0c54e8f0d89e2d10fc43e3a38efe1ed87c65489f26414a1be50f58672a698f9414cefe1ed87c23a387825489eaa4148b6a54450534dc82ce54895260e0990e2f498662838a824a990528a6888a3e94eff3a3a2663bf481f20795613bfcefe3a38b7e882943e3bf87d2546d52236d95134dc950e54e951e4dbcb4e05450534a9952654b9ff654c4eff3a387de03f8efd3c9ce065534e8f4db95227cc87c61f69372551950e545951e7cc9b5a2d6a1423a38f26414536f10f810a1f487b66ed86ce5dd8f336d4954d10fdb3a6ec9b9204287ce1ed9b46553858e206878221b8f324db95125468b6610f4f331e08b56545951e))) (q (q (ReplayFast.packedGroup 6 0x7b8c61a7c35e2b1869e297b6c6127c35077259907579fc5b61a0474316a874179ecd4633789a233d5e2f168a18178ac39e21947431d08c621124e633e08e620535e1b52d8c99784cc5e65e5e0f30b9d4f3178c99751c00e04e5c8b16aa1890cec33a78b518f24f918d721c57e10f5bb702d85d21114fbf1868f8d298c8da3ef8a616eccc6285d9b938fa8d0d6e1c9d66e0e1763b88e6a06659cb14799e9666d9ca6e0999a14e99c16e0c56614f9c81672d9ca722853674454833168066250948261e5b7b68797216d6c0ca0755b573018d255d8ca5629797616bac03e01281d56a7cb4273d575f2d19ed91d8c7621d98b394c1d75e2938a464c1575f4bf8a5e5d75a1f22797c558ac39e22a8602219561b2c2821d4b3d62a5868a424b35a1b00d80420755a133309fbd665c72a6b25507109910a76c44f333985c2862950613c59371f186f9642d90a74d8d6274e590b34f8d4a74c51530ef927944ec0de63f509324f9909198c66247a913a19990a9198c662454865e42e4663198867642448df24f88dd1fac12608d89f203387e9646cc26316904e7f88c993bdc5ce3bd556f511956d643c2127fe518f01a918d24bc90a24b505b01f9059641c05e86658272d9a1a11bbc12e1bb487b2da8879608cc3285850ef14990ed2d4cbae2d4580b03698215dec22a8cf567f88f8105571e246041521f487810555ccb668ee49af19c89ad551c55e87e492f2d1892d49fcbb2841527b7d38105400cb5a7824b0b39b8e7a07990022c2524b381960d48fc546488c58a10f4e2f2228e2d401cc2e01d94821074e9b30a89a24018d6a3a68cfd416cc3a416842547fc85e0d1886d445c00e001a1c661e510b30d987943bc59a048a1b1371ca164c84dab49e927e5098a4e4fd4bbb30da11d277c9de16a85a664d49df66585b664647e3188a1650fbc67e7b084490e1c3ee0e1410704191cd1eecb8626043f30efa1290e1cab28574107041911506bc3f27e84107277810606b82d71b382733f6a32906bd25e041827206b89de48f8b5603c82d610f90e2277804a48f82d61438452277838248f804a00f838648da2260769a1e43243870d8a40659f90ca3fd9f5e59742d71b0910a56188be48d90ca2068775041e25a277810603fa23909cc272899a25909cc1ae277923e0e182721eea21243242731f88b560f688ca7e68bba494919a4328dc60b5a22688d86d648d827248647e3892925d0e1c9de892925e00f81ae0e0804a07a81da34d88ca7e68362277923e2d5a4060e1818a0f680521c09a121f89a150e1d23e28c83828ff8ff6836838648841af447924a47f89de0ef923e0128c128ab963e1448d3243ba206551965e7be9ee21b581ae10f8daa13984b2552925e2859235552dcae72185426f65547881a2e281450ef30489de0efa2ae34c804a144963e23290ee5519fda81486c2230857e12c8d9d551c9de01283be8ab851251e91fe2ae910a1d3953b54c843d43bd0ee58f51ff27783be00f91fd492c9de00fa25a0fa911e47fcbda2f78b2a54e510711b925543bc02e0128c0a1b29ee27be944a0429eb210f88023f849df44189de55c90ee49751170419275277c9de441d26e041927642cce0647d49df47d95c64869e4e55191fe041923e27791161ea90b2284924942cd0b25459105492d0ca242909e4475117242922e42f9116284909d277cb62041923e0f098268828bde7e88b2a28383a605e89de48b90be5529249277c90a5de89de26392355dec7aa3eb8e924329bb246655c704195b356c91f6382925d56ce1124965573041a11155ac74e89a510b232817227150ef23288ce2de8aa65de509f0d882ce8a949e72e187d282e47eb18b81dd0b9db961fa9b81041d23e27982e604190e24978a3245ea3aa56c4fdf0d8a2f5041d0ca04187d27b84fab0f895852e2c21a491410704191f52d4cbb255c4b0f10f8a238879809223c21a45c42e70ae82e622389e6041923e306804a3048c0a00f90aa28890fe0b7a39a7dd81de18086320868b1e47a4a234788a3223283620b5883a6ba9f9a47642e704182e675791810b9c88e27982e67578a212bec10e3358b89288cc1a3048c0a462909e288923e28c881a00b80520128c1200f8cce78386ce4618b5243b885234c8d9d0b9c2e646647772eb898e28c8bba0d8818a3eaa4062be8fdd0b9c7d601482e63738775288c21a5a3488f279810648f8a222234acf36d9109288c7d6884488f3068c123028a224788db64768c1a3048c0a086a3fa475a2022238fc22e9488f36d91da2b3831e223817a55a90fe0d89e29288d1d288d821a47a49e789981062798f2288890fd279c10648f89e63c890ce2889f9e42a4a2336d91da2ec83620b38b0d279c362041923e288818a64195c63c890ce47a82ce28da0ae3ab8fb239e9e322794a236418b7e3c88a2242a59073c891d5279d1d224280de2798d5a08841532eea35d041c15204191ff89990e1288ca9e2f441074979906447990e20983623838106) (ReplayFast.packedGroup 6 0x8deda168de9b658eec1fa8de639b6a2952e6a1635f0199db275c9d0669e8c36226a35d8e0c3666b6637b1098ebe3c18c3a0199e7e1a3a36b2269d818d7c1fa1a3635b7c98612763484f21388b58d0c60a8cfcd9285162e717ca2e504fc05e07b813d786de1a4c0633702b81fe06662f725099658b9c56e83948db406901e1388f76113800223654b752da17d04fe176396813d8b8cc4e67262df18c839e5de62c72589ea18b0cc2e3179e0e406901e1388ebe113a2bf00098798a9cece3fba179416c9964164a5329497632929761371cdc64c5629b1648c5e3268fee3be56d308d96d22b2619f722a3ea8715e7f07e9e7d85ecd3a85e555b65c955a326612315a9e597d3c56a3cd4e632fb8eba10944f701c84f6236455701c85562688e627d34a532948a468b152ff30989a28484a534c58a524bf60a7046a19d4d8c7467e0534f4d393617aecb4e54d579b020837934ac9f234a576b5c5973a2359705526c4e27ae54530efa2ad4abc51605d528b829976a28f9799064d28a4ab818606492ed4a2d28a526818e513528f0a88b4e4f946675369452199928d8a5d72220996c98a4cc2661a44531149ba553edba653e9b1d89dd9ce89cdc0a1589d7d89bd8c281c6247709a23f1c39d5988ed70a235971988dc5ba72055270619525889c18e7ee5563217958e583966e5ab8836558477f374877d887c486368621310d843d880d68a4cb96e906ec10606e9ad259f61fb62b81ee69361df33980b231885c217d844d7f9c3367f9565b5968ec95fad7ea10f61a38688ead646cd3a64643cb02683c913ecbae13e61c7318a2c1237cc2a23744071c4840506bc1ae8cd61b30199ec97d3c9a27d346ef08e86ed608c06a6085b170269b15663c3be663586324998613b0c12e3b0512f01d912d03dc3d603d618f169a18d3a6c5563a6509f287909d616cc2e6164f1b28a8f194d3c7a21ea934d86ac9d61769bb1868cfb27ee619b59a9569860dfba7c78b75858c79e0c25fbb2639fb9857cd0236957b726897b5856c6ba10f5ffb2339ff9854cdce1f1a1d97cedf3a1e78eb12a2c1062a290557eeca127ee61430c7a38151ac9fe04143132d18a120c4536351a879e4d8613f1afa215849c89a75b60d7365923d657ca8283554fb158995d4a9c6be10f5083420865e19a94f9420d2a619492c103bcca255680ed332ccca420610b3328b8642055cf38395cd841cc7a34860f329a89f983ac40e10284c97d5c90a284831e7d552a319b86764a857eb1af97e9834dd8e7c95d3f74f9c5a1d29d6d828dcee74087467145c4f1a4843d073e0a207380555faccbe36b52530378a2a0884f6b7c482150d6dc4e5fa42e30b88359253e2ca2b041c72968b62037818a3c68d4a296890a0718fae3ee8f6a39f894e35f8221493d25249380551efc6961ef5b4b1419b491efc7be84260bf5fc8e025fd60bb1b088bd825cc7a34c5ffb2828105713d74238297f559cd6725d05bef0f08bdd553ca2a553598b6fb9c4e70885666625c4f15785626795bef67e9c3e1569dc5692c9b663e554b0ee81ba5528b327fe5a2f68b9a4a16f9c4d68bc5921669a2d6f0d5ce38295d9552c1ba0e9451b5529bc214a85196f0dbc270753f33f89c851b5e0966bc86d52c6c7a68a882a22c693f11b5e0ba7f386d56fac066579c0b231795e56f8dcba16d9a3966fd942606830666f5b2b01a9b293c4ce221a24beb39a8f112f9cbe62fa8d0d6f0d54a1479be9146dcae1469d09415c8ce27e81051b5e0961b5843e3f8cfe24159bc214785526f85bc36fb853a6f050573f89056157a29582ec6d68258523148843d73fe0ba73f99be15499d573fc5661539cfd82edcee673855675f60af8c394e1825cfaa0f89fda0dd604b10499ca1416037283a3a95d7cbb25d7601f10499ca1445ce330e996d6b5cda63198dad6b4c8ce7fe8105672cd1a041a1dd66dccae30759a766d99a66b559b773899a766987261c49ce5669dada1c29ad1666e096307452366699a666d852267259b76699cb615399b5669c552155852666960131699c457feca8a27f55132e395110ebe06e0eb5fef80d94ed7f6c12a1435fd332a86857f3cc4e8315f0b2358a3a812527f263927d6dfc64e08481fa64b5b43258a1ed596ce4a641556f7e8a2660b147e77c2a0fd0b9c2e67f49b7e1f99b4151dda1a1c05447511956e51d8836210948951dd65a51d452f14b9fce6f4853e65f5fcf158853266a452f67c9c3214b9cc17d7c28e55c494b2d88f6a3a4a012252423f18880ba27c823e7d05f4f30c80722365f4304b81dd7c5cd8e3648985615c9f22af5463017a359510c232537542b0329f153d5c52607e859a43b8f561a0493361589322d08b4e50a483b510883a5185b7f7f49b7d554c30636a483b20e883e5544b9f2e7a0ad1dfc4661df56631e996611b1c6c610f5cc71699c5d11cc0b631785a673142ef30784720bb5f336f3870e7235f2b16f85ce71c457b15e8f6e10f5f2715f8fe210f5f0f29a9fed)) (q (ReplayFast.packedGroup 6 0x1098ece3af8fee3c1a40a16385ae76999562498c9a3288c5637884761d79d81902c67e2268496760637b6c5849e76d9c7210985a63af8f0619f889a1319d8138cd23e13a849a639824e7c98082351843e70aa4228de9c72902a3c624989722599dca76d8e32783640b13a849a639923e7c9812a3519c2a9088d9e6c59db613184267608ebe2268f0619f858e144449b13a923e1268256093985d126c4ea7c9923e126a39b10f81b2020a2bf61d854a638449b90884ea145849a70998768af9a2616da40a7088c267c19c0a1259bbe85da39a3b5640b1279bbe863889a1319c098afc49a7098cde145a4227c9a37a6ef8c6216aa2164a6c61a7058e2e3428f173d68f15126c51690884ea48f929a1268d9e90298428af9a8671b9dc685d985a3b59ba62498ebe0d9a04201e95058afcc364088879610c5aa16d9a3121ec4264428076610a2be259a0822b2887a0d99fa190bcc5a3189c69902d23e145849a90298e26a19dc616d8c2e7c1849675f642b0d09ba57c1cc5a378889a7c18e2219f640b05a851630d9022109910a01da2be61080c261360ab22f92f5610d8420d9985d126db16126a0aa9029a8676ca42785d95f6109640b6c5a40730d9022109910a8afc07a0d99b9982ad8867189a3210985b63af8f0619f889a1319c59126db1612798d660c842616d8ebe3c1867e226849a632529b145a4227c9a0aa9019c6e16aa2161869da238b8f0a3c09e7253d8fe685c929a8af64078de9f2582adf2648f84ea05a85169088cde30da37a885858e1869ec2234a0aa8f7d0224428002300a1717b0cc367b04e3338c842582adc62621896682a9ffd8f1c0ba655d956044637b184a2157b0e37a40884264429d960008e2e7b0a171408ccde408637b718a3de717635f40884256bfc17210f44eb48f84ea05ca405550c5168de501730d9afd13ac4ea8de4bbb85e892624f954117dc92623e44eb13a85168d7a42240585f67739dc27729c2a30d8bba08489420198eca3b38ebe1a395e63928fee3c1888a2269c720398c9a1a09da676080aa315858e1d7847517dc51617d9c267089c1e250991917de42214585f676f9dc62508c2e86c8e3285f63bb184a3c5405c4ea145a35e036901611084d18d7dbe67449d16642952d550e042741501714584ea367923e55090167729a8a70aa1b202b81fa0198eca6ea8e4a09580e6249893e05a83662b29db68c7a081405e4228d79c266a19dc679f901686c635f908a35e7089a2679f8f068e6d02a413635f9088bba3af8f0679fa399550df265509c728d6c6128595543908851613a923e55085f67718c2e86c8ece3fba17e249893e8109db1550c4ea3679f266ef86129089f268d69c1616c95d517dc51654b44eb7c9923e04a84ea550a3ba17d9d0a7449d163508cde8d745f748f84ea550a3ba10f80b29088d467228ee239285f676f9c260848066039a3db249893a6a89db117dd23e7c98cde17da0e58eed23e145a3da7429be6744a3ba74563db02ca4228f69dce7709c2a08480662ee8eca3df8e4a60880e676d89266a863db72285aa3b584e23af8f021a082127078bba76f554348f84ea7c995426f99d128f6a3f71459fd98f8c99674163db7459d0a8eecd4254b5543550a37b901923d8dac21207e9a7d550c516908923e13a95427739dc270a9c7230d8212019868e126a369550d23e13a9f26145a42231c9bbe54b9c6d31cd0561048c72550635f17d8509351ddce1529c2913ac4ea351a40517dcc6216385f68625b933189b928625e8b337a19d351c0b26c59f261458d466f99d1601995063ae84e285da17269385d68d69d01351c5167a28d721459e8a351a35e6a29c2a169a3ea0199016541635f7228ed61388ebe3c08bba79f9a257a2ddce7099c8a01995f65414d471458d467069c2a30c8cde3009c89351c5167c980665418eba3af84e23c19c8a351a35a7694d4722285a219f44eb901851613a9e8a7149c6e71c8d468fd5e8b6c59f261269e8a6f99c2670a8d468f65e8b6c580665418ece2ff9e8a7419d127458c3a34f90957a2e42201995063b18e868d7a3ba69aa3e21c19a5e1c39a160a9884f0d99a0d0a9c3060a944eb7a29f2604a82368de9be67099c2a6ef8d46126861203384ea70281d6226884e56285b28d69c158dec5167a29b167c980665418ebe3c1a40a7149c6e71c8d468de640b14582367c9812a31c849a18480ce13a81d6213a40a7449d1634f952d908cd723569dcd902c6627c984125505e8b7a2a4077f69f258ffc72a8fedb0a0d99ba58fddc526ef9c6e71c9a322ee901679f63eb07e86818f8da7a6939a8a69da3df109901638b637b38b9c5e8d6c61a8855e8b1458d367a29bbe71b952e71c5e8b1458d366c5849a8d6a3da8d7a0d234d858e1098ebe3c19e8a02b8ece2ff8eca3928c3a019a3de1a080e273ba37a0c1a3818f7cd3607e909774490967455e8b69a9e8a69363db6f99c1a70a9c0a68981fa01a9e7e02b8f0a39180e20c19ab20d99b1d) (ReplayFast.packedGroup 6 0x7268cde16a8c627228efa86784e22ff8cf23c08cfa30c86822879d727a99d751e2cc46908840a1e291ea3078cba32d9ea27dc9fbe7e8884f0d9a2691e2cc461028da632b8cce30781068448a82478470772285aa7b146ef07e985d1a3da7607e98d1004c01208a44eb62498e243b9831091c1fa0c19a0d004c0968e7a422121847e3678012091824e16584ea10f8a021a3906e59a897d1a3e24e0059a7e3d59cad13ac89a378849a1218d9e11fa42214584ea19f887a1a38f0a116827223083da386968e36a8ca21e289264b34247908812605d851609198ca75e9d8275d9d7e72689420848c26167a17a3888681091cd9e908889a0918bde23097464bd971a29284ea76e424722680ce0498d9e90883660918de213a868e22d83be18981d51a3d2f65c6974e2929fb65d144eb9089dbe7709cae309859e7c142476379dba6c1830608492f60f69281004c486367847e025a39e908801205d812609385962268de225382462f6827280a974d091c12625383660fa8245004c486367847e025a39e90885160558012093849a165889a37884ea19f83663c288c2386974e328a02a2498bda2b245976329a6a75f8f5672644eb2268de219f82463c282723869e8e2b2449b6f8859e1669a89091c246581424f72c98de7718f566a04013367a422033849a230824e189942a6e2889a13a80125d344eb2268de213a9589004e02a0048dfd13adcb21679dc9126c0ce09386267ab424f367a42222d824e75e9d8275f9d6e7268cde1658e2e3c587ad093c89a5d442475d3a02a37f8dce5a38b361e2a05e4f5422b550824613a98ae48f843e0938da674281727449d1634f8cde6f9923e08a9a4e86a9c52126849e743449b7449d1630d9016741849a407a17a168c926810449b7449d1634f8c3640a909508ac08234f822a38c9d0676290467438926646424f48f84ea09198ae0209d127458d3e3379be609385a21269a4e1a38d9e74386ee0309c521769bb28b089ce2498abd1bbcc36613995674189268a984251a3db161279d069099c51168cc3626489b633da02e741449b13a824662b80ba48f824e0209d127458d3e6f98c366139d061098ece2ff9095091d54248f9afe13a9f2648f849a145a39a8af82466c7854a6e9449b1268da690884ea48f9f2610f85a27099876058808270a8cde707812a1a39a2608089d686a93164c89bbe2659e3a0309592706468f707868e6ef95ca318929a399468f707861239985b270586ee6c745a31268da6908923e2bf85a21c19dce7709a8a1a382466ea468f0808c364c5899676d9d8a772912271c8496760889a1a380760da9b0d1c1c49a2bf843e48f8162168923e90887062139dbe71b9a8631882026b8484f6108cde30d902e31c9d8a90b9022442800201d884e1a08f0a3c094f63f9a17234389d668c4c733378c72718a1aa69e502f30d9022109910a76a807640b4707168923e0208da6415a4227c9812a10480c2015870676f9a8616d887a18384967879da222d8fd11c1e406762870616d9a82566910a01d836a683559b3b3905b2ff904d1c1c70630d887a1839022442800200180764169f0621386821258f0286e9a69213c2022139a15416dd9e6a09b0622282020d9a0a921ed5aa4ae8a1e29095b678e95991c1cc3676e9a7e16d9f061259d75168d23e0208da69089f2604a822a1c19dce770887a71c8e3276d9d8a7729046249a2c21689da61bb9ba9411c22a0209ac138cc99641693162498a567ffa2665ec487b770a3ba6fb84967608ec238c470748f80827c9905608a8da6908812a1c1887a76295ca4119dc671ba2c22499ac37ffa32282055cb16a85b271786ee6cd504730d8cde762a42e02e822a04a8412408910a000807640b8e6618695ca07689ce34390463f994f63c0a17238b9c5d572c1d20bc906e6b09b06249a2c1399e33a39995a940bc36a6c0487b21e9db21098ebe3c18e2e76890071bb9ba521ec87a31c9c6276a85aa7b0861a8ce8e676fb902d1c1d23e08a8da6415a4227c9812a127a3ba6fb95ca16c87063998c3a1098c723b39dbe7718fee24da17d1c1c49648f9f2604a822a8ee8412020849e02e80568d78c5a40187060da9ebd401c0827dd82f275b81126be89261ca90058d7dd9e1bb9ba1572c6125754e6776a84963b09d7238cc89a4bd971a292974531ccc36337a35d2bfc49a90884ea63698e26398afe60c85b608089d61a08f0a3c09e72399910a00080060664aff13a923e2bf822e6174aff13aa42212698da63898e638c988610f8da6415923e7c98c726379016635812a8ee8612033841205a80561378afe63482ea22285b20ef95892bfc61203384121c1875e7af84768a78afd40bd2ba29295c9405c9364164e3330d8cde16aa3dd351cde2760449b550923e6bf849921ed01640b90361389e72109910a718800216bc5aa85c449b90884ea48f849a7739c2a35198e630d80820938e326a2a37a3679dca16b9c727848ed63af887916bc0c26139db6))))) (q (ReplayFast.packedGroup 6 0x228d9e148a422102878a09ca266251837a0dd8c4e7b983c23078b4e1918862374a00e2cca1d9251c03e041905629d9955191c94612686465624b4f04b80ba7ff9e42076478b12b84823678522908840a15588b62308ec220683da0ef9ffa313894e8b290161e2860e5fea2ba509460f4d08f165ef97d653987765bb455712b8482102837a0dd8c4e0cc9fbe36da2ce405434f1608012148822a0d385561f484da22d88c23cc8c4e183840a0ef8a7e7fe8c1e119886d155c34e00485560f883752a2c05e03945570d385823678012148a42208a82720de8c4e0da963e4d0866236f812e8ee8aee80e855627390210d3c582004a42208a834e2a28d9e148840a0de809e36d83767b9836a84683d60ee91268b38fd21a18512854858e117886276799da6349da27179d962bfc9a24634a8b0d3858236780122bf83750d3c34e160822a1028a8a2e18db236da05a7fca06a3eda2323074a8b0d385823678012148a42208a840a7a8855636c8db60de83760a38b4e899a2228b38a8a1a198c211f95c12d3c9ce90890221d0a2ca11f9e2a126434f08a8c4e0d38582367801208a840a7ef8b7a79081060de8c1e0daa0690d3c582367801208a85562739ea2367834e7ef45577a8906e2af9dba76a99e276f801624f85550d3cd9e90883760f08a8a11f834e4d04a8b14884da2d3866229fc12e8ee47435c6973e5c29f0a5d1458308a84b6160822a12c8f321d08cba3358cd208a8582311840a3888a7e0418c1d1d0c22a12c85823cc8741251d84271c85a66a24743004858207a822a12184b27a887422268c46908840a2518cce32d91ea3074947004858207a822a12184b27a887422268c8e9088a8a5c6970a3888a0e0de828e7efa1f6704972e251973d1d0c7426324a8b1608a8a277c22a274cc4627447436739cfe760a25e716805e7228e5a053434f1d0981e63898e60d398d66218cde30ca1c64109e79160c012148a42208a848612c85823338cd67a889de22d88c209c8aca40889ce41b8fbe6789dbe76a86622689315408dea22b290224c5930a4cd8a3a6789dbe2689da9408c74231bd81e0838015277e4222778b4e1d0821208189ce2af99e12d3d3164bd889a89749df60798e263298d622689a25c6474308199ee67a9e8a66446632d3981e07c9831160c22a12c84863118012148a42210286621609056388887222d88c20de9ee61d38c1e145934231b874227e8fbd160c22a004866212c8522277827222d912a25345231608521388cc4636f98fa7ef49df08a80121988c46102837a0278dbe7ef8aee0ad89de790810683049df8d18abe82493b228280ca84045570818555198c4b2311840a3698cd232b8cce198827222d8aba0de874e307858244a88ce282434f0d3981d1d0c9de19f8f0a53d87422d3c1fa0819929277c9de61082066394663369840a0de8376027874e307858236f81067fea1668a38a8207483f518ecb4e2ec80de190449b222a125004c01233d8229004ce22004822a367a422102848212b8c4e18e827223088b60ef83660f6849a405905645c9682495a036435449b3138482025a39e126812602e81da5de9ffe2439312259843a36f449b126863e0acc2b2574463b31384ae12080968e7840a213901604186624159ffa18e81d28f1950221850171a198c237f8b22322484f3138dbe7ef98fa7e8a1162134e2300484b608a401308a801233dc1627f34aff0f99fbd1e2dd8275f9c5a69a9d76337a1a9091d4f616b4013004824608a467b03281d9091c0968e7867a126863e9088246367824e4ae9fce145878a8da81fa2539a8a6a1a26664680de4e04247025a39e19e849a18fa42212c85962268afe4ae958a23083da0d993820919892638852633d4aff311867a7fe89d310299b519ec0968e7812605d85162bf867a1e2d89263898e663798861708ce2316905a3be467b0258afe367878a05ea39e9088e2209c87ce1cc87d21ed968e4d0821219e83660da8aee399a03a5b4467b51e8372229863a19994e65ef97fa50c96ee27495d1199cf1619e86653c5c0f253a4e670849b9d388c096049817610d8afe367878a145a4223888e321f18db6888a05a3f488627679da67688b367654e33899840a7dc87de7e898fa0d9a36e89a88ca255a00e3074e231029fbe36d8dfa37ba05a80ea08a4158c1e322891a41b9dba76f9dc276a8b3724f99192bfc4b21e2487b0e783f51e2c4da90880968e7812605d851621e878a23083660fa840a2cd8cfa36a9f722bf843a283906e82489f936accb633586862b2905533ec40a232a0c27a84aff10e8aca7199dbe7709cae76a8ce216a8afd33dd8926399886164867e3c28f0253d8c737a690312cdc09604981761e288c20f683be8e7851621e8c46908840a3348cae3338c1e43880526ba8702163923a19f8f0a53d8b361d080de432474363998ca621874262f4b37484918646891021fc91612bfcc32799478b025a39e05d85161e2887b908889a6329d8275f9c5a) (ReplayFast.packedGroup 1 0x58351c91e9155cda6004834f29b81062778d9d004c22a00485820d38d9e12b86463cc85561e2c3e60dd464712b8482)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,14317174956040),(4,16382662047793),(5,14315832778760),(6,7154040715702963204),(17,14179608895631),(30,13491067975685),(59,2165675696026820617),(60,21640823327),(61,4492423663213421197),(63,59091649),(65,105667),(66,50688564),(79,2002274928907523081),(80,529606906683235115471876),(84,28667451054618),(87,600638190227451559449),(100,3717733470827479055),(104,41759284),(105,1792492405291380711046),(106,3735817411837107844),(107,59081361),(108,7189454645172868),(110,26218151569),(111,16589228957329),(113,3981272690733585),(115,979322120102171023842948),(120,14179607584911),(121,211743),(134,15836140094577),(137,7223873149877777),(138,31990040636),(143,16452051345033),(144,10384339718376452),(145,27296543297030),(147,2142889765838665054257),(155,31998188233),(156,59081392),(169,4973983078089495044),(170,4261783715721736),(172,8742247062888494),(174,65372825),(175,14661984791688),(181,63292097),(182,1443442098927313420),(184,7612490269921415),(185,13080635981883),(186,25543392915),(187,2273063642776066678434),(188,6838846670842509),(190,6838365632402564),(194,19248976242696),(195,19662509981198),(196,2996110820121608),(197,785376304128700459016),(199,211791),(201,12528190827145),(203,16931614966425),(206,14593398482057),(207,3718155685171633805),(209,25954172462),(210,28641952409),(211,8495817014206524),(212,28639063705),(213,2272847611003360056452),(214,17072550674516),(215,1750392832942435871),(218,53578389),(219,7047889972957830),(225,32405533329),(226,19662099985430),(227,17144228184729),(228,19662099983374),(229,1043558275920834343441),(235,1792763079285815452804),(241,59063961),(242,14389265904269),(243,32405536401),(251,1034857392292956231719),(252,14594474848402),(257,13690644608068105),(263,20073078082052),(264,20285681063973),(265,39209687077),(266,20079522630148),(267,4494256552863166118),(270,28641167508),(271,88108),(273,20210785996294),(274,20217230548007),(275,20217228447238),(276,22858987565),(277,1750639122732821512),(280,16930540973703),(283,63014497),(284,2165675699791482383),(285,15829952974470),(294,13081413711921),(312,199463),(314,5374281875515793928),(315,10492234943715371),(316,3908494740427785),(317,1804118820301838858),(318,1750498179494460945),(320,10351841726713381),(321,45701291),(322,23399061130),(323,45176458),(324,45700746),(326,7330466882428973),(328,46224524),(331,6696735056362541),(337,23665383469),(341,16593383880753),(350,23666968716),(352,4330329808329269805),(357,1700167908069624279089),(360,27432131145),(363,20218437193222),(376,17139119787144),(381,15695472822345),(387,600762478179997234464080446),(398,1534008739905151500),(400,850138490570293909512),(408,5005819832721937),(409,297648031375260886942126727694),(414,7258858632322698),(417,33480606882),(419,3427741251824280081),(422,4349648509234666146),(428,3418732644023833),(433,32392946220),(437,63275665),(441,4902736579635454472),(442,32125832847),(443,5638853448966671),(444,47802021),(445,47801991),(446,93363),(447,47802002),(448,91794),(449,2021522502998576649),(460,55673529),(461,14675738578405396),(464,1135437817468835931914260),(467,45173397),(470,48588439),(472,14870032249527),(475,25549696675),(476,16587347816623),(477,1750181520551460369),(479,15899748822678),(482,59056780),(483,6767926818668601),(491,25166254494254),(494,8776878598490248),(495,17137101790893),(504,62740111),(505,21384796582417),(506,16452050296461),(508,4261440124643871),(514,174879),(515,174873),(519,3429003009867935285),(526,6415534132065844),(529,16933632445590),(531,4476029124239235721),(534,13219820810903),(541,13081442861121),(542,4041993812634050703),(547,4331563746012775476),(551,27412174913),(556,13287601299103),(566,3331478297622112132135),(567,11406963394220548),(568,11406619798702596),(571,55939717),(572,28507738309),(573,14595962014340),(574,15695473642116),(575,15696547383940),(576,15696548432516),(583,4294757173084364426),(584,14182002490911),(586,28494080647),(587,3981685824983572),(588,17072550654041),(594,7586881547922321928),(595,4331844944100663438),(596,3027448872040131490312),(598,59085457),(606,15489718126728),(607,15970888681608),(610,8177092718027320),(617,17144228180121),(618,4330219371822607903),(619,2038869295147262478),(620,3805764098757132),(623,3242806748915720),(628,32407651493),(630,21222944303),(632,1016014860589587770385),(633,33484804801),(637,32130567823),(648,22860077101),(649,23376050819604),(660,8458294955917905),(664,529828845200978394488836),(668,27836909713),(671,11773486375055),(674,9293624184672774),(677,27567399564),(683,17143548970641),(691,17137363626014),(694,23376993233476),(695,11969020535539732),(696,23376993233428),(697,5048295564588626452),(702,33473005209),(703,1967268544431004169),(704,33468270233),(705,1587452352362197524),(706,9612010123181582),(707,23130097804),(710,2183407727965137433),(711,33483513008),(713,16589230802082),(717,3912969835796489),(724,17141265644109),(733,4902700979855825932),(736,41759374),(738,2217760637960831452244),(740,15958114345532),(743,1089945952003782355985),(744,6026877271229082641),(745,45659499076),(749,24202299085329),(750,446152488316139550481138606089),(751,1984404021099373068),(753,8738940052078623),(754,24202299093072),(757,30254932128),(761,12885191690591278),(762,156431),(763,26737793322511),(764,896327513966534466572),(765,201485),(766,3242810910452756),(767,208749),(768,10387101005170732),(795,1921438694585865085448),(796,13706939178440231),(801,24469078591),(808,24755147166280),(809,213845),(816,33481393314),(818,8777499089408708),(829,43328141),(830,31326309029),(833,4331877925146140815),(842,8460704181212815),(849,8386541210096188),(874,2300951482741428405392),(881,2217327442460668109328),(901,7009925527627107332),(902,203625),(903,7081983121665035268),(905,59081367),(906,25819962423),(907,10703760611107372),(908,600753273689304984996629133),(909,8738254618161215),(910,221977),(913,203529),(914,207625),(916,11759356201950734),(917,33345866389),(919,207629),(920,2430751112710671),(921,7329352576672265),(922,207631),(926,217873),(927,221969),(929,204565),(931,1587346799245663240),(932,215833),(934,3842323395142157),(935,266379987861218873837889553),(936,24266312269337),(940,10102389892739120),(941,221983),(943,201509),(948,33483506359),(950,19662509981206),(954,15973171958408),(955,6836921314907270),(957,2002345645007969798),(958,7317582353863300647),(959,28875219546641),(964,12709263508266000),(965,8455334375252065),(966,3664613341934097),(967,10387032285695022),(968,65389249),(969,1549749397164411139404305),(970,211767),(972,25952346257),(973,32123213455),(974,17144230548152),(975,1893767567580878885),(976,204601),(977,213819),(978,17143548969655),(980,204605),(981,3948146684861961),(982,208751),(983,4331350711309991953),(984,345333391439435594476561),(985,11842610348077),(986,738879450250890188808),(987,12117487982637),(988,31316056621),(989,201541),(990,29046950533),(991,207685),(992,208709),(994,2995146728947225),(995,7261129466519695),(996,65389209),(998,213837),(999,217933),(1000,8175373657131144),(1001,739186787666307326478),(1002,50682513),(1004,217935),(1005,15969947823752),(1009,13041441353),(1012,16518485696575),(1013,17143556845752),(1014,59081401),(1015,10068167183053329),(1016,23666968621),(1017,199535),(1018,204673),(1019,208745),(1020,30926013602),(1024,9858297498448404),(1025,6731985328592956),(1027,50687647),(1028,7155734524663464994),(1029,2300915242490547752098),(1034,201581),(1038,16936045473975),(1039,46487181),(1042,6767929781730966),(1043,25028816327212),(1044,11971014608316953),(1045,62496963),(1047,3429009538486660661),(1048,4263642637021718),(1049,1016519721563463126084),(1050,20217631100425),(1051,8458432946446417),(1053,14596634151561),(1054,16934021698183),(1055,32405563597),(1056,11980312183345),(1058,13081444705455),(1060,3751787400393691717),(1063,1425851497190273553),(1068,26222850673),(1072,4903334301642531342),(1084,2165675699789909519),(1089,32271074928),(1093,1803342974052747787),(1096,2021310365301481487),(1097,28494080651),(1099,6505735883328852486),(1100,6133165817381422),(1101,59085505),(1102,2143357926889411850769),(1108,7331775642157712),(1123,3699591022661129),(1124,4330716830105901632),(1151,25683385390),(1152,33470905520),(1153,7659221030466258952),(1159,63281859),(1160,23665383468),(1164,54368941),(1166,50687663),(1167,46221452),(1170,25801581108),(1171,7469138483677268),(1172,4902700982944932366),(1182,14319869312144),(1183,1948551218833166868),(1186,4042487292420735057),(1187,23376050809369),(1188,3176526484242982448),(1191,22187944069),(1192,4473632454091244081),(1193,63267372),(1194,65128533),(1195,7187526471714861),(1201,3736558744915471),(1204,50669713),(1209,4330505730185798208),(1215,1967268540397655049),(1216,22279223282185),(1217,4042416641282449992),(1227,8322989976095),(1235,8736602373517854),(1237,3716535675418321423),(1240,10351429409852934),(1242,25952020526),(1243,2995146326294041),(1244,53821073),(1245,6415533341962798),(1246,7893269435406891),(1247,3717098623224259087),(1250,6362500580910572046),(1251,17066897736249),(1252,33483501751),(1258,19662099984910),(1259,1059491488325995563597336),(1260,4476031121949298838),(1261,30252810385),(1270,8738942885097529),(1272,59089049),(1273,23376455571988),(1276,46224548),(1285,15416558141503),(1286,1755652461492973095444),(1290,6732192562617994),(1295,1533938095216669201),(1296,7260167389125254),(1297,13218612853823),(1298,22989314698),(1300,32397155999),(1301,6836922120737924),(1304,1894048284620626441),(1306,27969291918),(1309,12324181713039),(1310,50675348),(1311,16591645674632),(1312,1035020967604187580937),(1318,10387092936349712),(1324,16513107280408),(1325,11442562909900849),(1331,23261685905),(1332,11759152459979278),(1335,7259957204163206),(1340,9893142582298644),(1341,203559),(1342,11291505752109),(1343,81941),(1344,65376951),(1345,10287313731996164),(1346,33481133752),(1347,30247050911),(1348,8777496130569369),(1349,2784589441151505),(1350,9856644067895313),(1351,15416541872703),(1352,8458426757734415),(1353,14179574227471),(1354,20023913040),(1355,3948292177152521),(1356,22860087341),(1357,5047133657292357145),(1358,23130097824),(1359,4331880128472752271),(1361,12659028154917),(1362,32400817809),(1363,4262747667444241),(1364,1135437671520197304134153),(1365,17005043352738),(1366,1034912775658798848521),(1367,32124524715),(1368,6767930322223164),(1370,15490522110117),(1371,15483396236420),(1372,2182033468608229908),(1377,45432977),(1388,33344816832),(1393,59087555),(1395,15416546329134),(1400,14536653850295825),(1401,1034912703361480397316),(1402,29046938245),(1405,151333),(1406,14820951571083320),(1410,32400841378),(1414,896110424189441416204),(1415,3537025570743554608),(1418,25682068111),(1419,1792546448280614669444),(1421,8671741968485551),(1423,50675340),(1430,20138031847945),(1431,32397163665),(1432,9859946361662484),(1436,16521178956372),(1438,12673878489058825),(1439,32263462030),(1440,17143413137492),(1441,16592727016610),(1452,32407651490),(1454,16592586760335),(1461,32397163572),(1462,16592593067696),(1465,16590439289480),(1471,1903624281370101055505),(1472,3826102565609973824),(1494,7262026296771153),(1495,45656349257),(1496,8458294943588881),(1497,23666966573),(1498,2069861580121076435520),(1499,8458432946422353),(1501,25953919135),(1502,11978432912009),(1506,32405557919),(1510,38867589),(1511,13357532398751),(1514,7614145052117177),(1517,2291438676279006628365),(1518,5357938585176137),(1523,17067308298292),(1528,33350865590),(1530,32406609964),(1538,13491065852421),(1540,11439871954783236),(1544,22279761463817),(1545,19257708261908),(1546,2291726979639946567695),(1550,17144223945273),(1551,19662509981209),(1553,30255718093),(1554,22859028525),(1555,3772200457488108676),(1557,4331879097008464015),(1558,2021311946117892623),(1560,5638856811778568),(1561,32405564109),(1562,2165675699790695942),(1566,20079520532996),(1567,42015365),(1570,1749582148462719508),(1575,1921998196476869644842),(1578,14319200804929),(1584,17144361354402),(1585,3067659163976619045),(1587,181017),(1597,147217),(1598,59091664),(1601,18145167022601),(1602,16386420171312),(1603,4330502426412212745),(1606,7642519212076),(1611,1921636923615767436297),(1613,65368755),(1614,2021313873753951759),(1619,20217633197577),(1620,51726893),(1621,2217381489508792732804),(1622,1967268544432590345),(1623,16591647236271),(1624,12709200290139657),(1625,1035020967602979360265),(1627,2003120250418372100),(1628,18151609473545),(1630,20217229233679),(1632,47802005),(1634,15964967063597),(1635,7190897892338832),(1637,3067659164514014245),(1638,8495129685755042),(1641,6486180192348720),(1647,1700276205845009674764),(1650,16593531788962),(1668,8460291055124642),(1670,11978433962127),(1671,33339512897),(1675,3320853201739079211),(1681,5992632336538126),(1682,15490524482189),(1684,1755616221796012670481),(1685,8777844702417592),(1701,9293629689696774),(1703,1750392625841323537),(1704,16039071025805),(1707,6486178581737525),(1716,32397664910),(1717,32407134384),(1720,2021204812185214991),(1722,13423693340815),(1724,32391910545),(1727,53811756),(1733,31327619725),(1738,2165675695622069769),(1740,3212555706864001583),(1742,32408968905),(1744,31327619733),(1745,16931614962325),(1746,11980316375082),(1748,13288542395540),(1749,32275024558),(1750,6132958725480074),(1758,33339572300),(1759,7328126363509257),(1760,1025201040337946809350),(1761,1025255083533475255302),(1763,28507736708),(1764,2021525393109437961),(1773,20211996053007),(1774,22860613667),(1776,17072540647982),(1786,1034912703361485905929),(1787,59089055),(1788,2021521471535063050),(1793,8386548874665013),(1796,59091601),(1811,46489132),(1825,23666968620),(1826,20218437193225),(1829,13080635955259),(1841,3428580591241813519),(1848,2002029534883618308),(1853,1750498178957590033),(1854,15489719176334),(1871,3429221895628681271),(1873,9432437527678468),(1875,12674084652486695),(1877,6483561458989068),(1879,33471426201),(1881,32402145982),(1882,45432971),(1891,23668020900),(1892,65389216),(1917,4295603936884478032),(1920,30646815381),(1921,42017419),(1922,9857679023157780),(1923,12674084645129765),(1924,20217631886863),(1925,17074703682760),(1926,1034912775659350690313),(1928,6597218146119605291),(1929,12814822677698603),(1931,10351223251427879),(1932,59087561),(1933,30253355662),(1934,16383207117454),(1935,7442766772962079761),(1936,59088585),(1937,5984022775561750540),(1938,7084723748284552),(1939,63292049),(1940,3176526907431739439),(1941,41759380),(1942,23801714319),(1943,217929),(1944,20217227660815),(1946,9856648229432337),(1947,10765),(1948,203557),(1949,47012005),(1951,5480325431006600713),(1952,63281809),(1953,45173380),(1956,1832616787200527),(1957,59089097),(1958,199467),(1959,28506688165),(1960,27432946341),(1961,16039743163012),(1962,63292105),(1964,30646815364),(1965,59064473),(1966,9857474078457369),(1967,23932512403),(1969,10387094950403116),(1970,20080191621636),(1971,2272847609628429721226),(1972,20493313791503),(1973,10703548140772396),(1974,23130361487),(1975,16934021701255),(1976,25680762511),(1977,91797),(1978,13041442836),(1979,8423450695245967),(1980,1299467442984063494),(1981,10387094950403088),(1982,45432465),(1983,25028547105356),(1984,3027449752200130366472),(1985,1035020967600967670828),(1987,8037527227046600),(1988,18767939905544),(1989,4349893976151122568),(1990,8777844702408854),(1991,171793),(1992,5912387943879447048),(1993,23666968636),(1994,8385296055686671),(1995,20969110380553),(1996,3212555556005112362),(1997,14818675486108680),(1998,600638189814056498201),(1999,30253357764),(2000,7259960828305030),(2001,3242810917794326),(2002,13079554325549),(2003,16447756389007),(2004,7366887130079885),(2005,28391767314958),(2006,16936052298390),(2007,2688407162031191065),(2008,14251553268365),(2009,30921819298),(2010,24607800974),(2011,53821585),(2012,65120421),(2013,49888921),(2014,24202299088921),(2015,7323855017498125),(2016,20217633197574),(2017,3753896878680609340),(2018,33344815156),(2019,27432946308),(2020,32271073401),(2021,29167271566),(2022,55937177),(2023,65389201),(2024,59091616),(2025,6019629290724015633),(2026,18772907535374),(2027,16592574685837),(2028,59089095),(2029,65389264),(2030,22962928652814),(2031,33349025984),(2032,32400839310),(2033,3681986010541005449),(2034,5280543270716836868),(2035,45173389),(2036,17143557358754),(2037,14321217245829),(2038,45176461),(2039,7047339814490758),(2040,187241),(2041,8174891274941077),(2042,1533938094001367048),(2043,17074683953694),(2045,8670225161075864),(2046,62490254),(2047,7047339143139972),(2048,14179604701327),(2049,7050432593597062),(2050,17142344937655),(2051,16386434632887),(2052,3068292482136298511),(2053,29046901269),(2054,59085472),(2055,16593531786890),(2056,7189451021032068),(2057,6239131256561290),(2058,8777430504675472),(2060,53828244),(2062,1135511821040401456898184),(2063,15695876031650),(2064,27432946317),(2065,14041901506701),(2066,16593531787435),(2067,33485063330),(2068,14044990873741),(2069,14041767813261),(2070,28507736741),(2072,17132664727697),(2073,8457458489781791),(2074,8178677567555720),(2075,3500961729889246852),(2076,33484825241),(2077,22967089928777),(2078,28506688132),(2079,28506688141),(2080,14595962014349),(2081,4902701255539038216),(2082,1178087050759530154631304),(2083,31998451401),(2084,17074703667399),(2085,32132140718),(2086,1588263248643524620),(2087,7189451021032073),(2088,3429221758189727280),(2089,9432437393461764),(2091,15417631883327),(2092,33350868662),(2093,47394352671),(2094,16587347810976),(2095,17074698109524),(2096,31325521058),(2097,30646815373),(2098,7259957204163209),(2099,53839500),(2100,23668017212),(2101,16592721496204),(2102,47270111824),(2103,14588969822852),(2104,32397163703),(2105,23399061133),(2106,24742282888),(2107,5047133655950176790),(2108,16385488820934),(2109,27565316767),(2110,8495406845354159),(2111,24202295128593),(2112,3500820990655270020),(2113,32275012807),(2114,17143550546628),(2115,7047339142091398),(2116,33337213025),(2117,14389802781321),(2118,14590177782404),(2119,20079520533001),(2120,23801449103),(2122,28496179346),(2123,20073078082061),(2124,25949456524),(2125,32405560992),(2126,7258857692533897),(2127,32392174244),(2128,14536584864473614),(2129,16524807330959),(2130,5588725115503012377),(2131,20080193718788),(2133,33349025844),(2134,46473772),(2135,32401088623),(2136,9856098070964232),(2137,45700751),(2138,20217631100431),(2139,7258857692535430),(2141,39489129999),(2142,12674016471205960),(2143,12674015933009969),(2144,1425851698781625356),(2145,13215362743863),(2146,20218436406793),(2147,2021522502998576655),(2148,5480289836332244012),(2149,2021310365301480973),(2150,30254913701),(2152,19733113246222),(2153,15416548450862),(2154,3948291784199695),(2155,17074701294638),(2156,20080191621641),(2157,10877021748752),(2159,30248890015),(2160,19662107328025),(2162,30096523834),(2163,18224096758276),(2164,10317282419199076),(2165,4313617168253148808),(2166,4438310101765930134),(2167,7711490854409),(2168,2069717323639313965632),(2169,14041896524423),(2170,16455287538850),(2171,52529813),(2172,59089041),(2173,59088529),(2174,3175539672419934733),(2175,14595962013253),(2176,7893822558202399),(2177,54631107),(2178,59093151),(2179,3537026258733922351),(2180,60115500),(2181,23668021924),(2182,3805763695026700),(2183,8495816872382117),(2184,65389215),(2185,11757019470257681),(2186,33483506383),(2187,13287603134125),(2189,3176519818316635687),(2190,2217291276224692521536),(2191,6270248003332645),(2192,53839505),(2193,6274102737269301),(2194,59081369),(2196,23398785677),(2197,8460085441431202),(2198,63029443),(2199,6908800123828280),(2200,8178673266024072),(2201,115353),(2202,30254925972),(2203,8777500696593561),(2204,6485202526296589),(2205,6485213264769069),(2206,16385489084064),(2207,32400839343),(2208,1996074744839839223940),(2209,16591643570349),(2210,23930939539),(2212,2165675975339691526),(2213,14044563013151),(2214,529884618552541965211175),(2215,7507624615810182),(2216,4263160526942742),(2218,11978433175173),(2219,16587343872159),(2220,25953923231),(2221,1750110876115151889),(2224,2021311946119204389),(2225,16039743163045),(2227,28505354389),(2228,16386428559932),(2229,2182315153502777873),(2230,16587347816621),(2231,8422211995900553),(2232,16593517890210),(2233,32124524173),(2234,15416541871647),(2235,8178673267859592),(2236,17142348886200),(2237,1035020967604187319817),(2238,28507736717),(2239,7189798242556548),(2240,16587346238112),(2241,8670292404429990),(2242,14936870577318),(2243,15417615613471),(2244,23667754636),(2245,16933632420999),(2246,4114897349886708361),(2247,7931148401453188),(2249,6132957785692806),(2250,30249676976),(2251,14595962014368),(2252,28504840864),(2253,4866742897996469257),(2254,6132957785691273),(2255,16452052933775),(2256,32132915855),(2257,17074703667395),(2258,17074703667363),(2259,17071472471190),(2260,8425038900453512),(2261,1016014860795746200593),(2262,44912271),(2264,3501243961184164484),(2265,9856649445257748),(2267,7931148401453197),(2268,9861873201868313),(2269,4902630614198654984),(2271,11757019470249489),(2272,6203532263841812),(2273,3753900662279150140),(2274,63281837),(2275,5984022706571452940),(2276,28643007177),(2277,32405564111),(2279,7189385120389764),(2280,15903242940054),(2281,23380884757060),(2282,6677218748953),(2283,16592585187473),(2284,53828256),(2285,15490927663776),(2287,7472851218407561),(2288,4185333223974271023),(2290,10103418794548232),(2291,14596633102989),(2292,6767365236487711),(2293,3418735867608593),(2294,2152725590312155904009),(2296,3537022058660919344),(2297,13753576095263),(2298,5480321169996389897),(2299,17070637),(2300,27567139468),(2301,44898861),(2302,18953041940),(2303,4968426236045861),(2304,28325467693081),(2307,32274996391),(2308,53842060),(2309,16518482018832),(2310,63281804),(2311,17143546867375),(2314,12733674477628),(2315,15965227896380)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32975,get4 s32975 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32975 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ef85061f8851210c9ee60da851600c80420128dbe3079f9a87a8ad22bb8c566b58c7e3448c7631e8b3a0e6887258f90220bf873a838881a13a8772169992a6a19a823a69a791dcdc6e71899923a69c6913ac3ee13a9c6e718999226895a50e6c39a7aa83c2044886619892c24be888a509439b2ae83f681a82f60e684ae12695610d2c34a3ef9f263d5841218799ca1dc8dba1cc4fbf102a2e13d5c34a34681061639f261049fda1f8812a1878616672851605a90423088c3e3128dba36b8d3613384d20439eaa89981121f7803602a892a1ce870201e8f563c2867e2229c167179d4a6be9d960fe987a445827a2319fc93d5de7253d95061119bbd043caba249810e0fd9b1e6e8a2c26cd434b420827283480960d29e851ddc3628d544eb44c957e56b95ba51687764af434b8348c4e420915236b8872025a0561028d3614581567dc834a56281062ae8d322498b6e3158c7e31d8c7a0d58b3a7bb82fa3ef859a47f867e22d8f0a3c084ae53d9e9a65e84ea71b8f56711558b36ba0d2313840a34d8d125ae8a7a30788fa00f915a044859a38ca20e093847e24f8596539cde248451531028d8a12ca1ea45488c1420e0d24209eaa51cc34e7dc50838348c4e815840a34d9472307a1ea6b58c7e3448c7631e8aba5399081550dbc256350830cf9082166958d539c92651c809610285160559f722db88460d5867a1668fbe6f0819151ce11245691e219790b5512de3234b9b5629a98fa7c35433058843d509dcc669d5313222a066529530b7549c1e1c79b01425c40a4258dfd40cd29a7c9861618786223f490314b3ddba7199daa30a98694a6cd7235f9dc546ec3f611451872e1a06a12b8fd5458dd9676889a2676510b4429dad44ac6227bb510b69e912271850ef67781f269e509731398c1416d4560e9504715ca0e5410d4560ec50337059a767679da27178c3611c502f34c8aba2df8fd5408c3ea0dd459b1669a3a1649a31404c66218784ae22d4fbf6a09a3a6a19a323388c268a648a7399847e18d88a60ff4e6787588b5166c59a8044e3360c859a62449df084820667849477bba0020f0a1291bbce6661746e36899a5e1c79a0d155c12a51243ff1bb9a150d3dfa20d9a36d08ad9ca49e4013155801278c894608a4013155834e004822a1b883fd1d2dfe232546e337689927449d163378d3e1028db249b8c1e3158cb67438c263259fe27bf43ff155834e004822a7449d167ef8a962648cde34f873e12c847e04287b67439c5290b86fa5a38c267bf83fe73990361b886de46e90111cfd34221c840a73b88c20f683be2778de23c59d0e495942612da0c262b80de5e14557155834e0049d127458cde34f822a1cf8f227e78b7e7eda20a3f49d021d288621f1a0092eec4ae62b474b33584b61218abe62b9c522739b9216385d62199d011cfcdda7449d163378d3e36da05a7418c321cf8bba7438c5a325901e40a8cf27bf85162689fce670473f36da05a7418db27458d3e102926e30798c2330873e12b847e37ea06a322891a1d2473f73b8db23309016119845e1be968e2179ce61cf9d012eec7d23358f327a88aca7419d0a2658a525ec474b2ad9d0a5db89965ec45570d3801208a85567439d16744874a09c8c4e2ee84ae7dc98ae38ca19a0de85160da991a3a8c93e7414bbb09ca2667439d127458d3e73b8de25d394321e7964d1d2dd127458d3e7ef8bba0dd837a23988a67b9847e1ed9d027399c521d2968d2eedd127458d3e7ef8c262d39c8223984ae11f98ae71499622ee48e773b8f3223088b6378933e0f683be20697be5fe96ee29294325398bae3a89f79155c556899834e0049d127458d3e08a84b209c9cee3ef99c223997be4fe87aa5c64fbf004822a1219c5212d98ae7449d163378d3e0258cfa7418c322d39c82170a18a3b5902a33c8ec31459e852d3c5727f645570d38012745855608a49d30be8779155c4b212d848662b9c527448d3e15599c25f088e7268899e741a2c6742455773b85567429fbe3cc88c20d983da5549ad9155c0967448cde34f9fbe3cc8ac28e789ce72085c26e4434f2c78da60d3855504fc11a04f4557155827208a80127458da636785563119d123378d3e10284b232b8cd212d84862308f3262b9c520ef8aba2739b9216385da6939aea307455708a8da61558a8204189d236745573678c461028cae56c8c1d053e0f22c89845004c22a00485562d388e5051c146001814d2d3cb4e10284ae12c8732191a0ce0dea41236e8c1e2bb8af281a4a970598a969044e5b076867a7b74b4f2d3840a191a0ce0de809e36c8db6904837637e8dee307a11a7d64e230f993b52d3dfbe78c8947191a411239c01208a840a251864683388e6313a4123078dca27948e7191a4123138dbe23989c5277d7fa08994e5251c01208a86462519e329044947004822a1558646833840a2519fbe0de8c4e3078dca2718dfe2e1a1ed251c01208a8646833840a311894632d8c1d251c5567ef464705c9fcd) (ReplayFast.packedGroup 6 0x1b5a0d2313915236b9d0e13a8d1229e96ba29b8c1e1659ea24569e52741848211f98ae73b893e539468f0939d1213a80128348c4e1a39d0e36b95b23078c5631f8d121bb81ea7a0a3ae33d9ea267085220dd9d06807826204592fe62b46ef7149d0e36ba0d21bba41a8e29fcd1bbdd12309a0d23138d362ae8926326901e40a86b2145a04a720852264e833e69346b37449e2633f9c822d399c20de89a20da9d051a3cd8a87a9d0a232921e844a3e24894597307804a14444eb10284127c9449b10486850e6c9de31b424f004839a36d849a0ae87d222d824e148837a18784cb4498511093c24e132840a0e6849a0ae87d223083be165929a22d866621c8db63768c4e0259fce05ca2fa14584ea163923a18a867e5a38f0e3fa8e121ac8c1e6309096347a02a1a346b35a0917243586371ac911113acd2e3498c1231f8c7631e84e9165cc663308df237a8d2648e9ff5126c4ca0e6824e18d85964a6849a1bb81ea33d85220dd837a1f8861e0ee874e3f4851669d9c5e4489d9d1bbc24e132839a165929a18d8db6313840a1bba2662df9fb68888e321489fce05ca2fa1dc8c1e630909631e8d1e2ce84ae3ed8abd1dcd68246f91ea45c90d64db91111bbc24e132839a18d85964a6849a1638db6313840a49b8c1e6308c7a34786ee14883760de87e2187809e7f9a11a0ec83f51bbd26e10280967f38172055a2fa2b0868e1f18dfa5ea968e0d5906e4c48862766468f376909626984da2e1811241b80aa4b3459736d8c4e1028c6612c84b63308cd6348802e7a19232895a2667eda2ce0de8b4e7e798561658d726a198e275f81fa22690a9165c59622691e918dc4ca0e68db60938d263048c6631f8c7631e929a18b9fce0589fce05c8b4e0258d2e36d860e7eda22213aa1462198fd212b859a1a392b918bc5220dd837a1449fe6449460f10280967f38172055a2fa13a84ae37ea08a0d58b3a6d689fd13ad09626984da2e1a02a7ff89fd0e6c4ca09386e24a6884e19993420e684ea14887e240444eb09384ca1b8929a21386660e6923a5a382724d08c4e1028b4e18b86ee18d88a6206885212b88c213a8c1e3479fce05c860e59194da5b887f25fe46ef132824e1b8884e4a6827219993420e68b4e18b858e21c8c4e102812618c88b65dd88be1cc9fce145817219f953e3c294f613a8c1e3158d1e31d8c7a076867a02a8846113906e719462f18b848222946674b483e2561874d0e6c24e13286e24a6884e09c82b23498c7e3158d2e4d0839a148859a04982724d0817a85183ee1ed84ae5a386ee0ef866660143ef13688b6230839e8ce439b21c8c4e2d385061f8837a58f866214592320da84ae36f90ee22d8ad221b87721ce83ee1698399213c24e13286e24a69fbe2518e321488cf6132840a313824e1b8929a49b8c1e31e89461269fbe38c85228998e9a18d8f16191884d3c5df721f78b6a1d8484f132824e1b8929a251849a7ef8e32148884e136449b313840a31f847e18a8c1e12691e93a6c62e19181267efa266313884e36f84da7e898fa2da834e1f783c227c867a8e88d2138ccb4e1f8861e18583760de83c21d38fd21459c5e76799da8659a75251c24e7ef84ca1b8929a313944a34b9e4225185220d38dbd251d44a34b9e427a88d2631ea1f62d385061f885120dd843227f80320f099562198fd219891624c546e3313840a31984b212da1ea3498d2278588ca25e9fbe08688c222c84eb4998f1649544cb7c9a0d218784ea48084ea376923e7c99fda05a81728348616187812a1f884120d2824e132929a40c926e41044cb3198cc23358df6348803e23384ca65589fd13ad23e7c99fda05a85168348616187812a1f8841209384ea3028c3e3128dba410929a13387323f49c167179d9e7689a76765807e25144eb48f9f267f6816a05c8516834858e185861e1f884120d2824e13a887209c923a22d977622f86fa1cc810a1f383661b88e324a684d24d0867e0808f0a53d8e9a3078c56347997a2b09c653a6c03e232843a0444e33319a1ea5f89e162db9ff513ad23e05ca0d27c986167ef84ea36f494730d987a57d9e1113adfa263e8b6a0d9a26a6c5a31a134424f34d824e07a9e820d2840a3138fbe33d85220dd837a14187e214483d60da85166b49126307a1ea2b48c5631f910a1dc9ae20e6d92a6a18e9a6a0434b7c9855648f424f093a41a8e282ff7f69fce7c9424f0bf8db236d834a1028fbe09385220de8512012a26e449424f0bf8db20d28cce36b8db68168fbe1028d367f3a056025839a3c882ba8cc9d660ef886e7bb95024e48aba2cf8d121a1803e45681128838e32093893e440920a42b91fa13e91a10e6c2fe36c834a7f385168158cce36b8db68168fbe34d839a31f8d1231d918640b8aba81c87c612ba222251886a511824e7179a761a391210e6ccce36b840a34d868634c915a5ae8a7a166a20e120847e093859638c893e22691d10d2df2648f812a80742ff34d834a48f85220dd837a1028c4e)) (q (ReplayFast.packedGroup 6 0x7089c1a61d899624d81fe298419f1c3872a6b941971af86d2811a05210f86a68b98d8e364822a06581260cf8176344802602486861c083725509f8a58a866616e9bce6319c8d065c43e08a824e811a05234d877202d8aa25508db236d98c21a1999a8bea07231582fe46e844e0e08ee239a81960489cb62659ca9065c196287819d2a8c22a1dc80b68f0862e16f85d23178c2e72d866621788661ce8b827e08ee63fb8c9a59e89267f198910cacb3a09f832a0b14a9b58a885e50a83723739ee62ce8dfa1de4a7b69d9c5e16f9ca518bdbce6ef85be68944e700484e628886ce18b4a230de86be1d3462f12a8d9a15d825a11e86a618b44e700486ce13945df87981268c981760249479093c24e76f44e700486be1b486a610f8506288a05281196b2366862e12288e61398686119885e1be86662219561139c6be10f848a239848e1b48a221a995421778772049833e05d8a7a024809a0dc962a19988865ab84e672c989272a893e5c345df55088e61778666217876a7e29c061739f31177c5de1719cb918be046814850627a95421a1862e3728c8a246833d27ac34a172812658a987e05d49df63898e641398dd267dc2670a9c2261d8b36706462f36c9ffa0d2915618b4947280834a251499b4158b2e55589fa011494744f91464529f8645048e7702954675f46677299c1614c9da118bc6661a143ef0fb9dbe18b99e9229da8664a8562689484f15899d908ac22a71b47f3708853272c47e37739dc67099cb66389c6e30b99651dcda861cfda2614c9a391bdcc2e874a1b1172c6f61729c7216e9cb91bddca676985c271745cb17585ca71146ef3378cf24138c36708468f44b8c99199d8c232289122468ab918bc99a76c46171618b0d13addbe707856267843ef8e1899e26599dd0d2c34a71c9c461739a310d2c34a7ca85c26a2434b72e85da68e42ff56892b628c95a509cdc1a14c9ca9093dcae14c9c1d08adbbe14c9c45004c012093810e08a827278ca41205c82fd09cc3ee743834a09c83e6561874e0dc42730fb9d0e7448c26358827224991368069e420f08d2234b8fd231f9d02714861e18c884e72042731a383ee743834a7448d62899827213a8b7e7eda22227a8fd21dc9d02425876221844eb0fb9d0e1bb834b7448d627c99be60d2a0d21888616199858e6939c5224998590fbc4ea3198c3e87a8d2223295c67909d067858db687f422b043824e00484ea08a8dae2a684ea08a8dae2a081067439e4e7aa8d3674486663138fbe3078c7e1bb8dda36d83ee18b46ef7a89d06744827251c99c22689b79199c666834422b7938d8a30fa1ea6fb82291a3cabe41b9d09199c58e8999d123099f2648f9be618586220d3a0827149a4e7418c5e02d985a01f844e24f8ed662b8ebe7f1851661e460f2e38b390fbcc26411a0c6720851678990363868ca23258926317a07e7149d06120893e62b410f0fb860e004824e043868e7439d123098d62163866637684ea49b8db23078c5631f8c96714901a61a84e202c80b611298ae69384ae18ca0a11a3c3ee004824e043866613a8c66311a25630743ef043860e0fb8011183c68e004824e043866634b8db63498c123198c7e31d8c7a18b8cf618344f726884f51accc5e325468f004824e043868e13a86b21488db236da01e18b804a31f86851acdd127438c2634d8666376809636d9e8614581721aca05a40d9d063868ca2325893e31798ae1209c511b8c0b661a468f333810d199cdda74484ea7c99be630da0d216386161889c5269380b6199868e7438c6636ca2561a1468f3589869199e0d20fbc4ea3458d1a0418685043c24e004810e7ef868e0fb86ee14886661639d121b886f67439c523588c261cf84ae62b9fce41a851605c8ed640a86b11cfc73e23946ef1639d122d3861618799c20de9c5222d84b21cc84ae2bc9d0e62b8afe74143ef1a39fbe7448d2e1998d263198c7e31d8c7a7438d620ac93421f89c821489e5204986ee50a83ee2ce87321ed8aee6d447e341187e214199c2693923207b8bba23946ef74088b616e847e714468f48f9fbe7c9a0d218788be0d99ada6f988b648e810a1be871e73945972ad81662b1455787e99c1043c24e7448012165858e043868e7438dae15586f671486ee5978f328eb8aa218784ae7a89af262b9d06656843d1bbc10e1a385561bd9c527449d0e3098dae1638d361fc9c8214886ee05c89b610f9d0665698ae12b9cee37888b643c863269346ef3468d362ae89261bb884f64e9a4d1fcc10e346810634584ea1878ff275946f7120847e39946ef48e94523468d1618c8126076867a7598dd68c54557743923a1638d367c9923e6f9861e185862215588b622f9c521349a4e04287ce0d980826169ada249871e04486f6739468f346810634584ea5a1410f3468106345858e34d84ea3078c3e3138dae7c9923e0d2861e185862204a9fda134851605a8172410810d165c24e004868e1b5a0d231391521658d323158c7e1bb4597) (ReplayFast.packedGroup 6 0x81f950233585d229e860e61a80b202d81961dc84ba34186022c39015058c10e126816108ccd4a3589dcd058c01208c82fe903823204385ce096801205886b6177894d08cc10e173825a00482320bf45cf0bf8162043801217389fe1b2810e00482fe05885ce1ad848e87985bf10f80127f685be4d045cf1a585fe17985fa1aa843e298824e1dc85ce4cd8dc678e8a51173c1fe1238195058c2fe10380120439fbe058825a80a8492122848e37fa08a32088ca7d9423317f85fa25341630049fbe37682fe0438a9a124848a12385e229ea04217381ea08c816210f9fda1dc87f21749b2a06545cf004a40e04380121b6856e1248a7a575848a7ef950a12385e217389fa1f845cf281906e72b9dc21739a7d2a6c0127ef82fe103810e17f905636c845e30746e35db97fd0bfc10e1b886b60bf49ff2988a7a1bbcc6634942ff1bb82fe1b88012043843e2a6824a020a2fe05d87d2130822a0498aa227fa02a2538dfe3728d2527fc5d218387d2542822a3768a7a27f986a34b83492cbe2e654c4a9b0438a9a094843e7f695312a6e05281182fe1b887d233084d527adaca6ac85326c249477269d7e14c9c0916fc24e06581fe1dc953204983be07542ff1b88012043903e0bf870e096869e2b289261ad843e811a052177822a8308772174860e3588c5e72d85be7988ee63fba1a6327470f2988a7a319869e34942ff043903e1b880121c3825a1a782b21ad843e177822a1dc82fe16f88aa6d2470f043903e1c3825205895391c3c10e40f86e200486ee0ac86b617789ea34b8d2631e89fd1bbc10e1a786e3004810e1c386e209686da055816a15b80122b29fbe540a02a335810e36d8db2217890282284ba37f8dca34985ca1bb915608646e304380122518a7a7ef8dda2a68232092816210f9fda1b8824d2a6c10e004870e1b6856e05a81562518a7a7ef8db649ba2fa1bb8d2e349891a3058c7627f8afe37e8b862a64aff0d59ecd2a6c9a67ff84d51bbc10e00486da1459fbe57586ee0d285ca12e950a2a6494704380121c38afe32d8cd66a88b2e08c81627f68db659f8d2625186852cbcafe1c38cb60048d26298926a36a4b2729693051c3c012043858e40f870e0968aca249869210f822a2a88b26174860e317844e3b98fee7e48c9d2c9ccd67ef4b0f105968e47991b6207916d2bfc0127ef470f043801240f858e1a88692811a05210f822a2a88afe29e85d27ef860e1c34aff0049a112a8c0b202d8196827877129eca7a76f8d6276e4a7b35b8d7a7714a632989dc234f9dbd298cd5635b9dcd239c0127ef8df623942bf0339f41004c2be0048a622a489c1298c0120afa411277c5c60bf42bf04386ce0af499b7099bce3388ced23ac5ca171c8aa54c42bf004810e0af8d9288185c61038c7e17f8999178d50a17847ef0d99531171c01205c816e7a18012171810e0af8d9226e88ea8e4a2068b98d8e05c843e059822a1fb8dbe540885e19989de12e8f3a239a04e1d1888645f49df2e18dda0938d3617886e25b980d253747ef36385d2364824e2498d36163860a89f8606672877219984166169bf66f387ee42891a628c91ad171c01204382be364a2061a985c61038c7e266cb2634c45c7004864604382be8b98d92004817210f824e1a98d8e056816605b8d3626ea07a87b8db60dc9f8a55085c612e88e618b9ffe795a33918bc22a1dc862e16f9995171c22a1748c5e18389de17180b2250962a326866640685ba1389bce6b29f821c7873a1be9c8d0afc01205c843e056899234d810e0af8d9a26d86a6266847a122848e2779fda288c5d21fc860e24f93023df90263268ca23168d45266c012191810e1a980120af8d9a29b8166266a0ca12e817210f9fda288877202d8229288c17210f8d367f688e6174822a0d28de21839869266c10e1a980120af8d9a26d817210f815a2648d362779fda216c5d208a87f21838c5e24f9e190afc10e1a984be32b8cbe1248cce0048172130899a7f695421728dbe21682bd266c0120438d96881817210f81667f68c1e55085ca46e84160d2885e0e8899a1de49df1428195267dc2a14c9cb9265cde243c47e303394411bbc99e1bb9db276d952e63546ef1098c3a3b38bfe27786ee771893e1f846ef1bb9e2672e47f309c9db1139c8aa612405b0169dae25098d50bfc2fe29e405b24d893a6374013004805a13946e308a85d2183877217186e11c3cdda61a460f3098c2e70945d31fc9dc5171c22a1dca3c218b85be30b989207f89426fa405b0168a22126c5767f342ff0bf9a3216e9a390bfc5d21719c45016c6ce016419761d98e214c9891016c05a18586be557407b01280221048db236d849a63091268468c7a183405b3638d9234da2e61af86d21a9843e814a1e681181961238c7e1228d3211d8c1e1a188e63088c4a36e9f8a016812605d802602487020679bf61c49ab1016c9ce093877227f8b322cb807a05d802601680921c082fd01ec0421c0a1da2e0912601e82ff0679c26))) (q (q (ReplayFast.packedGroup 6 0x1b9ca361b948e32d79f01237d7321e99601216c85a4f5478f1e393d9216d74e1e996051fcc25a1b643af861966d0bac2ea0eb47e329680de00286da62d47874b5936e4cc46432ec86411dcc202083980d1d0c20a647470f0f09f962f846bb29192e9016c05a1ae46f7055836658b46ef01a88dd1bae23a5cf46cb5d389aa52942870a186fd169c5a657546bb76e98da24f9da91aad75a4a246632339469191e4164ce403300ca10d18bd2fa4d18e0a4ce460f00888fd0e3c38e27981110e6c39a62b99c20829d09178c3be0df45c71719339177c02a01382c5173c26e07645cb52c9439171d342380934516fc15a3bb8371169d5ce563459b08b80ce0e7a325165c39e29f423f36b823e36745571988555139da861499a39132c5aa7bd9c89126c0de61743ff0ff9b6511adcae7df99e1118c4e67d2440f163a2910fbc5ba58a9da10d2cd9276f42ff30980b637885da61a42b3768962a6e940bf02f9079059c5a67b19e11058c59a794410f37886f5032c0b22a2407b2dc8b867a740472ae8d99004c046043801211880461858012059846a01186160048166043869617c82fd004c1660588046004810e01e82b212a8a7a03284aa129837a0fb8d2e1ae92320d242b3011810e1a483ed01ec1660118616103807a0ac440f01186161048162004810e17c85ee0329ffa68441670049fbe011810e1ad83ee0049fbe04386b61a78165058c1620438012011847a185849a179840e36c82b249b8c7e307449b1799fbe1ad850511ac37a36d82ba132432362498e214f981d058c322058804604384631ad83ef1d383790c8c0127ef8162102804604383760de84aa36d8db249b874e7b984a6128828e027909684698c21a486ba1de8b862e3885e5a3a4127a8874274f834a0fb87861e49395058c046043861605885f201e83210d2c36a822407b0dd837a01e85110c8c0460049fbe84c810e01186165578163011861605883220acc4120dd837a36d8db285985127fe82b10c8c10e0588692043804618582ff17b9ffa10483760de8db636c850e0acd12630798c22e383220cd9f19059c0461418615058c0127ef804660197fe0dd80f258f94e9011c0461918161011c10e01182fe059a2e611a41670438012058817205980460bf846210f815a264849a12385fe0d2819627f8772124848a26d80ae17487f201a893e4c08f8239380ea17182b1126c10e01182fe11ac49203242b325188ba0c182b1118c6da12485fe03242ff05881727f68046058817210f815a059801204382fe12385fe06586da12289460d287722cb83da0d983be27a83064e09282061935d0d2e02640386e90bfc046043848e058817210f81960bf80461038166264810e0d284921228a2223289b631285be11a8c1d0d2c16205c843e065849a0bfc046103816205c843e0598992004810e1b68492122845e17e8a227fe9f65032c23203242b30d989e9032ddc634f9dc9011c2fe058817210f816605b80127f69bba08a85de01187d20ae8db603285d21358c5e0ac8a7a3528d6226d9c2672d9dce1fc8d2e85188c601f8a661dc811202d9e62048803624a8ed6387870227a827a75642b305c843e7f6822a1748c5e18387d2135894636d82ba376816605b8992325901e3af902a26682b23498dca2799ffe81f81121fc80aa24a807e61a862e10a42b30ac9ffe09ba0c90accdb259f834a4539015032c16205c843e7f6810e059801217782fe01187d22518db60ae815a05b8cd61308dea37ca07e06589ba16580ca59f85ce33040cb27b8b3a032942a8aca325011c10e058817200485de10f9fda08a82fe2648046174860e31782b21c38d4a35889b67099cb677387f26d5a14601f87727988ed63dd92aa23842b305881727f6843e011810e059801217782fe056816e0ac84623498c123058c7631e89de8d08afe26e8aea1cca07e25a84d5118c17210f85d2059815a05b834a17288a222a84d6251837283280ba378826e49992623bb9ffd011c10e058816605c80121779fda0bf843e056816e13084be30f819625186ee1aa870e1b28046785a3468d2a09231a8afe2ca85e251e83728c983da22a846217286664dd8e351b2c34a54c83da0d988aa0ef89ea199830650591324e146ab04382fe00485de0ac816205c843e7f688e9011ca6632e81060118c1d178d3b22bb8dbd177c2fe126c69e04342ff058817210f810e00481661b6903e08a9bba1639fbe26482fe26d87f2231849a17785d21838c5e3528d624639c2672d9dce065807e18284ba1dc894602d9e620488ed63878ebe09d842a1c0a23d177c1620049fbe36c8db6043817205986da40f843e05b8cd632d88e6130859608681961738b021788b8221885dd178c60207485df1998c861d1917d173c04e0b189ea0c190dd126c16204380127ef817205986da40f82fe26d8db210f822a1638dda264926e49a8cc2174885a183819661a84ba02d901618287710bfcdb236d817210f822a05986da1638dda88189ba) (ReplayFast.packedGroup 6 0xe4840a1cd8b8a1a145c72e1a02a07385930bb8a524ce439336c840a1cd868608690d649586365a342b7005886e22d41cf07387261c69d41073daee1c29af5067daae06787261c29aa9045c2ee29492c903cc016073a28603c980203c8016073a3020ef83da045a22e4d194ee13d8c21045c39203c81ce005a3020ef887253b8b5a1db40f30e481ce005a3020efa2da206a28613d811688b80f253881ce005a2868c083be0e4811688b84f68b6881a03ca20259240f303c9492531948651b87e64a541170e481ce005a3020efa2da8a186c213d88b2885840a3138592538933a592881a0b387ce3aa8e923a98f468858c4e36f840a00487a65989e6a0a3871a0de81160ad915a5658c1e0a78b6e8e842b70d8a216102881a06187f62c69aea696411746c957a0ad8b1a045459303c91324a594c6447a0fe3078ff632b831e3678d0234494ca06394d10e4c1ce005a3020ef83da8a1839288b943a2ee93be4e793ae4d6439300581ce8a1a3020f690e20ef86c213d88b2885840a3138dbe3079ad63748a0e32b8d9e3408d1231e8aba21182ca4a18bba4fd93be4d6877650141cf0e483ea073439313d801685583921a5a22e1f488c232583da32144f705ca0322718c4a395439385585c6004801686b8b262b985ca07383be2d78c960b381862cd86b622d881a0e48eaa3a4859224c87261c2951a045c516885840a31384323078dbe37484661de89d20a781160de85222bca16669899226998c3213d493386b8186172893236ea2161028c1e37484661de829e0de85220a38af285990022719a6e64997b669c4593171a1ae325818685580121da9ee61c09a1a0de8b4e1c9872268299fe68085721649a052d3c5c686b8c960618b192cdc01621b86b622d4b272c983be0734b278558ae617287a62d9a1ae17180120058b5e32582ce06181ce03c96ea50587ce4cb83623a38b063a9968a036828e1c68f461ada0ea1fd4b1b1c0876a0109a1a1449a2e68d47f70de829e1fda2163138c1e37484661de947668b4ae70f681cd24cc5ca24c9e0a0a8a0be5f94aa3619907d2a2cdb23079fd20ba8d9e3448ab9276c6626b586851dbd5da4d1876e5bd458b3de95ea16248b3005886e8b642ef5d882ed1f5e3ca4ea407b1b0817216289c601e93911dbc2262d342ef2a8978629097b10a7c16a8d842971db82ed006c29e0a580191f4c0161a588b11f3e1c20ad83911cdccb68bc46df23388ca25d42e303e82e110dd2da4a588424b0441b20395190d1cb862c942eb3728b8669541cf1ad81cd0add57a4b7818652341cf23080173ea87d20ef837675a816a00587d651e83be36d8dfa37b8db284aa2ce01382ea416835680fa001005c7d251e828e0ef837605a9d6a83d900e1e080161b0a0ba8ab881a0daa216106840a12c84ae10d9f7204287ce3f68d9e2bba0b207388ce8d389820b282b643491b2462925a85286de1cd8f2d0add0ca43892368ad9219073cc1e31e8355005c7d251e83be83d87321f386b603f977621485c60d182b60dd816a75a836a2bba21610284b212ba03a2b28b36515905a073906e005942e037978d0d1c7d240383be1cc810a1ad80fe30597760d1885275a80122a28b1a144a2161b7847e6cc8c6a2a247d31f48c6e8e287ce1cc87b60428fda36e8ae6538936653b92965219492446911e5318c1e83f8cae3fd869a3ca945e276a1492b9cfda2b998021ed810a3f6a2022b9cc6e04287b68e287ce33b8ae64d18c2330896f52b9cc6e8e2878203ca0ba0dc881a0a38ae66228e924b88efe5b24cef1f3943a04287b61f393c24cb93b92eacbae2ea97ad31bc7d21f387321ed810a31b80fe3218c977fb94e1321cc8617198022a28c2350e97c63089691321e202380968e4cb96f131bc1720de8af22714c6b4a49b5d1f9c7e68524c372a296e9308e0b683f4c1766083711c1cd5a1c145cb172942d2ffc9122468abd2f1cb7a8a04bbb4d980f250e4b73705871e7524b5f6ba967d2d3c4fa5f14b373048d2641546bb29786b928cca325cb42eb21482e92cbcd3a74b4b273729f592c6d68e38096912a2ca8a5bc4a1b3448685098c26225d4a072928a0526bca1a26b436f145836d2c3cd4e8bd4b03023984d2bfcbb22c649eb8c690751e3ca1227a46e34e3878d1aac6aa1b84aa307a8b25067c7220674a9f017a0a5189cc2685e42bf18482bd166c626166481f1fe881d2a6cd5a38b4a8b38096f529ec1d2041a06d298cbc652b4a232d09701281cbae04d8bf127fca5629296f91b2c6ca5a349af19c8136062898e08789ae39b8b9a78f415f209815d27ac8d62ec89e9202c80a5d749ef7d58f950a9c0620a946432d18641279cb6227949eb2429065279cbb20a888d653c9535277cb1679a49cb037a37526adfb2281499b545983a3c6496b0b3882e3d843af32183ad253e0067f540c70319cf923acfde63d86e5180c6021b6436f4a8866a4cf403b3479635007c01e00f836d007c36e00c801e00e80ba41648e72a789c9)) (q (ReplayFast.packedGroup 6 0x81882e20698269014c02e104a10100fc802004402f014927600b803e06e90b249b402f3068c12302821a441802e01e403f00fa396041404b0f0837500fc03e041804a84d8a8279383c24158d1a49e404b012807b01495b1012c03e00bd21e00b804a30280161b58176143963e01e86ae0cc407b04188ce05c403f041807a00f922a48c91be10f81be004880245c41bf46f88ca0418a7242e80524998a6a78ca26606e9bee48390d647aa2d6444403f3048c1a302821a0419e42014802e00fa1f6899811206e81be48c8a6a10f858242c921242f87e243641bf014922e38191d506ec10687d802e01280160fa8bde29a82dd01ec052041802e306804a3048c0a264807a0869e42336a1f689981be06e80160fa82df05d837506fc052381927506ec02e00f811201488ca47b91da47490ce42a8c92235913901ec46e04192564919e4248388d63028c120148cda4998b4a04188ca00b803e87da26642e81124358a4203798fe378a3a63f28fce7978e3a2778f25014c07a49b8c1230680523028219014c0520418a867ed407b041a22a01e80521b591f501ec0522ab921a21c88ce041805206f915a06e8aae232807a438911e757a2420f59f9a20c886a87f9bad01ec8ce041805206f915a6b4817a06e925e447a24220c93aa48d81e62d48a3a9004053432807a0fc921e14b82de00b8052012803e36d924e486923647d943e45e452f04188ca842407b01e90e10fcc07a438a25a2dfa20a0b791f689683f243288ca041897a447921a14b879e45e452f0b39e6a3a281e660f91cd133c93663c43f32df807a041802e00f811229d8cd61b7435f0a8a16105cd27a6ba8a0a364801610f802e30281710b7c016012850e0d782de0f7c01610f9fce3f842df36d807a01483f20b7435f36d807a8b383790b7c69e1b38b5d01ec2ba01e9d5e0d782de1ad90490d7c052757807a1bf83ae218919a473905e45e407b0ed83da01e41d7225801101ec07a075a0ce0d741d701e8106233804a304803e075927a1448a0a3498d92148435f0f781060d784ce2be8aca3468b1d133dd5e01e869200b804a302843e7ac850e0eb886214b435f01e802e302866241584ce188860a0ccc43e05cdeb23db407b302807a05c802e7ac9fda0d7843e0cc86b675782ba0eb88626e59b2214a9b4d0d7c1062e3807a1a583321ad88ca7e69d5e0f6835d160c58219c866e42a435f041817210fa2062838a6e0d7915e45a8e0e45c435f0eb8012201835d1a5c3de8ed407b89986be0cc86b61a59ffa05e9056283804a00b817604c805200f807a1b0916a004909a21f889658646c3005915d1afc3321ad86964158a0e012802e05d80162329f9a04c9d5e3e483ae0d786be004435f47890fe46091da0d7919d1afdffa05e905628388961b087fa08791b22c290f51adc02e0148c1a29e8b811a5cf920cc81061a586623468afa2b246970cc804a00b8176133c01604189f24f8917a18c8d1a75783ae1f69d5e01486fe1338afa16444cf7668477758870a76143330cc802e0128c0a11d8172142843e7ac8fe111dc33248781720ae86d90ccc1062e388ca012802e05d8696332a2667e6801675780521bf8c1200f847645687da33386be13384da15c96ba058885e2e083ae1ad88760cc86c21979a5266980791b0d09a1fe90a51add0aa47890fe46091d62889cf51a5c0167578b5e2179f7518dd58252488325ab45df209882251745cb0b4a0ed0e4c64e0e4844d161c172161457f34f8d4a77744fb13e9d2674c8d4274d44fb13e8d663539d3913ecb2e74a444f77d8d5e35d9dfd0e4cd523609df90e3cd5a35c9dfd0bbc8025ab42b7119a309098c53a68841cf07399161599a29073c55e1569931045c116157855a65a411765285666c940f30988981005cfaa005407b43990ea015401700581168c083be03c811636d80161b081ce1ef8f4a3c882ba01ea21610293923338b3e36b8a0e2a2915a0ad9242434916a42d910e489920a0a882ce2ec80de26f42b72ea8bca3fe8ca60ad82ee5eb8ace13e91a90bbe1fe2e942b7423909a8ea9331073c0f204580168b686c23c888b28e281ce15f8fbe2c741cf104861a18789da7fe8a89045c6b604580160ef88c1045c6b603c811607391761ef8b5e37382ba00588b636c8c1e0ba82b6119a3061cd42b71c0876a00d80260ad41cf1ad80f204587be2d78db60ae8f2200588b607385de36c8c1e0baa3be32da2ed073c01280c8db20e399a6067840a30782ea2b281ce0bb8a5236193350e3cdb2105876a1c08c1e00d80260ba82b70448cb613641171ad80f23c882ba00582b60e491760458db618d892a172411703c8f220ad839245d851621c80122058f523c38f4e53d801680c86360ba81162b280f23728c56163801614588720de816a32d845e136838e02a844e7159ed671d463736c888e30743930ad801623080f20ae8f220e483668c48db636ca2ce24a8c1e172c2ea7f785c732da2610e4c6fa0048db60678db280c85c6) (ReplayFast.packedGroup 6 0x1ea93e62fe8fc22c5a141253c3c22f68b2a04183a605e978a7ad801e84d863a0f1828e25389be2898fc20c79fba26a941126fc3c27648aa2687494f1268aa218e83c622783c22f68b2a0e9817a041828e2898fc20c79fba0f0a1364ca449b2a8810601283c22f68b2a0e9817a5e29eb60078bde2838b3e84d9fa218e83c604c828e764894e28c849a4c689464c9449b26f93fe037849a08588927c44a335e283c2764979526fca263f0831e7ee940e26ac0de618494f4cc941e5df97ae86097c918ecaa20058e2626f43c70f183c27e897410f1d2fa5e2970e01281320f08aa20f1a1364f7973618e9721251c8d6826477355d818e5a647432ab8d310e6c0960228399146d3564df934909ac94609a9bca1579ca109ac52a09a444f05a8432488400b113800a28c851a60b45532a08d1a1dc89a9137cfa21f784dd113c44e1d0454b7f7979a0444543150854a2539871152c54a1549875150d8ba6208542638494f15798ad1f8c91a32ba00d1dcc5ee657424302c8242722451b6df87710dbcbf62a7414f19c814d031c0c62538111031c0ba03141e703782ce07a836e07997de053ca5a24981ea0c08a6a05398461f88b2200c9cfa14289527ff808a14641e71b98e6e079831e2e8483720d96ad28cc20207d9819113c1fe113474364b82121d04a2f16086351aeca3e5c145cb7de98ce172452f28b86ba14b4a2f28b92f2293803d28bca4a29192f51aeca5e28b826e1ae971928bca2e28c92f5297c03e5c5826e28b4a370cb83f528bca2e5ca8a364bc4a2f2978a2e4bb4ae31a98b1d1b7d38a2ed428b0a280550b0c2c21b787d20348355209c82657f4ad72d08b5a4e64acf019841d13ecc26753444f6df992e07b99c50e4c4fa0e48d6a1134aaf32ba3512a2cc2a24f95e52a1c0d201543338998331145c80620096a50ccc51659497520cc96f11fcc1ca1a8451700482ba0058692594443f14587f1105c516105402f00b843d162c58a10f44f713d843d005c01610f4a7b145a021180c51618047e314587e11bdc6f610f4a73145a1e529be13e10f4a53145956928ec5167f34a1b8ec843d282c51683949df1459ee1274c5167b6433f145833d26fc51666349531458d0524ce38a10f48cf145a0c5141c516141469b1a6843d232c51681148b348c843d223d58610f41b314581b120cc516557482380c843d206c5163cd48171459fc51edc516780474f1459e591b6c51679d443310c843d15cc57210f457715d843d05ac16a10f456b15a843d15bc56e10f44ff13f843d055c15610f450f14586d9142c516143438b145850908dc7827d141af0bda3a103fc0fe00f81ae4d083e608d94e906bd3428999f9e0f993b670494366019b7a5fc82ce8a8965106ac1aa28041771f1873503fc03e44d979200f80fe5fc803e3c8980606b81761d3838a1ed82ce41896510e2c31e07983ea2f78a0e8928b9a2e58bb20e293fa29a9fa6502438b0fa82ce0e2881a3f688b91d3c1ae05d83ea2f78a0e2f68b3e3e18e8a1d387b60b380de5469e6a2b589511ede24a50d474f3f083ea2f68b3e53f8ae106bc1ae4d04177892802a05d94e900fd6521d3801610f803e5b8474f59497460cc96e11ccc8263ac8ed9161c58610f46f304183ad147c4a21cc810a1ed86f2145a19a004851e1539e86008850e02588161c69ac614d9941153c5161d3451f145a19a004851e15385167a18022025809e14388161c6993d205c81666e851e6674817153853671e47f720587f6153851e6054817208854e14d8815208d9be14799a20c1993d205dc7e0c19ac51fdd81a14d988d1f9c4e231c429f0c1a1ce03a402f00b829d0a5c02e0a547d700b8a191bdc02e1bd45bf00b85bd0d5c02e0d547d300b90591f3c02e41047bf00b9fd11dec02e666477700b95111dbc02e63041ab00b81a91dac02e515469b00b86990bcc02e0bc46df00ba29d0bec02e0be46c300ba1e91afc02e33046b700b9f511a8c02e3bb468700b86851a5c02e307405700b805508dc04a2f68bde2ca82360e946932008c3513ac4ea70f852a73644eb157853a6f7446f13a846e15785666614663157856665d45838f494ad14bd2e63d792f10eac02e51583a911bdc3a15699f5105cf6654c411704594f90abc016105407701d82ad105c69e14143f37af8a790f4c02e0d1868500ac02a0b7c1be47c415f7be843d00ac02a2f091760cc91c5013c79e1fe815d00ac1be45d83f20f482e200a911a47191f219387fa0d89f3a89990dd00ac04e00a82dd0fcc3d206f8416206917647c91c62078826465a1be44643d345981be47791ae0ccc7fa00442e310284124fc42df04183c255b41bf45d801610f91c620081be004426b14e9c0d086c53a70041bf3038f2203f8dbd06ec3be54c41a775a843d05dc3d27e8802e0f48bda2ca8bde005804a5e783a684a9f52214998e29aa00105cc2ce4ea87d63aa889a7cd41070f0837101ec3d601e410300b979d03dd4ce10f407b00b86a21f681022e380f6)))) (q (q (q (ReplayFast.packedGroup 6 0x1293de52b8b660b387124be867204d89ae5cd9e425c380de2728e763a48b161e983191c4cd363769fbe38183e6256a1f6704837e5c397365d0828e1c4414f23a8dda3818d367ef9e325c3a2660128e224f794ae4be814e071973523acd363769fbe38189b278c970e8998e2205693de4be850a05380de5ab86725cd88ea52b81060f0801e2c6c54e06549b33769b7a33a813234d9fbe3818b1a4be83e62569c122f7970e5d08a0e26c4b1b3769b7a33a813234d9fbe3818b1a0f094ae26b9736790970e0d3a21a5d04b1b34d8dda7ef8e067e8a01a5d0a21a5c346630f986612c5d24a59546f321886f21994b0b036a069287c16e0dd47570258a791b5e1b64be464b1d48756192462f6de8a1e18b419706586d6157852a6294afb21f80112b9cdce2b5cb7e37f4aaf71b9cb66a190f2771484f218884d287ca1e29297d1267c2f20eb45d326785d12a7caa2004484f0eb9f49156c55a2138566157997d213c84e7054a8b27fa1e1298ca565bf4a5f29897491f2ca5e1f2853e1599c991f2d9a214e87c9297dca2675853675f4a3f24f901e4098f76392930204d80c9285ddc64639db1284da926a0853a690451b146928522ec3ea22e4693128869120ec4b620e438f6428d7e0e34a072ff8c89266db6e2259b9922fc3760bc837122dc0ba01548a736c88771cd869521bc3864fc484b0fa80160dd83728fd854e54c484322a8606143483b12b8dfd1cfdafe271469312a8dfd196c0121a4a155089c2264b546532008079101c3ea00442a71cf9ace727989672484063a082a5067c07a1c0819d16fc65219692f510dc666098818e10d41bf06f85bd156dc3267c855a76847cb75f853e67347bf24f930201a98111edd912637853a628473f717853671246df027929d199c10a1994263691873e1578261093c24e1b7853a1579bd91b7dcd614a9c391b5d86e14e9881098c26269146b767d853673545bf16f83751abc6ae66c856673646af14e853667e46630968bdd118c46289d45d37379dce14a9c41063d526532818e51744eb13a85d1113c44e6628de2118c662675855a703444f6629d56378a271073c1ce229441701080264ab41a388d9d01042c10a14e852a70c410b6f4855e730407b01e96d61ad407b105810a1ad807a1ab93f202586b63b0801501ec1a201e886d105c10a068807a1ad801614886ae11883d7559883a5198842577410b1ad83d61ab810a48f86b68fd8015042c6b6005a3f61ad83d604286ae22d86b60f586ae005861e3678cbe1ed83790f5c6b60d4c50600541a31ad81a2514801651e963e14180923b09531068c3be1ad407b1ad900e01e81a20fa86b5068c07a06886b600583d67e885067dc83de1ad41a31ad81a201ec6b64da86b60f5946e005858e01e83527dc85061ad807a0f683df54c801501ec44e06186b6005865601e964a2848a0658c407b11381861ad801616381ea01e802a0f743d751b86b6005844e07a807a00aa41e55981863c883d60f7d60a906850607883de28e8416691822622a801214e941668f43d751b844e1ad8f22907956606180161958f4a00a8db60f586d659286b6005844e2b58a051b5c6b6005844e58496264e582ce19581861b79faa43046b701e960d115e3f64fc444f01e960e1b592d50e1c0168fd923d0bdd9ca36741a31aba24a0fa8f2223088be21297cd01ec07a4b581a20e18bc221c802a7e2801221f8db659082f651ba3d611396390bdc3862f080128fb81a20bd838600a88722f09f8a36d964224c83d258c8fc6588444f1628685068c8720e18bc27e2802a0688c061a141a300a8db601e83861ad83ba559893211381a24b5946e57b96426a79631113c02a36d838601e86b624c8baa1ef86964b595ee59096324e98a4a3f187920b4845658880da4a9844e2e1890281a46b70e18bc28fb80110f5c7ca1dd43bb36c87be1a64387592807a0f192d651b8386595a2667aa93a658880de0aa95fd0e1c07a0f1946e4b58f922dfa22a7ed93a658e8aa65889516266879237395ed01ec3ba1ad802a1b4807a21c83867e2407b0f5887201e87da21988751add5fe4e983ba51b983e3aa8e92793964a00489be40087fe0a394320de43bb5528a3e00a93720ee95fe58e9632285815e0dd87fe1ad9b9d28fde4e57c80121ff815d28cc0ba1524a132d68b564e849ef4a98b1d26fc89200443df0f7852120ddd8e4fc482b20a8835253c06a2a2451f14780151c4ca1249f42a71c482a5040c02a040489f35f9f051bdc16a1bd431328788d60c4820607e89ee79147e33f292063f28f9e3f0831e2358bb28e381ee7ee464386893a918eccae1a5458b34487e10c4c31207c8641151e26a8dba31e7a88546162449b3ef93f10f1c63a0f1810601281320a383c27e88bda2f79eb62ca8a0e0e9817a126889e4cc894e50889ab03787aa3da494f0f09fa2227978a5e0489f5e2894e18e83c6126930e2a8889e0f09eb65e293ea5e283c284d97722ec8bda2ca83a605e8b3e041828e) (ReplayFast.packedGroup 6 0x81080de1a39db10a7c4be1249b1675f9c6e76c872a73840777099a860a498e20db83fa07f9ba68fd83666c29dbe01980ae7718c2e113848a75f83061ca842a0a78ec6249893e3a19db201d8ad28f3444f7099dc630b98e20199a863409c6e135996e1c79d5a19286f90fec2926a19c2622d80122f0a2664a1844e1a983fa4be80fe38184364d143fb00488b643180ae0fe856e6bf9cb60488ef67b489ce2758ef276f9e722afa1b22dea01a77183666c59b0a2bd801a4cc444f22d801289992866e983666c2830675f848a71b85da4b0436f00483ea6e942936a19c2667a923e18589b20a4844e638836e40880110dbcd9622d8a06143849271ba1760db8ed5281c0ae07b806e04688b61799c6e1e6a1762738ee239280e62498abe264813d113d23e13082930a49db27718c5a7098c2e67a861648f88b611398e207b80ae24f99727bc8e3e39384e23fb8a3e85d8c9a71b8d36179850d113d23e1239c2677199ea01b923e3409c6e85d8ed63b98ebe3fb9eca12e9c267718c2e11382321ac4293771923e281829212e98e10a4d23e0a48e3e138a1762914a3f21280110a4c8b667a81ee4319c2602b8c2e48f990628f9b0a0a48a471229c6d0a4c06e04683fa85d996e3b582923874a3f70999ea07b80ae01b8a85281dc267718c2e67a806e48f9d7e28198e207b80ae28f9b0a2918a8728780e5291dc2675f99ea01b8e423afa14e7b9a24528fc06e1ca8306596a14d287c92687b4a0775f9c26259848e71b996e1ca89f787b9b0926cda8667a811a76f81f626c98e21e5848e71b49b36a19dbe67a81f604689b27719dbe6a18796277c49271b49b330b8c5a3538942556479b02d85da6e0479702d85da6e1468b85d9c6d03bd68e25080ee1e5879a7cb868903bc0ee32887923c4494f2738d2123ec3666c248db1ad868122ddba6213c3e6004424750d879e198414316a81421a0800e0918f09209d8fa00446f31259c6d1afcab200446b7771894e6549db1159c92624f88fa76c454b71b85aa5269c8908ec0ba08e85490c0c3024c241ab1aa81aa16444e71399a4d133cc5e2368c9910bc08204988b50e5cdce10b433b0d087dd0b1c2c60ce80a21ee418700a815b1f184ce30f8159054c8721988e0e053964a7ed9f9e10da2224b5946e054882606141531988e0e5928872053a22251ba2664e982ce7e792d619d8db65909fb620995fe7408eda0d888923a98eaa3a49e6a5888a8e29d96320549639061d5fe89993a60b386623b683623ab8fb271395660e581865888a8e29d9632394963914dc9b602681b1133c7c62b9443710d802a36d9d927ed85361428506008812a36c86863b0876e48f84ce09985e61af8c8a281891215945372df802a14d817736c81761a54537212a22214d9d920d98a3a1bc4537888884a1ad884d0a9c5360a946b71488b7e3738692185443710d86b6269c61621ac54e0de46b700a8db21a58caa079850510dc02a36c869632a81e67ed8aa28888db22338a822ac8ed229ca16e212886a2828435183caa279384150f5c69e0f58dd240e4567185850a18389c511ac46a1ad856614e99ad1b1c6c636b43b30ec8b39266c7fa198492f0cd89a5133e3f620c923d06fc1be63b9dd224f9dd906fc1be63a894277541bf24e84cd03ec0fa06f48eb36e8695238c9de00548b37449dc63549dcd0f8c3e27db4877033a325215cd663609d111f4c3720a0a129072cc2a07246bb29186b91cdd51e5d243b327d83b1198c07a59443a33198d210e4debe1f38a860d543030c09aee1cb9bfd0c0c71a1c59ab9074c45648f41cb24f8c5e28f8c9d070c12e049857906dcdb237d802a0798db618686320c081b607481c207288560e886fa4fc852202583d20159e9e2b19ebe0e489ba0a3803e1aa9eea59c46030bd93f10c0c7c621842f728e8521079c6a60bd41c72e387da1cd415b2df8875053cd367ef814e056a26650e415b05381c65d5401f3889e32041804a0f0801e6bf815a1428b19071c6620c08d367ef814e687927278c8e225e59346037867607194ee041804a0f082f20078a1e6bf815a61486021f441c70538d367ef8e224d19e325e581e607188b25f7466334d9fbe05388e2198934619d88ea5e5814e34d9fbe2dea20a24b48eb0538d367ef86624d1867623a97f67e883c224bcb1653b804e5bd48eb0538d367ef86624d1943e2c5466326483e6256a1f6704a32e5e597de5fd892e235828e26686620df48e35d5814f34d8dda3819fbe0538d7e3528d7a3788c92377970e2de9e4278c895a5cd9b7a4be898e899a20a4f794ae2ef9e6e3a7431b78c9f3e29a98fa81f414f0538d363769fbe0c687136bf9e328fc88210c6cdda6de8e060c6974234d9fbe89993de2bf8b150c6ce0634d8dda7efa2664f78b660539fa270498fa0f08b1613d92fa28394ae1e99b7a0b3831a5c39e425cd96ae4278fde2c495fa3aa431b2d980de79a8e9638e9e5e41c88e22c48de5053cd363769fbe38188ea0539b7a33aa266)) (q (ReplayFast.packedGroup 6 0x7928ab908cc0aa74480726389c8a1388f022a69da1070c88a76840fb0db807263880aa744805634080fa070848671b8d5a13241c322d88b236792f503ec0fa75f80aa2269d1104fc59a165852103ec07263880aa744805634084b211f88b271b85aa72284e23c088d901dc016022840a10b81261d5807609ba13a80088520ef83a901ddffe0f680f901cc05607088b6022807201d9ffd01cc0aa340805612d88b2771813e71b81c2744807272d859e339852222d89262599db230a84ce8a689921d541c302a807201581c2072c48271b41c36a19cb6339805631882f64b14073015813e71b84ae01c413f120805501cc05604e857267a80aa744813e3b58bf60709a8607c811a01c41c302a805604e813e1388f0274485aa75f8d024019da2220867e12d88b104fdd123189d7e78ba17676890066a1413b015808a3b040ab01580aa047c4a663840ab6e980da015811e11e9c6e15a88b610184aa771813a76c85360298c5267a80aa7a88566255813e143814751f801102ac056047856a22d813a76c853667a840611e9c6e264814617b80a9051c8b62a7850d04fc58e17b946207b9a8504ec056047856a22d840612a9dc611e9c6e3188c2a24f813a26493024638f7e16390261438d36326413b015811e15a88b612a9dc61289d7e11e9c6e81599ea37881c9047c05672d84a212984aa11e9d7e6389dc671b80b217080868628ee2392811e76c893e6a5854e6c2411f654805502ac13e6a1407301c8055021c05615d84f204799e901cc13a0518072264a11676c40778998011015c8b6015807602193f248f9ba602a98e28fd80ba08c861a76881c271b8c627449c266bf8b0276c8c3a1098eba3b384e23fb9e2e75f834208e892625ca17e77140ab0709c6e02181d202a4233015808685993f1070c056021a35a4fc40ab021923e74480767099c8a57d829d021c056070861602a874e02140ab3188c5a02a408707099ea01d9c260219dc612484be71b9d7e08c8ed63afa12e109872a76c9b426c2423375f80560a49c25043df8e76c408702198e2709a1b23ae84e20158d0208c810e71b423341a85d60ac41c3070808663880760159c2634082820a7856e3ae9cb61f99c6e1249dc6316810f1229d7e08c810d0a0c8b628f850e0048aa22a0833d070dc2602198e2019807601588b616385fa17b9c6e185a18a3b58ebe0a7812a76c8c3a10a81c20fe9d7d070c58e02198e201585fa71ba18a17b8ee63d69cb633987ae12f9dc504ac9b60268a79021c05612e9d7e014866202184c27714087340823101dc076638808612e807663880861bc805676f80766388086744923e35793f21319c26771808207088b616aa42a7ff8926142a2c102ac9de77140870219dc601d98e20159d7e0149dbe1988d5e1309d11021c05601d98e275f805276f8d4e198405302e9c26891872a00a9b0a0218282014842e185407f75f9c261099eca1079db2771872a25b89f501ddc260198076744807e04a849202a9c6e75f82be0fe841d0afdc260158eba138829314082b104addbe3409dc68b48c2e52040ab01d84be744407f01d9d1276f805601f874e709849271b806672d861603880aa12f9d7d038c5c28628ee23928ce602c80ea0388a2a2969b9101fc0767449c260199dbe0158d02771a2d230b8c5a2508c9a4078ebe853807e72d86162c39c6e122a3fe75f407f28f88b617b8d9a14340770369dbe0158d0222d864e4fc80767718da264384d282382bd01dc076015864e4fc807e2749c6d01fc64e48f9c2676f82120198242249893a76c8c42026882623f4077193923e4fc9dbe3578212015854a76f8d5e084864e340861201d85b2768859a6e9407776f88b64ae8da23349afe8f692b1015dc266a1829201d9d124fc85b601598e201f9dbe2758d5e8fd9e7e3c28f0279c8fe62f9a11d01fda8601d80566389c260a493f204a850a01f40ab0c1a3f901fdd120a78ebe3c18d5a79f405701d9d120a49c26113849601580aa0309c6e16b8ed63af807e02093f204a88b62a792ad015c44e0a4808201d93f204a9a8674482e234080563678d3612784c60049c6e75f860e226a18d125c0763408da6113c0767449a8634088b61139dbe08089d63578a024c8444f0a480766a19d1216d9c26113849e1259dc675f8c2e115889d113c29201d93f204a9d126a19c2671b80b616b8ed63af850a01fc42676c89b6259a04101dc2926a18076638807e15b9cb67b48ef253d848e1a2407f340807663882926a1807e12384c276fa2d271ba1aa339a3f672d407f01d98e20a49a8670988b613084ba771848e75f8c2e71b844e1058a722c09db201f996e1c0a245113da8671b9d7e0a49c2626d9db201f996e0fec72a8919ee66c240770369a860a4836e70998e20fe81fe76f807615b9cb67b48ef279c829f86c9dc66c5842676c40770a498e26a1836e0fe9ba60d99b0a07f9dbe709806602b88b60a79dc601d8c2e316850e34d801289983c22a89eaa2a0851a) (ReplayFast.packedGroup 6 0x2158fd1001c36e00398e21308006771400f0009dce0189a86182805667a820a8cf9dbd001c0626a18002773a3420189a860019c6e017805667a9dbe6e9962a76884a6709806e7b28eba3b284e239784ba75f80524d8800e1988a4e0524063017805667a800671b80b607b98e2129800277399ea709861601b85f213084ba7719d7e01f8eba13893627e08e2a768405f01599ea0009dce22d805e63884a6185881a17c9a8614381f60d2405f01599ea0009dce22d820a07b9dbe6a18d9225440570019c6e0009dce22da2e672d9ba601598e202c805e75f807601984aa0259dc60218c5e29e9a860d99e626c28ee2018830639280ea249893e034406722d9ba601598e201780760019c6e75f80027739c26135806636388422549da26a1874607f9bb676f8ed66c58ebe76c8c3a02e842901dc00671b9d7e02c8002773a2e672d8576709807677180aa6a1962a76885ba1d184463b58ebe2b380bb1ca88f902ace6207f9db26c59dbd017c4be01598e222d84a270980666e98002773a2e672d800671b9dc601d8086105805e0d98d366c2850e163906a3b58ebe853871e1c09d59021c056638800671b800277388b62648a9e14389521639a8628581fe26d9dbd01de1b23ae84e22fb906a0fb9a85017c00671b80566389ba60009dce8b99cb622d805e76f8d9201da1b23ae8ece2fb8fee6a19e0e249985501dc0027739ba601598e20179dbe364800671b88b614389521639a8661689260378aca01ce26650d405f0009dce8b99cb60019c6e22d81fe2509a8658a9da216e906a3b98fee7839c261d58575015dba60018002773805634d8d8e0048aa212e84a67719d7e3789dc671b8c5e0208002773a2e672d88b67098c2e2ab962a29e807676840576e98002773a2e60019c6e22d805621084ba25484a61309da275f9a867099dc6221874630b8de26ed8aae3b7805e3d087b21bea245015c002773a2e672d85760159dbe12e9c2675f8086768888601c87466a184c20148f3e771408758a9a861309dc630b8d7a265407775f9c2616e80721d19a86112805210840737099d7e0fe9e91017c396053405715d8002773a2e672d88b60159a8670984ba2fb9e9275f8eba1ca84266c29db2259a1ed015c0ba18289f253740070009dce12398e20018056364847a0179a8607b99ea6e98002773848e6388d9211e805e6a180ae7098492771a1b23b28e4a1229d7e6bf816a0d99b0a6a5892624f810d017cc7e1fa8d2a18540570018002773848e63885fe22d9dbe08281fe67a9a866e98876166848a4a99d7e22d9afe0d99f760f095526c240070db8002773848e63885fe22d850e3649dbe004820a07f99ea6a19ba60f08875000c056001800211e805d000c006015847a00088b6744808601c85b616785b216f9a8672d88e27684073021807276f9d1235780060158d0222d8076033408701ca15d01dc07276f8d5e0018056120847e121845a6389d7e03b9dc5001c07276f9c6e0019d12357805e01d98e213281c2021807276f9c6e0019d12357805e01d98e216a8d0222d80aa8779cb502ac61a36992b9021dc6e001805e01c9dbe7448d5e0009a8686a8796339811a72da3f667a407704e8001017dd12000807276f805634088b60838202084866a0e699ea6a198e26e981261d580ba12d8076368852e4f883c21739ffd001c002015805e00198e201c9dbe12a8b921ad405f00198e201c9dbe015820a07f99ea6a19ba60d9a1226c284a272d806275f830603840071298055000c07276f805600199ea000820e082811e7444003015805e63881ca015805e63884a600199ea01c9dbe7448d5e16a86823c28f0653d8bf616b8002751405f00199ea01c9dbe015805e02a9c6e0219d123578242050892624e8992034dea276c4087015856a0219cb502ac05602a847a74440ab02a800601c9dbe0158d0222d864e357852229f861203385b2768839e6e940cf88792b902ac00667a807276f80566a1811a27581f61e69c6e12098e202b8ef672d856a7448d5e16da3ea2faa335001c05615d9d1215c9cb61678ce601c9dbe357800663880aa7718c5a12b848275f9c6e19887e63be8f024068f5a1a0a19278887a228a8ca102ac4b601540070158576744857272d859e01c9dbe35782126fc8682001800e3c28f0239187e60399c6e250848677140730158d0222d80aa74480726389ba603e820607e99ea6a181260349c6e11f848604f80ce75f9dc622c9da22208c5a16c823215ca19272d8f023399e9a3f98d0e13b89ce72581de11686f908cc0560349c6e1219dc601c98e202a9d1203e81fa6a1820667a88b61d5812a2649db24c08c2a24f94b5034c07263880aa74480fa08199ea07e9a8601588b616a80d21d5812a2648f7228540d302a9d1201c98e21c1807263880aa74480fa07e9a866e982320e7805608199ea15c9cb633985aa049836e22d86766e489ce218a16e19e80d208e8bce2ce889a1d99d7d08ec1260e7867a21e87c20d99afe))) (q (q (ReplayFast.packedGroup 6 0xec0167ef8dfa035802a36c86960718dca36d80fa00d8692713851218540370059fbe36d80ee00a8db21a5800a2b2859232d811a2be80c1002c01603b8aca16486467ef80d600a8db21a581c632d8dca36d80be04080361f199362179c4e117803a01b837a0dda3be21e800901bc016713802a05a81561da806e0d981b60e9406f055816a1da9c4e0c083720fc84ae15c86f601b863d00dc0167ef80d600a8db21a580ee2b285920718cb636d80be00488a62cf80261be885e71385c68ef99a6075803600f94365a3973e5c68bae17240372628d721c99b11009c4668c29ee61c0837a00d802604484d615d84d9040c0160718db600a83f621887d205d87c60ad40ef00580d600a9fbe36c86960579432040845e042886205d87c603ba309042c016035802a7ef8db21a58dca32d8db6042810200e86aa117a15a057811a0eb87c60e5411b00588f27769d1e7748d7e07586e9040c0167ef8db600a8db21a581c650c80fa8568101043c0165c3410b0059fbe36d80d600a8db21a581c650c80fa8568cb63728ab600e8103144852103ed1260de40ef7b98379038dd621c59c2d035c01600480d620180bd035c01602ac0aa02f40c30058db602e967203380c22e98ca63fe80d63f19709035c0161aea0d9033c0165c840c30059672235970d02ec0165d2409700580be02a8db602540ab00582ee00440970058dee00a8df624383d21d6809605a81568be802e0d5898221883ae027c83a0c98065025c90e0259b460cb837d025c90e0de827e0b140771b28017025801601da3f6408409702580d600593f222b9531025c0760fa80d60f783528ca85ea22e408b04b891d021da4a294407f6a28d4a6a0407701d807e004407701d886d01fc01628e801602a807614788c20f6807e3b080220278ec2142808a1fd407f4e788024ef407702a801601d84a60ab80121478ec21a7847a025809e1b785e222a86da02e82a666a99d265187264de4077004807651e80aa00a80160dea3f64b4837201f841622b88aa067810a196941682b8db21db829501dc02a00580c201d83768fd807e196868636d82ba84a827e10583d2096824e02186a901dc0161a980ce282807a02a80127b9807609a88a2040941604240cf1a980161418615030c3660ab861502ac0c20ab801603581ba00580d618587ee035801600480c200a837222b88aa033826a199868602a83d5035c016034cec2025809e0de40c300580c218040cf22a82ae00586661a786ce86b8c3620f9fed030c0168fd886a0e140bb505908a82b40b702d9cce14a9c3502dc55e14e9bd5007c07e161801e02d80ba01f80c2161401f02e807e161801e2a880c300488060bb401f16186164fc80ba01f833250d85160048bc278c84360c680fe007879e09a84ba06580de5e4401f78c9436216972e5c29516037801e529403b246803902fc0be19840bb198807e02e80bf5928e0e58340bb198807e16180b710d814d021c91a7d8407f212887200a85860f886164fc801201f88aa22b83be0d9866609a808619686863728db202a946e089a2ea0a5a30d02ac7261c89abe14e9aa5021c6ce4fc407f54c858501dc70a1c8821a6f140670198b726be406f84180d5019c0666ad871a6fe40671cb9419018c2d6017deaa89992860f18aa24be86d64c3931e4a592e287083623a98ca65d7933236d834e4d19f5e0de40570689c51014c03604486a28a2400f664853e711400700c92a612988160e28615000c006003801201488b689992862a8931e0009dce7aa930e0158b7e88a9fb63b4932a36492da81d878e3eb93323a4a372151405722d8006004805221ca2664a1800e0f192960b3800277393461ea86d64b89da21cc8866193861e1264053003801200188b60b592f9003c00e0048bc200180fe0db814d003c8b600380120018f2201486d6768405300388b60048f2200192fa2f080fe2df80027738862219873a373858e181863218a861e0b89d126a19c6e72d852219b80b6048802e1118b3a3b88c7a39a894e066400f0158011001c0120038006744800277388b689980526a181fa07c98e26e999ea0208bce0d9805e34d8d8a2a89eaa7718546205a0820449db203080be30a9c6e11c81663768de2222a0b275f8766768405f01780526a19ba60038bce899800674481f267a81fa6388082003800277388b634883a23158c7e31d9dc671b80be7848d7e0448ee624989663fb9db230a8c99017c05e0009dce0019d120149a8607c99ea6e983c200381fa638836e89982e222d8d1a29a9e4234788161a5a2124fc861e76886860538fd1017c002773800674480526a181f267a9ba60038bce07e98e2020a26622d805e2a09e4204480be31d8d25017c0526a19ba60f0818d014c052015c3c26e94053003800277389f200188b67bb912a4fc85220499ba62f38e5a31d8fbe348400f0db8006744800277388b676f820e080821267a9a866389ba6049a2de76880120f0977a84e862234693f212d9dc6) (ReplayFast.packedGroup 6 0x2018afa07587c600d837a50c80f20d084ae0ad9c8620d84c608f9f6903cc37a50c84f61f080f27dc8dbe20d8c3e0e540f3002802a36e88ea043863a119858a13480f22ae403713d802a0d9836a488a21212c84ae7dc86963678aee31ea06a1d88036017435f4a3880e0d743ab0dd83aa004800a01e880634d8afa26f81d60f2801220192a600243cb1ce9b626da87521d79b5e6cb87166c684b215c84ae6dc9b3e6dd98523388c26300994d0eac012002807a2018d3626f81d60ea92a66d884ae12c847e6dc9b2e0f382b20dd85726cf9b7636b8ce23098cf240d8e1a13e89260f2961d0f3c1d6004800a01e88064a983aa26f9b6211f9b2e12c9b723178d3637680f615c9b3e6dd8ce2309874a33c43ab004800a01e880607592a66c6872e1c59a9a6609b5d0a2ccd61ee8fb624582890a0d8e676d893e772422f6219c6224f9c69016c97e016805d084c3ce19840bf04280fd018c0624b880be0ea406308492e289992862f0806203f83aa0428db61e142132f0806203f92968888109050cb7a017413f7a5805d04ec3b67dd8b82795837604987f2077408b0a080de084403300c806204e808a047855208b411f4fc824a185403300c81137aa805d00cc1ea2498112154808a04ea26600c838a29b4113022813a2a093f218581124a9408b04f855208b83c6050805e8e58a822a8808a23c811d08bc3e68948375022c08a04f855204e8d8e20d4143022a39604e8a822a8890e2de897a8a09f16026923d022ca8202283e689e408b04f85522a083c6022413f2a098fa04e86162a08aa204fa082026890e2f1413f2a08bd22c89bee25e805e04e93f21a9811e36389f904ec22e0f1a266050813e2a08aa263e813a790a05a8aa805e7ff811d08bc22e04f8a821b1422f05083da0f5822e84d43d70f6814204f8a821b483d50f6c14204f8a822a887560f584a63ba8a8204f81422a887560f584a212980627ed805e7a8805a36683d67d3846a1f286ae290889237882990f5cda22068521005c0162a243cf00585150cec0160ce43bf00587350ebc01618b43ab00592f90e8c016297435b00583590e6c0161dc439700584dd0e4c01628d4387005843d0dbc016160435300586350d2c016288433300583ad0cbc016216431b00586e10c1c01623743030058fd1064c01606442f700595410bcc0168a542ef00597690bac01651142d70059b790b2c01624842c700590f90afc01647742bb005850d0adc0160fd42b300587dd0abc01659b42a700597110a7c016525429b005971d0a5c0165c6429300597150a0c0164ba427f005972509ec0165cb4277005973509bc0164f24243005969908ec0165ca4237005974108cc0165a7422700593cd086c0165ce421300593c5083c0164f7420700596a9080c0165a541f700596a107cc01621941df005885d072c01655d41c700594a9070c01652941bf005949d06ec01652241b7005944d068c01652b419f0059351066c01621841770059755059c016583415b0059751053c0165ab414b00596a5050caa20509eaa7a8805e1a9813e2a084a61c3811d050c13e2a08dad04fcc4604f8d12102869504fca8212a8da504ec6a683e411f005805a21981be21f8a2d022c08a28041132a893e220540fb03e89c203e8a9287b8379043c2e236b86c236940fb65484561a98a0a00740f70358db603d837a44985124a9852103dc02a1dd8df637b837624b8379017d622005810e04480f689993ea03e97922a896be4859e4e01783c652ea3e60d8804e4db864e197866a5e0959e0ee8b6a1519f5e5e5411b0f383c503ec0fa5af410b005814d03ec10e03e810e04286764c38e067e79795042c10a89993ea043804e588410b005810a05341130438bc203e410b88894b9040c016298960a27f40fb03d8e0e004899a5af40f75ad80165c180121fe961503cc0160fd8c4e1029f722db81ae1a540ef63589a260740e305584fe15e40d72b88d16030c02a1a140bf004800a1fe807902ac3068e09b65025c2762b49ada0a6827a7399f721bf807a056a08901bc2ce79a403b02c87bd00ddd2262c893e746400b0059fbe00280d600a8a1a2088db61cfa1ee028a11a0f4400b002803a005801200d96e900ec0160028e0e00496f200dc7fa02f400b00580aa00580367ef8db659c80160029fbe2e18036033802a36c869632c82ea2448096464a0da7ba8ffa0a38ca62e988d225d8ac203c80f500dc01600291de5c59fbe00d80c20ed93d200e8db20b2806d030c01600d800a7ef91de02a83720dd80920698db21da806f0d1869500dc01652880364f482ce0029fbe5c5803b00591de36c8db65ce80be1a58bb208d82e900dc0167ef91de36c81c61a5400b00580be00a80d67ef801236c869603b85922b2800a00e88a662a8b2a1df86fa00d9c4e11d8016169882a59b403b005800a03b8aca1649fbe035802a36c869632d8dca36d80be0048dfa1f1993600e816a055806e1a4811a0eb82f20e4406f005830226780e1)) (q (ReplayFast.packedGroup 6 0x3c03a021807e003980a015800218580be03a805a11b982224e8f8239380ca02c811607380ae03940b317b84920ae999207a80b203940cb00098223e08e4e24e856208284920329bbd03ac00e00e808601580ee03a861601882ba07b85ee07340ef01581460038616000803a01581220ae403b003808601f800200ea0d666280122a9805e24f80bf6778562706403b015808601f805a04e8011003c01200e807e02f805a003800204a8086015814a0178aaa01882ba16385ee04880ee07b813669e918e68c414b00e80be0038056021807e05299de05880620ae81ee17b9a79058c07e0168056099839d052c0be00e800e021893e01f805a01599e603b8147099837503bc0620ae81ee17b9a8100ec07e02f805a04a808601580122ac8aa6018805e12880de08b82828979d7a00e9d7102fc4aa015400f01584aa01f8002051812a0038086015805a02f82fe0a0995a16380ee0ae4147677853e72a412b11e805503bc26611440bf72c853e67940870c880566078002158987612a98de0008d620048056607856261d847a621807e6358c3203b84a263281d637886b240684e202182ba2399f9e5ef408716385ee85a983101fc05600080be021801201f981e0c8856261d847a12884aa62198ca63781d60ae85f217b98e634e823d01fc012021805602f800201f812a185847a12884aa00387ca67981d60ae858e41a8ee63fb8c267558d621ac412b01f8012021805602f800204882ba03e803204e812a2de8aa6261a096366412b7e381270088389048c58e17985f217b999267b992a3378c623c7a17501fc012021805602f8062000856208281ee048812a11e84a204981d60ae85ee68c80b201f412b1d381cd049da6a1189d7617b80a60ae80fa2a99f8d01fc442004805602f800207582ba16385f217b9a2612a807e6a08de28a4412302f800214f80120218056185847a12884aa00387ca72c80b20758de2358840e0ae411707f820a64a4087048805e02180be04580fa26d80128fd8062065824e0378a5a01c412304589b60cd4087045801278c80867a74117654805602680be06c80620658a7a09881fe09384520d99f8e04586a60009ea613a80120419e363589521045c95601580be05182b903ac26604540bf02f809a028884e0df40bf02f834e0cf88f502fc05621380be096837502fc84e2f5801102acdb60424097260805d022c1262a880320f18a72076406b2a98011015c27a02f81d20f28056121808a04a8342017809601a83aa8154097022827a0f28056121812a0d0805e07480be0ea875501ac08a04a83ca01584860d0805e07483aa0229c82139812262b80ae02f80620ff840204a827a0f2805612181d20b88366025827a02298ae02b812a741806a0f28056121834203a847e02a409762b9d0601a88c67438e3e3908e163dd80961bb412b65483c9022c27a0f2805612181d202f8062022812a26d853613981fa05240570f397660f383ca0f583da6549d0e714800209583ca07480be09e9d060d0995a017858e05880561d58a663e343db0f28f7209e43d700082560f281d202f806209e81fa139812a3dc80890f3e3f609e43cb11582790eaca8e00441d3074827a3dc83a902fc0be87c8011095d8ae149989102fc6be004827a0959d922f081ea02f40ab02a9ced0ecdcaa24e9cad09ec0121e282790ead952016434f25680110cfce22004427b0188556148812f04b8509022c08a00085268fd9891052c00215085268159891022c6720228012052809278c805e0378071024c1ea29c8a7a899809250d8106037a16e070de42017414b022801207e867219a805a0ff9a7a6a08bce24f805e78c8eea260829609e890689983c250d81c24278149022c1fa19a81ea0168a9e29c801200c8aa689983c6017834e85b80de0229a7a23582250a2c58e0e18a9e00480322a983c6078833e017828a60c439f6179ba224f9b990d0d8ae3a89d0d0cedcb224f9ca90cdde9600442ff18584a21f2428300481d779381d5078c06200c818d075c0322a881d61e0a2660f19eaa01781e27a884d5078c6a607880620758d36016822e36480020a0823e037851a0a2da8224f9a7908fd8de0bf9831075c6a634d8d9636380120008032793813a62198e66368cde86a98320f181e104ede4e36598fa2a886a6334805e23c8062037803289983c614681e269f893a69e4037004800a01e88064a98012002807a1fe8afa26f81d600d9cf204e81de03580f104ec012002807a20187fa03c8db203d80363738f3a03581d62be89be73c83aa00a81f20e789da095802a6bf86961628ab903ce1ca5bd403700d83aa03c83360ac800a004807a201836603d40f300d8012002807a2be81d600a80f20ac813a1be819a73a871a6b740f31f6800a33380d603c80360ea801201e880600a823e884843203d8db637e86fa27b88227eb815624081de1db828a0ad876a0ec423f00280d620d40f300d83aa002833a03584ae20d40370ea8012002807a) (ReplayFast.packedGroup 6 0x174047545888605c404301180fd00bc0021c4402305696f201a800a06194ea002a26650d983e3aa8e9201a802a2f080fe07a800219884f60109eba013806e5fc864e0178dba63e8b6a1a588ee7908bfe8e88cba00b82fa803837a34b828e038830a0088b0901ad68e06696f219886fa20740670178aaa018405b2a9805d015ca8e017403f8168db6008c0220da8379008c022000801e0aca05a7a88b6e314840a1a5802e8e8402333e9ea2314a05a102869624480a62db8db600f801e008836a136845e1198c8231f831a1028002367838e1be81de19899a60de81560d582ea01d889675b4043091832d00fc36a00085760de40230239b8e3128aea27a98fa002401f8998009000c01e0348002115401f00080d248f400732b81e5000c01e0008006185401f001850617a86a6000855a002800201284360428301001c86a000e3f6001802200f801e12a84a6019805e0109952000403f0018022093803e01084a601f805e7a880030168001001c00a0018056899825a10d800613084a602084ba00784ea09a881629e810a378a01a29d82620f09829015c00210d810a084400709686a6365800a7aa8aa20f1808a89981e2017a04200381f20019836284893e6a340437349df214e9db900fc4aa093403b7ed8009008c02200e803e2a8807a01780622968a0e89980420318212000404301e805e0088062296803a00f8aa228a97d900fc03a01e805e00880622968a56283803e03e89b900ec00a2839fb601e805e008806228a8a428998bde0f0803a00c93ee0a994be5e8a2d65b0403b8998a0e7ed807a01780220188a4229682965ef943653080de0aa96c5008ca9601e805e00880427a884aa00e824a01a404301786160478002065893a25084ea6a880b500ec00200e87b6015893a14e9cc9008c8322a586d201e850a1048a0e008804206a83e678140871ff8001019d952019407f12a995225f407b0028a0e7a5406712984aa25f405329d805d011cbc2002403707a864e1a9819208840272d8841a2b740173a4894a8058309004c18a8df95161908fba2208e7e494400b0218016004800a1b480d650c8a0a28e93f1005c00a02180121b480f6148923e03581263b04013021800a018802a01e80d600d8db600480f604c8db26bf815605a86968be8dca32a80162ea8066040834a01180520d58dfa01f8b8e00981dd01fc02a01887ce7dd817a28c8bf21938d9e5ae8741014c046021800a01e80d600480f636c802a1a58db66bfa2fa32a8066372816a055807e2ce8dfa2e382b684a92a627b87d201487d61d04047021800a01e80d600480f636c802a1a58db66bfa2fa32a80662468c7a011407f02180120028db200a869637280f605a8db62ca8b323f583920dc9b468374067372816a055802a2e1834681a802e1da82860c9883a07782ea0194017021800a0048db200a869632a8dca03d8db66bfa2fa035807a0ef801607c807e2e1834681a802e0a1809d01fc00a02180d6004801607c8dda34d8036384908640a802a36d821a0ef80f66bf82920558db2144869632aa2fa04c806201782ee8869dd672f8c26789401700d800a021802a36d821a00480f66bf829205a815604c80621da83d201782ee0058b46826823a1f589ed004c00a01e8012200808636d8036035806214181f608c89a601e880207286562d08132024820201f8fc605e839a7f0805d024c01e05b8ec1021c086004800a0248652053409302180121ff80f1021c0360218a0e00297ea283800a24c810e0b586d201883ae29282be1de408700d8086018888e05783a1021c1760b7809202e800a24c82d62eb8b562f283a23fe83b6329820e0218dba01e90520d640872d5800a24c82d62eb8bca4028e7e3ff8e923fe8f9a3fd831e0b7869636f807a02187a61a682f602b828e2bb98260c282ae03781ae01740af0de8132055816a1da80ae01789ca889864e5b6827502bcbae244843a21188d231da38e6ce8275024c08600283727b981a605380921a5869a14480ae07c82e502bc37222f81de3748dbe2bb82c1024cdba0d6837254a80b9021c00a30f863901fca4a2eb8bf101ac25e612405b627853a4249de9015d91224e9ded00ec94224d990214e9899003c00e0db8351003c5de0d440030008c4e00088ce0034003003807e015803a00085fe124805a3648385000c056003803a8b9806a000824e0968c3e0214003015800e00ea2e601a819601f800209c893a01784520948cc6021c056003803a3638c6601f80860049f3e348408723286c101ac00e01f805a015825a0a2803a8b9800206584ea08a995a09c403b00ea3f6003403b00e800e01f805600081961748532004806a0ec813d01ac00234f8012096806201a805e2a98a8e024800234f801201782621149e420f0952101ac25a01880de0ce8d9601c403b70a9bce000803a0159876124822a34fa1dd00ec07e70680026f39876003805601684ea24f8c5a34e805e189901a3f9806a33983861638d09))))) (q (q (q (ReplayFast.packedGroup 5 0xf806e004837a0d882ca0a3804a50495725f7404b0a3826e2d883062c1403f002805600c94c900bc00a0158032012803e00b94c900fc03a012800a00c97a500bc00a01e8022290804a00f8366018a26a899803200482ca00b826e09f880a870402f004836200b82e20128132002807a899803200882da50495be03782aa01697dd012c03e0d9800a01e806289a8132899802228a8072062807e012a37e0378fba3ad8e7e087808a08980830c3801101fc03a0088072062800a01e8a2a04ca2660bc95e239b8b76500407300e8132002807a01580725318b460088a2a251407300f8366002807a018a26a01594d5018c03a168404b8df9f1e821403f002837200b800205a9d927e8807a89980227dc8dbe24a803e30f80ae0e5402f0008049008c00a00b806201c4007001802101ec1120084063018802100dc036008406f01e8021017c1e6008405b0238021015c11a008403f01f8021003c066002805a008805600f800e017923d003dc4e003405f02680aa6e3400f002806601ba20a016802201780a207c800e15f8081028c066002805a0148d2d020dde23589de5019cc4a287837a026806500fc03e00ec0820288039001cdba0018695028c0026bf89c631280b22bc8a1e028806e02940b30008821029c02a1a58dbe229806a372832900cc03200840732f78009010cd9e008402f0278009006c09e010401300280120068186599401b006802e046800900bc02e06e873a0cc800a00b801a00480a62a8803201c81120808242062864100bc01a00480a60028792046803201c811252495165b3401b006949202c8011006c00a00480720e0873a004819a0cc80220299fb6283814e19d91ca470800200b8db65b296de00680525b395e23a29eba054401b1e482d203789e63e9896a0c5817e060801a2044013002801208180b6042802102dc0a6046803204481ba090954e02d4013029800a04280220468aa200c94920b596ce044801202dc0620278bdd010c14201040a700793c101cc09e764401b0068f4d019dafe17d404b4a98021010c0662f840230028072056804200883c2041804a8829bee8889fa20a381322ca814228383a6037817a08589aa39c8e765fb8ca63a48a268d997be5a38a1a543812e029976502ce22200240af07a97b9029c1ea0ae40632ac8061027c3e601840932d187e1023c0020ee408b2ec8311020c00213d407f0008a6d01ec00203d405f258805d01dccb2017406f257805d01ac912) (ReplayFast.packedGroup 4 0xdc00a764802100bc02e00f4033002a2220084017005809601a80c100bc00a00b80222dfa20a010402f00e882e899802200b8db600c8f8a00d403b00280220618039001c9ae00140571b98005012c6760014047356800500ec03a59d404300e94c500fc03a033403700e963100cc03a5eb402f00e9401008c10a001401730f80761a5400700b806e011800a89980564d9803a0018046002807a008803e28aa26601580320378b6200d98fa2da80420a3802a4d380160c28fae3a59e5e7c88c8e36e94c6017818e7ee404300e8b6a0048af636e806627a808500dc006011802e002807a015803a00880de0de94ee53194d60a387aa7fa400700e800a01ea26601180560678b6200880de0a7803e28a803201281c60168b6a0019f223238de20058fae39da07600d8d02010400700e800a015807a00f8046899819e2d8805a00882c60a78f860c7a22600181b5016c03a0a7802206f8bb223580922b6404b00b806d011c03a002807a00f890a00880460128b620b395163c6954e1e08c8e00483624278b9e0a68dc22b5404b011800a899820d011c03a008800a01e803e011818a89994028df8fba3ad8081011c18a28a80de2d8804500fc02e002807a8998032)) (q (ReplayFast.packedGroup 3 0x3801a009803e3ab8e7a008803a015802a005403b002801e00b801a0098046070963900bc01e00b801200f8ea6329803900bc00a007802236d803602780265908046004401f00c801e4d9800a004802e061802100be2664ee838206686fa0108049001c02e0d78005012c15200140470138005010c81e001403f60f8005009c04a001c02e0028022764809e899820e7ed800609d805288881a20b38db608d8bb223580260a88165001c02e008800a899820e88881a20b380120d882de764809e7ed8a0e2df898e00189e278f800e0118e6e015801703680de005403b5d7802d) (ReplayFast.packedGroup 1 0x320078002002801200d8022446809e7ed8b7e36d800e5358016001946d004c0120028002007802e0508bd2))) (ReplayFast.packedGroup 0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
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
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z462:=zu 9 0 [8,11,25] (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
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
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z817:=zu 15 1 [13,7,31] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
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
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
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
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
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
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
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
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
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
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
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
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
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
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2173:=zu 41 0 [45,33,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2449:=zu 47 0 [45,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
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
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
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
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3069:=zu 59 0 [63,51,43] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  intro h16 h63 h64 h78 h84 h90 h94 h118 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have u125 := (R (R u126 (R (R (R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94) u110 110) u118 118) 126) u128 128)
  have u122 := (R (R u126 (R (R (R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94) u110 110) u118 118) 126) u128 128)
  have u111 := (R u125 (R u109 (zu 44 1 [46,60] (by decide)) 109) 125)
  have u105 := (R u125 (R u109 (zu 44 1 [40,60] (by decide)) 109) 125)
  have u101 := (R u125 (R u109 (zu 44 1 [36,60] (by decide)) 109) 125)
  have u77 := (R u125 (R u109 (zu 44 1 [60,12] (by decide)) 109) 125)
  have u121 := (R u125 (R u122 (R u113 (zu 56 1 [57,60,48] (by decide)) 113) 122) 125)
  have u58 := (R u122 (m.sepC 57 (by decide)) 122)
  have u61 := (R u125 (m.sepC 60 (by decide)) 125)
  have u117 := (R u126 (R u125 (R u109 (zu 60 1 [61,52,44] (by decide)) 109) 125) 126)
  have u93 := (R u126 (R u125 (R u109 (zu 60 1 [61,44,28] (by decide)) 109) 125) 126)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32975 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 47 3 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [11,37,62] [] 0 0 (by decide)) u63 63) u127 127),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1524,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1524,Z1524⟩,⟨(R u49 Z2505 49),(R (zp false [17,24,53] [] 0 0 (by decide)) u118 118),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u84 Z184 84),(zp true [14,35] [32] 0 1 (by decide)),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1089 u93 93),(R (zp true [21,25,31] [] 0 0 (by decide)) u90 90),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1782,(R (zp false [3,33,53] [] 0 0 (by decide)) u118 118),Z1782,Z1782⟩,⟨Z2787,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z363,(zp true [35,41] [16] 1 0 (by decide)),Z363,Z363⟩,⟨Z1182,(R (zp true [25,31,38] [] 0 0 (by decide)) u90 90),Z1182,Z1182⟩,⟨(R (R Z2046 u101 101) u111 111),(zp false [6,9,18] [] 0 0 (by decide)),(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,(R u64 (zu 63 0 [59,55,47] (by decide)) 64)⟩,⟨⟨Z565,(zp true [7,35,38] [] 0 0 (by decide)),Z565,Z565⟩,⟨(R (R (R Z1305 u90 90) u93 93) u121 121),(zp true [31,35,41] [] 0 0 (by decide)),(R (R (R Z1305 u90 90) u93 93) u121 121),(R (R (R Z1305 u90 90) u93 93) u121 121)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 54 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z936,(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),Z936,Z936⟩,⟨Z1589,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),Z1589,Z1589⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [17,53,54] [] 0 0 (by decide)) u118 118),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z270,(zp true [22,37] [16] 1 0 (by decide)),Z270,Z270⟩,⟨Z1106,(zp true [21,47,59] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1856,(zp false [5,9,23] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2843,(zp false [24,27,39] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨Z387,(zp true [41,47] [32] 0 1 (by decide)),Z387,Z387⟩,⟨Z1198,(R (R (R (zp true [25,41,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1198,Z1198⟩,⟨Z2062,(zp false [6,20,51] [] 0 0 (by decide)),Z2062,Z2062⟩,(zb 3 1 (by decide))⟩,⟨⟨Z608,(R (R (zp true [7,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z608,Z608⟩,⟨Z1362,(R (R (zp true [31,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1362,Z1362⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zb 27 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(m.conC 6 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u84 Z1018 84),(zp true [14,26,59] [] 0 0 (by decide)),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1630,(R (zp false [3,17,53] [] 0 0 (by decide)) u118 118),Z1630,Z1630⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z305,(zp true [26,31] [32] 0 1 (by decide)),Z305,Z305⟩,⟨(R (R Z1145 u94 94) u118 118),(R (R (R (zp true [22,28,62] [] 0 0 (by decide)) u63 63) u93 93) u127 127),(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨Z1887,(zp false [5,17,33] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2859,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z2859,Z2859⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [7,11,55] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1224 u20 20),(R (R (zp true [26,41,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2083,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z2083,Z2083⟩,(zb 9 0 (by decide))⟩,⟨⟨Z724,(zp true [11,22,55] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1413,(R (R (zp true [35,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1413,Z1413⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (zp true [7,62] [16] 1 0 (by decide)) u63 63) u127 127),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u84 Z1034 84),(zp true [14,37,55] [] 0 0 (by decide)),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R (R Z1677 u94 94) u128 128),(zp false [3,24,39] [] 0 0 (by decide)),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u84 Z2669 84),(R (zp false [20,30,53] [] 0 0 (by decide)) u118 118),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z340,(R (R (R (zp true [28,62] [16] 0 0 (by decide)) u63 63) u93 93) u127 127),Z340,Z340⟩,⟨Z1161,(zp true [22,41,55] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨(R (R (R Z1993 u101 101) u110 110) u118 118),(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),(R (R (R Z1993 u101 101) u110 110) u118 118),(R (R (R Z1993 u101 101) u110 110) u118 118)⟩,⟨Z2999,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z503 78),(R (R (zp true [7,22,62] [] 0 0 (by decide)) u63 63) u127 127),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1242,(R (zp true [28,37,38] [] 0 0 (by decide)) u93 93),Z1242,Z1242⟩,⟨Z2099,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),Z2099,Z2099⟩,(zb 17 2 (by decide))⟩,⟨⟨(R u78 Z807 78),(R (R (R (zp true [11,28,62] [] 0 0 (by decide)) u63 63) u93 93) u127 127),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u84 Z1447 84),(R (R (zp true [37,55,62] [] 0 0 (by decide)) u63 63) u127 127),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2435,(zp false [17,20,23] [] 0 0 (by decide)),Z2435,Z2435⟩,(zb 41 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 48 2 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [11,38,62] [] 0 0 (by decide)) u63 63) u127 127),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R (R Z1544 u14 14) u62 62),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,27,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z189,(zp true [14,55] [32] 0 1 (by decide)),Z189,Z189⟩,⟨(R (R Z1094 u93 93) u117 117),(zp true [21,26,47] [] 0 0 (by decide)),(R (R Z1094 u93 93) u117 117),(R (R Z1094 u93 93) u117 117)⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [3,51,53] [] 0 0 (by decide)) u118 118),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2819,(R (R (zp false [23,29,53] [] 0 0 (by decide)) u94 94) u118 118),Z2819,Z2819⟩⟩,⟨⟨Z372,(zp true [35,59] [32] 0 1 (by decide)),Z372,Z372⟩,⟨Z1186,(R (zp true [25,35,37] [] 0 0 (by decide)) u90 90),Z1186,Z1186⟩,⟨Z2050,(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),Z2050,Z2050⟩,(R u64 (R (zl 63 0 [61,59,55,47,31] (by decide)) u62 62) 64)⟩,⟨⟨(R Z588 u16 16),(zp true [7,37,38] [] 0 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1310,(zp true [31,37,38] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [9,39,53] [] 0 0 (by decide)) u118 118),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zb 23 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 9 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z960 u20 20),(zp true [14,22,47] [] 0 0 (by decide)),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1606,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z1606,Z1606⟩,⟨bk113.1.2.1.2.1,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u78 Z275 78),(zp true [22,55] [32] 0 1 (by decide)),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1110,(R (zp true [22,25,26] [] 0 0 (by decide)) u90 90),Z1110,Z1110⟩,⟨Z1863,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z1863,Z1863⟩,⟨Z2847,(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),Z2847,Z2847⟩⟩,⟨⟨Z393,(R (R (zp true [41,62] [32] 0 1 (by decide)) u63 63) u127 127),Z393,Z393⟩,⟨Z1203,(R (R (R (zp true [25,55,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1203,Z1203⟩,⟨Z2066,(zp false [6,23,30] [] 0 0 (by decide)),Z2066,Z2066⟩,(zb 5 0 (by decide))⟩,⟨⟨Z614,(zp true [11,14,31] [] 0 0 (by decide)),Z614,Z614⟩,⟨Z1387,(R (R (zp true [31,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z1387,Z1387⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zb 29 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zp true [7,22] [32] 0 1 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u84 Z1022 84),(R (R (R (zp true [14,28,62] [] 0 0 (by decide)) u63 63) u93 93) u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u64 Z1638 64),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2645,(zp false [20,24,30] [] 0 0 (by decide)),Z2645,Z2645⟩⟩,⟨⟨Z320,(zp true [26,55] [32] 0 1 (by decide)),Z320,Z320⟩,⟨Z1149,(zp true [22,35,41] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1943,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),Z1943,Z1943⟩,⟨Z2876,(R (zp false [27,51,53] [] 0 0 (by decide)) u118 118),Z2876,Z2876⟩⟩,⟨⟨Z462,(zp true [7,14,55] [] 0 0 (by decide)),Z462,Z462⟩,⟨(R u84 Z1228 84),(R (R (zp true [26,59,62] [] 0 0 (by decide)) u63 63) u127 127),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2087,(R (zp false [6,51,53] [] 0 0 (by decide)) u118 118),Z2087,Z2087⟩,(zb 11 2 (by decide))⟩,⟨⟨(R Z749 u16 16),(R (zp true [11,25,31] [] 0 0 (by decide)) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1419,(R (R (zp true [35,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z1419,Z1419⟩,⟨bk45.1.2.2.2.2.2,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u118 118),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(zb 35 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [11,47] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u84 Z1038 84),(zp true [14,41,55] [] 0 0 (by decide)),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1731,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),Z1731,Z1731⟩,⟨(R u84 Z2673 84),(zp false [20,39,51] [] 0 0 (by decide)),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z346,(zp true [31,35] [32] 0 1 (by decide)),Z346,Z346⟩,⟨Z1165,(zp true [22,55,59] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z2000,(zp false [5,27,30] [] 0 0 (by decide)),Z2000,Z2000⟩,⟨bk107.2.2.1.2.2.1,(zp false [30,33,39] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,25,59] [] 0 0 (by decide)) u90 90),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u84 Z1246 84),(R (zp true [28,41,47] [] 0 0 (by decide)) u93 93),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2155,(zp false [9,23,24] [] 0 0 (by decide)),Z2155,Z2155⟩,(zb 18 0 (by decide))⟩,⟨⟨Z813,(zp true [11,31,47] [] 0 0 (by decide)),Z813,Z813⟩,⟨(R u84 Z1457 84),(R (R (zp true [38,47,62] [] 0 0 (by decide)) u63 63) u127 127),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R (R (R Z2482 u110 110) u111 111) u128 128),(zp false [17,20,30] [] 0 0 (by decide)),(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R (R Z2482 u110 110) u111 111) u128 128)⟩,(zb 42 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 51 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z905 u20 20),(R (R (zp true [11,41,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1574,(zp false [3,5,33] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨Z2522,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z2522,Z2522⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [21,37] [16] 0 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1098,(R (R (zp true [21,31,62] [] 0 0 (by decide)) u63 63) u127 127),Z1098,Z1098⟩,⟨Z1833,(zp false [5,6,24] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨(R (R Z2834 u117 117) u127 127),(zp false [23,30,51] [] 0 0 (by decide)),(R (R Z2834 u117 117) u127 127),(R (R Z2834 u117 117) u127 127)⟩⟩,⟨⟨(R Z378 u16 16),(zp true [37,41] [32] 0 1 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1190,(R (R (R (zp true [25,35,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1190,Z1190⟩,⟨Z2054,(zp false [6,17,20] [] 0 0 (by decide)),Z2054,Z2054⟩,(m.conC 1 (by decide))⟩,⟨⟨Z592,(zp true [7,38,55] [] 0 0 (by decide)),Z592,Z592⟩,⟨Z1318,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u63 63) u127 127),Z1318,Z1318⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 59 2 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u84 Z970 84),(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1621 u93 93) u127 127),(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u78 Z287 78),(R (zp true [25,35] [32] 0 1 (by decide)) u90 90),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1114,(R (zp true [22,25,55] [] 0 0 (by decide)) u90 90),Z1114,Z1114⟩,⟨Z1875,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z1875,Z1875⟩,⟨(R u64 Z2851 64),(zp false [24,30,39] [] 0 0 (by decide)),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z397,(zp true [55,59] [16] 1 0 (by decide)),Z397,Z397⟩,⟨Z1210,(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),Z1210,Z1210⟩,⟨Z2072,(zp false [6,24,33] [] 0 0 (by decide)),Z2072,Z2072⟩,(zb 5 5 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [11,14,59] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1392,(zp true [35,37,55] [] 0 0 (by decide)),Z1392,Z1392⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 31 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [7,28] [16] 1 0 (by decide)) u93 93),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u84 Z1026 84),(zp true [14,31,47] [] 0 0 (by decide)),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1656,(zp false [3,20,51] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨(R Z2653 u20 20),(R (zp false [20,27,53] [] 0 0 (by decide)) u118 118),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z328,(R (zp true [28,35] [32] 0 1 (by decide)) u93 93),Z328,Z328⟩,⟨Z1153,(zp true [22,37,38] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1962,(zp false [5,20,27] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨(R Z2889 u118 118),(R (R (zp false [29,30,53] [] 0 0 (by decide)) u94 94) u118 118),(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩,⟨⟨Z475,(zp true [7,21,59] [] 0 0 (by decide)),Z475,Z475⟩,⟨(R u84 Z1233 84),(R (zp true [28,31,47] [] 0 0 (by decide)) u93 93),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2091,(R (R (zp false [9,15,53] [] 0 0 (by decide)) u16 16) u118 118),Z2091,Z2091⟩,(zb 14 0 (by decide))⟩,⟨⟨Z767,(R (zp true [11,25,59] [] 0 0 (by decide)) u90 90),Z767,Z767⟩,⟨Z1426,(zp true [37,38,59] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨bk45.1.2.1.2.1,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 37 5 (by decide))⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (zp true [11,62] [32] 0 1 (by decide)) u63 63) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1042,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1042,Z1042⟩,⟨Z1756,(R (R (zp false [3,29,53] [] 0 0 (by decide)) u94 94) u118 118),Z1756,Z1756⟩,⟨bk49.2.1.2.2.2.2,(zp false [23,24,27] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z350,(zp true [31,47] [32] 0 1 (by decide)),Z350,Z350⟩,⟨Z1172,(R (zp true [25,26,31] [] 0 0 (by decide)) u90 90),Z1172,Z1172⟩,⟨Z2020,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),Z2020,Z2020⟩,⟨(R u64 Z3070 64),(zp false [30,51,54] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (R (zp true [7,28,62] [] 0 0 (by decide)) u63 63) u93 93) u127 127),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1258,(R (zp true [28,47,55] [] 0 0 (by decide)) u93 93),Z1258,Z1258⟩,⟨(R Z2178 u58 58),(zp false [9,24,27] [] 0 0 (by decide)),(R Z2178 u58 58),(R Z2178 u58 58)⟩,(zb 18 4 (by decide))⟩,⟨⟨(R u78 Z817 78),(zp true [11,35,41] [] 0 0 (by decide)),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1467,(zp true [41,47,55] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨(R (R Z2486 u111 111) u128 128),(R (zp false [17,20,53] [] 0 0 (by decide)) u118 118),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩,(zb 42 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 53 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u84 Z921 84),(zp true [11,55,59] [] 0 0 (by decide)),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1580,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z1580,Z1580⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [17,30,53] [] 0 0 (by decide)) u118 118),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z247,(R (R (zp true [21,62] [16] 1 0 (by decide)) u63 63) u127 127),Z247,Z247⟩,⟨Z1102,(R (R (zp true [21,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1102,Z1102⟩,⟨Z1847,(R (zp false [5,6,53] [] 0 0 (by decide)) u118 118),Z1847,Z1847⟩,⟨(R (R Z2839 u117 117) u127 127),(R (zp false [23,51,53] [] 0 0 (by decide)) u118 118),(R (R Z2839 u117 117) u127 127),(R (R Z2839 u117 117) u127 127)⟩⟩,⟨⟨Z382,(R (R (zp true [37,62] [16] 1 0 (by decide)) u63 63) u127 127),Z382,Z382⟩,⟨Z1194,(R (R (R (zp true [25,37,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1194,Z1194⟩,⟨Z2058,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z2058,Z2058⟩,(m.conC 9 (by decide))⟩,⟨⟨Z602,(R (R (zp true [7,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z602,Z602⟩,⟨(R Z1330 u58 58),(zp true [31,38,59] [] 0 0 (by decide)),(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 59 5 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z980,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z980,Z980⟩,⟨Z1625,(zp false [3,17,23] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.2.1.2.1.1,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u78 Z293 78),(R (zp true [25,55] [32] 0 1 (by decide)) u90 90),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1127,(R (R (zp true [22,26,62] [] 0 0 (by decide)) u63 63) u127 127),Z1127,Z1127⟩,⟨Z1882,(zp false [5,17,23] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R u64 Z2855 64),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z405,(R (R (zp true [59,62] [16] 1 0 (by decide)) u63 63) u127 127),Z405,Z405⟩,⟨Z1217,(R (R (zp true [26,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z1217,Z1217⟩,⟨Z2079,(R (zp false [6,27,53] [] 0 0 (by decide)) u118 118),Z2079,Z2079⟩,(zb 7 1 (by decide))⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),(R (R (zp true [11,21,62] [] 0 0 (by decide)) u63 63) u127 127),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110)⟩,⟨Z1408,(R (R (zp true [35,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1408,Z1408⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [7,37] [32] 0 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u84 Z1030 84),(zp true [14,35,41] [] 0 0 (by decide)),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1672 u94 94),(zp false [3,23,30] [] 0 0 (by decide)),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨Z2662,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z2662,Z2662⟩⟩,⟨⟨Z333,(R (zp true [28,47] [32] 0 1 (by decide)) u93 93),Z333,Z333⟩,⟨Z1157,(R (R (zp true [22,37,62] [] 0 0 (by decide)) u63 63) u127 127),Z1157,Z1157⟩,⟨Z1969,(zp false [5,20,51] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨(R u126 (R u122 Z2983 122) 126),(R (R (zp false [29,33,53] [] 0 0 (by decide)) u94 94) u118 118),(R u126 (R u122 Z2983 122) 126),(R u126 (R u122 Z2983 122) 126)⟩⟩,⟨⟨(R u78 Z486 78),(zp true [7,22,35] [] 0 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1237,(R (zp true [28,35,41] [] 0 0 (by decide)) u93 93),Z1237,Z1237⟩,⟨Z2095,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z2095,Z2095⟩,(zb 14 4 (by decide))⟩,⟨⟨(R (R Z776 u77 77) u111 111),(zp true [11,26,55] [] 0 0 (by decide)),(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,⟨(R Z1435 u20 20),(zp true [37,47,55] [] 0 0 (by decide)),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨bk45.2.1.2.2.1,(R (R (zp false [15,33,53] [] 0 0 (by decide)) u16 16) u118 118),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨(R Z167 u20 20),(zp true [14,26] [32] 0 1 (by decide)),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1065,(R (zp true [21,22,25] [] 0 0 (by decide)) u90 90),Z1065,Z1065⟩,⟨Z1778,(zp false [3,30,51] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨(R Z2756 u62 62),(zp false [23,27,30] [] 0 0 (by decide)),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z356,(R (R (zp true [31,62] [16] 1 0 (by decide)) u63 63) u127 127),Z356,Z356⟩,⟨Z1178,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u90 90) u93 93),Z1178,Z1178⟩,⟨Z2032,(R (zp false [5,30,53] [] 0 0 (by decide)) u118 118),Z2032,Z2032⟩,⟨(R u122 Z3092 122),(R (zp false [39,51,53] [] 0 0 (by decide)) u118 118),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,31,47] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1280,(R (R (R (zp true [28,55,62] [] 0 0 (by decide)) u63 63) u93 93) u127 127),Z1280,Z1280⟩,⟨(R u122 Z2201 122),(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),(R u122 Z2201 122),(R u122 Z2201 122)⟩,(zb 20 2 (by decide))⟩,⟨⟨Z823,(zp true [11,37,41] [] 0 0 (by decide)),Z823,Z823⟩,⟨(R Z1489 u61 61),(R (R (zp true [41,55,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨bk49.1.1.2.1.2.2,(zp false [17,24,27] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(m.conC 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(m.conC 10 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,38,47] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1530,(R (R (zp true [55,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1530,Z1530⟩,⟨bk113.1.1.1.2.1,(zp false [17,24,54] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z185,(zp true [14,37] [32] 0 1 (by decide)),Z185,Z185⟩,⟨(R (R Z1090 u93 93) u117 117),(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),(R (R Z1090 u93 93) u117 117),(R (R Z1090 u93 93) u117 117)⟩,⟨Z1784,(zp false [3,39,51] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨Z2797,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z2797,Z2797⟩⟩,⟨⟨Z365,(zp true [35,41] [32] 0 1 (by decide)),Z365,Z365⟩,⟨Z1183,(R (zp true [25,31,55] [] 0 0 (by decide)) u90 90),Z1183,Z1183⟩,⟨(R Z2047 u111 111),(zp false [6,9,20] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u64 (zu 63 0 [59,55,31] (by decide)) 64)⟩,⟨⟨Z579,(zp true [7,35,47] [] 0 0 (by decide)),Z579,Z579⟩,⟨(R (R Z1306 u93 93) u121 121),(zp true [31,35,47] [] 0 0 (by decide)),(R (R Z1306 u93 93) u121 121),(R (R Z1306 u93 93) u121 121)⟩,⟨bk43.2.1.1.1.1,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 54 2 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R Z957 u20 20),(zp true [14,22,26] [] 0 0 (by decide)),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1594 u63 63),(zp false [3,9,39] [] 0 0 (by decide)),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R Z271 u14 14),(zp true [22,38] [16] 1 0 (by decide)),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1107,(R (R (zp true [21,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1107,Z1107⟩,⟨Z1858,(zp false [5,9,30] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2844,(zp false [24,27,54] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨Z390,(zp true [41,55] [32] 0 1 (by decide)),Z390,Z390⟩,⟨Z1199,(R (zp true [25,47,55] [] 0 0 (by decide)) u90 90),Z1199,Z1199⟩,⟨Z2063,(R (zp false [6,20,53] [] 0 0 (by decide)) u118 118),Z2063,Z2063⟩,(zb 3 2 (by decide))⟩,⟨⟨Z610,(R (R (zp true [7,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z610,Z610⟩,⟨Z1365,(zp true [31,47,55] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 63 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u84 Z1019 84),(R (R (zp true [14,26,62] [] 0 0 (by decide)) u63 63) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u64 Z1632 64),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.2.1.1.1.2.1,(zp false [20,23,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z308,(zp true [26,35] [32] 0 1 (by decide)),Z308,Z308⟩,⟨(R (R Z1146 u94 94) u118 118),(zp true [22,31,38] [] 0 0 (by decide)),(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨Z1888,(zp false [5,17,39] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R u64 Z2860 64),(zp false [27,30,39] [] 0 0 (by decide)),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [7,11,62] [] 0 0 (by decide)) u63 63) u127 127),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1225,(zp true [26,47,59] [] 0 0 (by decide)),Z1225,Z1225⟩,⟨Z2084,(R (R (zp false [6,29,53] [] 0 0 (by decide)) u94 94) u118 118),Z2084,Z2084⟩,(zb 9 3 (by decide))⟩,⟨⟨(R Z746 u16 16),(zp true [11,22,59] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1414,(zp true [35,47,55] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨bk107.2.1.1.2.2.2,(R (R (zp false [15,24,53] [] 0 0 (by decide)) u16 16) u118 118),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 35 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (R (zp true [7,62] [32] 0 0 (by decide)) u63 63) u127 127),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u84 Z1035 84),(R (R (zp true [14,37,62] [] 0 0 (by decide)) u63 63) u127 127),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,24,51] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u84 Z2670 84),(zp false [20,33,39] [] 0 0 (by decide)),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z341,(R (R (R (zp true [28,62] [16] 1 0 (by decide)) u63 63) u93 93) u127 127),Z341,Z341⟩,⟨Z1162,(R (R (zp true [22,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1162,Z1162⟩,⟨(R (R (R Z1994 u101 101) u110 110) u118 118),(zp false [5,23,39] [] 0 0 (by decide)),(R (R (R Z1994 u101 101) u110 110) u118 118),(R (R (R Z1994 u101 101) u110 110) u118 118)⟩,⟨bk43.2.2.2.1.2.1,(R (R (zp false [29,51,53] [] 0 0 (by decide)) u94 94) u118 118),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z509 u90 90),(R (R (zp true [7,25,28] [] 0 0 (by decide)) u90 90) u93 93),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1243,(R (zp true [28,37,55] [] 0 0 (by decide)) u93 93),Z1243,Z1243⟩,⟨Z2100,(zp false [9,20,23] [] 0 0 (by decide)),Z2100,Z2100⟩,(zb 17 3 (by decide))⟩,⟨⟨Z810,(zp true [11,31,37] [] 0 0 (by decide)),Z810,Z810⟩,⟨(R u84 Z1448 84),(R (R (zp true [37,59,62] [] 0 0 (by decide)) u63 63) u127 127),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u64 Z2449 64),(zp false [17,20,24] [] 0 0 (by decide)),(R u64 Z2449 64),(R u64 Z2449 64)⟩,(zb 41 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 48 5 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,41,47] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R (R Z1545 u14 14) u62 62),(zp false [3,5,20] [] 0 0 (by decide)),(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨bk113.1.1.2.1.1,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z194,(zp true [14,59] [32] 0 1 (by decide)),Z194,Z194⟩,⟨Z1095,(R (R (zp true [21,26,62] [] 0 0 (by decide)) u63 63) u127 127),Z1095,Z1095⟩,⟨bk107.1.1.2.2.1.1,(zp false [5,6,17] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2820,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z2820,Z2820⟩⟩,⟨⟨(R Z375 u16 16),(R (R (zp true [35,62] [16] 1 0 (by decide)) u63 63) u127 127),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1187,(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),Z1187,Z1187⟩,⟨Z2051,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2051,Z2051⟩,(zb 0 0 (by decide))⟩,⟨⟨Z589,(zp true [7,37,55] [] 0 0 (by decide)),Z589,Z589⟩,⟨Z1312,(zp true [31,37,47] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zb 23 5 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(m.conC 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z962,(zp true [14,22,55] [] 0 0 (by decide)),Z962,Z962⟩,⟨Z1615,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),Z1615,Z1615⟩,⟨Z2575,(zp false [18,23,39] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R u78 Z281 78),(R (R (zp true [22,62] [16] 1 0 (by decide)) u63 63) u127 127),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1111,(R (zp true [22,25,31] [] 0 0 (by decide)) u90 90),Z1111,Z1111⟩,⟨Z1864,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z1864,Z1864⟩,⟨(R u64 Z2848 64),(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z394,(zp true [47,55] [32] 0 1 (by decide)),Z394,Z394⟩,⟨Z1204,(R (R (R (zp true [25,59,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1204,Z1204⟩,⟨Z2067,(zp false [6,23,39] [] 0 0 (by decide)),Z2067,Z2067⟩,(zb 5 1 (by decide))⟩,⟨⟨Z615,(zp true [11,14,38] [] 0 0 (by decide)),Z615,Z615⟩,⟨Z1388,(R (R (zp true [31,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1388,Z1388⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zb 30 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (zp true [7,25] [16] 0 0 (by decide)) u90 90),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u84 Z1023 84),(zp true [14,31,37] [] 0 0 (by decide)),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u64 Z1640 64),(zp false [3,20,30] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R Z2650 u20 20),(R (zp false [20,24,53] [] 0 0 (by decide)) u118 118),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z321,(R (R (zp true [26,62] [16] 1 0 (by decide)) u63 63) u127 127),Z321,Z321⟩,⟨Z1150,(zp true [22,35,47] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1955,(zp false [5,18,54] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2885,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z2885,Z2885⟩⟩,⟨⟨Z463,(R (R (zp true [7,14,62] [] 0 0 (by decide)) u63 63) u127 127),Z463,Z463⟩,⟨Z1229,(R (zp true [28,31,37] [] 0 0 (by decide)) u93 93),Z1229,Z1229⟩,⟨Z2088,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z2088,Z2088⟩,(zb 11 3 (by decide))⟩,⟨⟨Z750,(R (zp true [11,25,37] [] 0 0 (by decide)) u90 90),Z750,Z750⟩,⟨Z1420,(R (R (zp true [35,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1420,Z1420⟩,⟨bk45.1.2.2.2.1,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [11,55] [32] 0 1 (by decide)),Z139,Z139⟩,⟨(R u84 Z1039 84),(R (R (zp true [14,41,62] [] 0 0 (by decide)) u63 63) u127 127),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1742,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z1742,Z1742⟩,⟨(R u84 Z2674 84),(R (zp false [20,39,53] [] 0 0 (by decide)) u118 118),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z347,(zp true [31,37] [32] 0 1 (by decide)),Z347,Z347⟩,⟨Z1166,(R (R (zp true [22,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z1166,Z1166⟩,⟨Z2006,(R (zp false [5,27,53] [] 0 0 (by decide)) u118 118),Z2006,Z2006⟩,⟨(R (R Z3047 u121 121) u127 127),(zp false [30,33,51] [] 0 0 (by decide)),(R (R Z3047 u121 121) u127 127),(R (R Z3047 u121 121) u127 127)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (R (zp true [7,25,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1247,(R (zp true [28,41,55] [] 0 0 (by decide)) u93 93),Z1247,Z1247⟩,⟨Z2173,(zp false [9,23,27] [] 0 0 (by decide)),Z2173,Z2173⟩,(zb 18 1 (by decide))⟩,⟨⟨(R u78 Z814 78),(zp true [11,31,55] [] 0 0 (by decide)),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1458,(zp true [38,55,59] [] 0 0 (by decide)),Z1458,Z1458⟩,⟨(R (R Z2483 u110 110) u111 111),(zp false [17,20,33] [] 0 0 (by decide)),(R (R Z2483 u110 110) u111 111),(R (R Z2483 u110 110) u111 111)⟩,(zb 42 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 51 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z906 u20 20),(zp true [11,47,55] [] 0 0 (by decide)),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1575,(zp false [3,5,39] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [17,29,53] [] 0 0 (by decide)) u94 94) u118 118),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [21,37] [16] 1 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1099,(R (R (zp true [21,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z1099,Z1099⟩,⟨Z1837,(zp false [5,6,27] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨(R (R Z2835 u117 117) u127 127),(zp false [23,39,51] [] 0 0 (by decide)),(R (R Z2835 u117 117) u127 127),(R (R Z2835 u117 117) u127 127)⟩⟩,⟨⟨(R Z379 u16 16),(zp true [37,47] [32] 0 1 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1191,(R (zp true [25,37,47] [] 0 0 (by decide)) u90 90),Z1191,Z1191⟩,⟨Z2055,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2055,Z2055⟩,(zb 0 2 (by decide))⟩,⟨⟨Z593,(zp true [7,38,59] [] 0 0 (by decide)),Z593,Z593⟩,⟨Z1319,(zp true [31,38,41] [] 0 0 (by decide)),Z1319,Z1319⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u118 118),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zb 25 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(m.conC 8 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u84 Z971 84),(R (R (zp true [14,25,28] [] 0 0 (by decide)) u90 90) u93 93),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z1622 u93 93) u127 127),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R (R Z1622 u93 93) u127 127),(R (R Z1622 u93 93) u127 127)⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u78 Z288 78),(R (zp true [25,47] [16] 1 0 (by decide)) u90 90),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1115,(R (R (R (zp true [22,25,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1115,Z1115⟩,⟨Z1876,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z1876,Z1876⟩,⟨Z2852,(zp false [24,30,51] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨Z399,(zp true [55,59] [32] 0 1 (by decide)),Z399,Z399⟩,⟨Z1211,(R (R (R (zp true [26,28,62] [] 0 0 (by decide)) u63 63) u93 93) u127 127),Z1211,Z1211⟩,⟨Z2076,(R (zp false [6,24,53] [] 0 0 (by decide)) u118 118),Z2076,Z2076⟩,(zb 6 0 (by decide))⟩,⟨⟨(R u78 Z708 78),(R (R (zp true [11,14,62] [] 0 0 (by decide)) u63 63) u127 127),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1393,(R (R (zp true [35,37,62] [] 0 0 (by decide)) u63 63) u127 127),Z1393,Z1393⟩,⟨bk43.2.2.1.1.1,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 31 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [7,28] [32] 0 1 (by decide)) u93 93),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u84 Z1027 84),(zp true [14,31,55] [] 0 0 (by decide)),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1657,(R (zp false [3,20,53] [] 0 0 (by decide)) u118 118),Z1657,Z1657⟩,⟨(R Z2654 u20 20),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z329,(R (zp true [28,38] [16] 1 0 (by decide)) u93 93),Z329,Z329⟩,⟨Z1154,(zp true [22,37,47] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1964,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),Z1964,Z1964⟩,⟨(R (R Z2890 u118 118) u128 128),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩⟩,⟨⟨(R Z480 u14 14),(R (R (zp true [7,21,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u84 Z1234 84),(R (zp true [28,31,55] [] 0 0 (by decide)) u93 93),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2092,(zp false [9,17,20] [] 0 0 (by decide)),Z2092,Z2092⟩,(zb 14 1 (by decide))⟩,⟨⟨(R (R Z772 u77 77) u111 111),(R (R (R (zp true [11,25,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),(R (R Z772 u77 77) u111 111),(R (R Z772 u77 77) u111 111)⟩,⟨Z1429,(R (R (zp true [37,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1429,Z1429⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94) u118 118),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (zp true [14,25] [16] 1 0 (by decide)) u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1044,(zp true [14,55,59] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1768,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z1768,Z1768⟩,⟨bk49.2.2.1.2.1,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z351,(zp true [31,55] [16] 1 0 (by decide)),Z351,Z351⟩,⟨Z1175,(R (zp true [25,26,35] [] 0 0 (by decide)) u90 90),Z1175,Z1175⟩,⟨Z2021,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),Z2021,Z2021⟩,⟨(R Z3076 u58 58),(R (zp false [30,53,54] [] 0 0 (by decide)) u118 118),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,31,35] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1275,(R (zp true [28,47,59] [] 0 0 (by decide)) u93 93),Z1275,Z1275⟩,⟨(R Z2179 u58 58),(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),(R Z2179 u58 58),(R Z2179 u58 58)⟩,(zb 18 5 (by decide))⟩,⟨⟨(R u78 Z818 78),(zp true [11,35,47] [] 0 0 (by decide)),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1468,(zp true [41,47,59] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 42 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 53 2 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u84 Z922 84),(R (R (zp true [11,55,62] [] 0 0 (by decide)) u63 63) u127 127),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1583,(zp false [3,6,30] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [17,33,53] [] 0 0 (by decide)) u118 118),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z263,(R (R (zp true [21,62] [32] 0 1 (by decide)) u63 63) u127 127),Z263,Z263⟩,⟨Z1103,(zp true [21,41,47] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1849,(zp false [5,6,54] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2840,(zp false [23,51,54] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨Z383,(R (R (zp true [37,62] [32] 0 1 (by decide)) u63 63) u127 127),Z383,Z383⟩,⟨Z1195,(R (zp true [25,38,59] [] 0 0 (by decide)) u90 90),Z1195,Z1195⟩,⟨Z2059,(zp false [6,20,27] [] 0 0 (by decide)),Z2059,Z2059⟩,(m.conC 10 (by decide))⟩,⟨⟨Z603,(zp true [7,47,55] [] 0 0 (by decide)),Z603,Z603⟩,⟨(R Z1331 u58 58),(R (R (zp true [31,38,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1331 u58 58),(R Z1331 u58 58)⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 26 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z988,(zp true [14,26,31] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1626,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z1626,Z1626⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [18,39,53] [] 0 0 (by decide)) u118 118),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z296,(R (R (R (zp true [25,62] [16] 1 0 (by decide)) u63 63) u90 90) u127 127),Z296,Z296⟩,⟨Z1133,(R (zp true [22,28,31] [] 0 0 (by decide)) u93 93),Z1133,Z1133⟩,⟨Z1884,(zp false [5,17,27] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2856,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z2856,Z2856⟩⟩,⟨⟨Z406,(R (R (zp true [59,62] [32] 0 1 (by decide)) u63 63) u127 127),Z406,Z406⟩,⟨Z1221,(R (R (zp true [26,37,62] [] 0 0 (by decide)) u63 63) u127 127),Z1221,Z1221⟩,⟨Z2080,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),Z2080,Z2080⟩,(zb 7 2 (by decide))⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),(R (zp true [11,22,25] [] 0 0 (by decide)) u90 90),(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110)⟩,⟨Z1409,(zp true [35,41,47] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk107.2.1.2.1.1,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u118 118),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [7,47] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u84 Z1031 84),(zp true [14,35,55] [] 0 0 (by decide)),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R (R Z1673 u94 94) u128 128),(zp false [3,23,39] [] 0 0 (by decide)),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u84 Z2663 84),(R (R (zp false [20,29,53] [] 0 0 (by decide)) u94 94) u118 118),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z334,(R (zp true [28,55] [16] 1 0 (by decide)) u93 93),Z334,Z334⟩,⟨Z1158,(zp true [22,38,55] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1982,(R (zp false [5,20,53] [] 0 0 (by decide)) u118 118),Z1982,Z1982⟩,⟨(R u126 (R u122 Z2984 122) 126),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),(R u126 (R u122 Z2984 122) 126),(R u126 (R u122 Z2984 122) 126)⟩⟩,⟨⟨(R u78 Z492 78),(zp true [7,22,37] [] 0 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u84 Z1238 84),(R (zp true [28,35,47] [] 0 0 (by decide)) u93 93),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2096,(zp false [9,17,30] [] 0 0 (by decide)),Z2096,Z2096⟩,(zb 14 5 (by decide))⟩,⟨⟨(R u78 Z804 78),(zp true [11,26,59] [] 0 0 (by decide)),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u84 Z1444 84),(zp true [37,47,59] [] 0 0 (by decide)),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (zp false [15,51,53] [] 0 0 (by decide)) u16 16) u118 118),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 38 4 (by decide))⟩⟩,⟨⟨⟨Z172,(R (zp true [14,28] [32] 0 1 (by decide)) u93 93),Z172,Z172⟩,⟨Z1067,(zp true [21,22,37] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1779,(zp false [3,30,54] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨Z2757,(zp false [23,27,39] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨Z357,(R (R (zp true [31,62] [32] 0 1 (by decide)) u63 63) u127 127),Z357,Z357⟩,⟨Z1179,(R (R (zp true [25,28,55] [] 0 0 (by decide)) u90 90) u93 93),Z1179,Z1179⟩,⟨Z2041,(R (zp false [5,39,53] [] 0 0 (by decide)) u118 118),Z2041,Z2041⟩,⟨(R u122 Z3093 122),(zp false [39,51,54] [] 0 0 (by decide)),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,31,55] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R (R (zp true [28,59,62] [] 0 0 (by decide)) u63 63) u93 93) u127 127),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R (R Z2203 u105 105) u110 110),(zp false [9,27,39] [] 0 0 (by decide)),(R (R Z2203 u105 105) u110 110),(R (R Z2203 u105 105) u110 110)⟩,(zb 20 4 (by decide))⟩,⟨⟨Z828,(zp true [11,37,47] [] 0 0 (by decide)),Z828,Z828⟩,⟨(R Z1492 u61 61),(R (R (zp true [41,59,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1492 u61 61),(R Z1492 u61 61)⟩,⟨bk49.1.1.2.1.1,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,(zb 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 47 5 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,38,55] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R Z1540 u14 14),(zp false [23,24] [40] 0 0 (by decide)),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R u84 Z186 84),(zp true [14,41] [32] 0 1 (by decide)),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1091 u117 117),(R (zp true [21,25,55] [] 0 0 (by decide)) u90 90),(R Z1091 u117 117),(R Z1091 u117 117)⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [3,39,53] [] 0 0 (by decide)) u118 118),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R Z2809 u63 63),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z366,(zp true [35,47] [32] 0 1 (by decide)),Z366,Z366⟩,⟨Z1184,(R (zp true [25,31,59] [] 0 0 (by decide)) u90 90),Z1184,Z1184⟩,⟨(R (R Z2048 u101 101) u111 111),(zp false [6,9,23] [] 0 0 (by decide)),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩,⟨⟨(R Z586 u16 16),(zp true [7,35,55] [] 0 0 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1308,(zp true [31,35,55] [] 0 0 (by decide)),Z1308,Z1308⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp false [9,29,53] [] 0 0 (by decide)) u94 94) u118 118),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(m.conC 3 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R Z958 u20 20),(R (zp true [14,22,28] [] 0 0 (by decide)) u93 93),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1603,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z1603,Z1603⟩,⟨(R u122 bk113.2.1.1.1.1 122),(zp false [18,20,30] [] 0 0 (by decide)),(R u122 bk113.2.1.1.1.1 122),(R u122 bk113.2.1.1.1.1 122)⟩⟩,⟨⟨(R Z272 u14 14),(zp true [22,41] [16] 1 0 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1108,(R (R (zp true [21,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z1108,Z1108⟩,⟨Z1859,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z1859,Z1859⟩,⟨(R u64 Z2845 64),(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z391,(zp true [41,59] [32] 0 1 (by decide)),Z391,Z391⟩,⟨Z1200,(R (R (R (zp true [25,47,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1200,Z1200⟩,⟨Z2064,(zp false [6,23,27] [] 0 0 (by decide)),Z2064,Z2064⟩,(zb 3 4 (by decide))⟩,⟨⟨Z612,(zp true [11,14,22] [] 0 0 (by decide)),Z612,Z612⟩,⟨Z1371,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1371,Z1371⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zb 29 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 63 3 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u84 Z1020 84),(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u64 Z1634 64),(zp false [3,18,39] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2626,(R (zp false [20,23,53] [] 0 0 (by decide)) u118 118),Z2626,Z2626⟩⟩,⟨⟨Z309,(zp true [26,47] [32] 0 1 (by decide)),Z309,Z309⟩,⟨(R (R Z1147 u94 94) u118 118),(zp true [22,31,55] [] 0 0 (by decide)),(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨Z1889,(zp false [5,17,51] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2872,(zp false [27,39,51] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨(R (R Z455 u77 77) u105 105),(zp true [7,14,31] [] 0 0 (by decide)),(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,⟨(R Z1226 u20 20),(R (R (zp true [26,47,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2085,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z2085,Z2085⟩,(zb 11 0 (by decide))⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [11,22,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1416,(zp true [35,47,59] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (R (zp true [7,62] [32] 0 1 (by decide)) u63 63) u127 127),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u84 Z1036 84),(R (R (zp true [14,38,62] [] 0 0 (by decide)) u63 63) u127 127),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2671,(zp false [20,33,51] [] 0 0 (by decide)),Z2671,Z2671⟩⟩,⟨⟨Z343,(R (R (R (zp true [28,62] [32] 0 0 (by decide)) u63 63) u93 93) u127 127),Z343,Z343⟩,⟨Z1163,(zp true [22,47,55] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨(R (R Z1995 u110 110) u118 118),(R (zp false [5,23,53] [] 0 0 (by decide)) u118 118),(R (R Z1995 u110 110) u118 118),(R (R Z1995 u110 110) u118 118)⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z512,(R (zp true [7,25,47] [] 0 0 (by decide)) u90 90),Z512,Z512⟩,⟨(R u84 Z1244 84),(R (R (R (zp true [28,37,62] [] 0 0 (by decide)) u63 63) u93 93) u127 127),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2101,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z2101,Z2101⟩,(zb 17 4 (by decide))⟩,⟨⟨Z811,(zp true [11,31,38] [] 0 0 (by decide)),Z811,Z811⟩,⟨Z1449,(zp true [38,41,59] [] 0 0 (by decide)),Z1449,Z1449⟩,⟨(R Z2457 u16 16),(zp false [17,20,27] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 41 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 51 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,(zp true [11,41,55] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1572,(zp false [3,5,23] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.1.1.1.1,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (R (zp true [14,62] [16] 1 0 (by decide)) u63 63) u127 127),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1096,(R (zp true [21,28,47] [] 0 0 (by decide)) u93 93),Z1096,Z1096⟩,⟨bk107.1.1.2.2.2.2,(zp false [5,6,18] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2823,(zp false [23,30,33] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨Z376,(R (R (zp true [35,62] [32] 0 1 (by decide)) u63 63) u127 127),Z376,Z376⟩,⟨Z1188,(R (zp true [25,35,55] [] 0 0 (by decide)) u90 90),Z1188,Z1188⟩,⟨Z2052,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),Z2052,Z2052⟩,(m.conC 0 (by decide))⟩,⟨⟨(R Z590 u16 16),(zp true [7,37,59] [] 0 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1313,(zp true [31,37,55] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 59 0 (by decide)),Z35,Z35⟩,⟨(R u84 Z967 84),(zp true [14,22,59] [] 0 0 (by decide)),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1619 u93 93),(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u78 Z282 78),(R (R (zp true [22,62] [32] 0 1 (by decide)) u63 63) u127 127),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1112,(R (zp true [22,25,35] [] 0 0 (by decide)) u90 90),Z1112,Z1112⟩,⟨Z1867,(R (zp false [5,15,27] [] 0 0 (by decide)) u16 16),Z1867,Z1867⟩,⟨(R u64 Z2849 64),(R (R (zp false [24,29,53] [] 0 0 (by decide)) u94 94) u118 118),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z395,(zp true [47,59] [32] 0 1 (by decide)),Z395,Z395⟩,⟨Z1205,(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),Z1205,Z1205⟩,⟨Z2068,(zp false [6,24,27] [] 0 0 (by decide)),Z2068,Z2068⟩,(zb 5 2 (by decide))⟩,⟨⟨Z616,(zp true [11,14,47] [] 0 0 (by decide)),Z616,Z616⟩,⟨Z1389,(zp true [35,37,38] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp false [15,20,53] [] 0 0 (by decide)) u16 16) u118 118),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zp true [7,25] [32] 0 1 (by decide)) u90 90),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u84 Z1024 84),(zp true [14,31,38] [] 0 0 (by decide)),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u64 Z1643 64),(zp false [3,20,33] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R Z2651 u20 20),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z323,(R (R (zp true [26,62] [32] 0 1 (by decide)) u63 63) u127 127),Z323,Z323⟩,⟨Z1151,(zp true [22,35,55] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1956,(zp false [5,20,23] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R (R Z2887 u118 118) u128 128),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨Z469,(R (zp true [7,21,25] [] 0 0 (by decide)) u90 90),Z469,Z469⟩,⟨Z1231,(R (zp true [28,31,38] [] 0 0 (by decide)) u93 93),Z1231,Z1231⟩,⟨Z2089,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z2089,Z2089⟩,(zb 11 4 (by decide))⟩,⟨⟨Z756,(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),Z756,Z756⟩,⟨Z1423,(zp true [37,38,47] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [11,59] [32] 0 1 (by decide)),Z141,Z141⟩,⟨(R u84 Z1040 84),(zp true [14,47,55] [] 0 0 (by decide)),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1754,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z1754,Z1754⟩,⟨Z2675,(R (zp false [20,51,53] [] 0 0 (by decide)) u118 118),Z2675,Z2675⟩⟩,⟨⟨Z348,(zp true [31,41] [32] 0 1 (by decide)),Z348,Z348⟩,⟨Z1167,(R (R (zp true [22,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1167,Z1167⟩,⟨Z2017,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),Z2017,Z2017⟩,⟨Z3052,(zp false [30,39,51] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [7,26,62] [] 0 0 (by decide)) u63 63) u127 127),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1251,(R (zp true [28,41,59] [] 0 0 (by decide)) u93 93),Z1251,Z1251⟩,⟨(R Z2176 u58 58),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),(R Z2176 u58 58),(R Z2176 u58 58)⟩,(zb 18 2 (by decide))⟩,⟨⟨(R u78 Z815 78),(zp true [11,31,59] [] 0 0 (by decide)),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u84 Z1459 84),(R (R (zp true [38,55,62] [] 0 0 (by decide)) u63 63) u127 127),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R (R (R Z2484 u110 110) u111 111) u128 128),(zp false [17,20,39] [] 0 0 (by decide)),(R (R (R Z2484 u110 110) u111 111) u128 128),(R (R (R Z2484 u110 110) u111 111) u128 128)⟩,(zb 42 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 51 5 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R Z907 u20 20),(zp true [11,47,59] [] 0 0 (by decide)),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1577,(zp false [3,6,20] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [21,55] [16] 1 0 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1100,(zp true [21,37,55] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1840,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),Z1840,Z1840⟩,⟨(R Z2836 u117 117),(R (zp false [23,39,53] [] 0 0 (by decide)) u118 118),(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z380,(zp true [37,55] [32] 0 1 (by decide)),Z380,Z380⟩,⟨Z1192,(R (zp true [25,37,55] [] 0 0 (by decide)) u90 90),Z1192,Z1192⟩,⟨Z2056,(R (zp false [6,17,53] [] 0 0 (by decide)) u118 118),Z2056,Z2056⟩,(m.conC 2 (by decide))⟩,⟨⟨Z594,(R (R (zp true [7,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z594,Z594⟩,⟨Z1321,(zp true [31,38,47] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 59 3 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u84 Z972 84),(R (zp true [14,25,59] [] 0 0 (by decide)) u90 90),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1623 u127 127),(R (R (zp false [3,15,53] [] 0 0 (by decide)) u16 16) u118 118),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨bk113.2.1.2.2.1,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z290 78),(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1122,(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),Z1122,Z1122⟩,⟨Z1878,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u118 118),Z1878,Z1878⟩,⟨Z2853,(R (zp false [24,30,53] [] 0 0 (by decide)) u118 118),Z2853,Z2853⟩⟩,⟨⟨Z400,(R (R (zp true [55,62] [16] 1 0 (by decide)) u63 63) u127 127),Z400,Z400⟩,⟨Z1215,(zp true [26,31,59] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z2077,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),Z2077,Z2077⟩,(zb 6 4 (by decide))⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u94 94),(zp true [11,21,41] [] 0 0 (by decide)),(R (R u78 (R Z718 u77 77) 78) u94 94),(R (R u78 (R Z718 u77 77) 78) u94 94)⟩,⟨Z1397,(zp true [35,38,47] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zb 31 4 (by decide))⟩⟩,⟨⟨⟨Z88,(zp true [7,31] [32] 0 1 (by decide)),Z88,Z88⟩,⟨(R u84 Z1028 84),(zp true [14,31,59] [] 0 0 (by decide)),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1659,(zp false [3,20,54] [] 0 0 (by decide)),Z1659,Z1659⟩,⟨Z2659,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z2659,Z2659⟩⟩,⟨⟨Z330,(R (zp true [28,41] [32] 0 1 (by decide)) u93 93),Z330,Z330⟩,⟨Z1155,(zp true [22,37,55] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1965,(zp false [5,20,30] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨(R Z2891 u128 128),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z484 u14 14),(R (zp true [7,22,25] [] 0 0 (by decide)) u90 90),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1235,(R (zp true [28,31,59] [] 0 0 (by decide)) u93 93),Z1235,Z1235⟩,⟨Z2093,(zp false [9,17,24] [] 0 0 (by decide)),Z2093,Z2093⟩,(zb 14 2 (by decide))⟩,⟨⟨(R (R Z773 u77 77) u111 111),(zp true [11,26,31] [] 0 0 (by decide)),(R (R Z773 u77 77) u111 111),(R (R Z773 u77 77) u111 111)⟩,⟨Z1432,(zp true [37,41,47] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1063,(R (R (zp true [14,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z1063,Z1063⟩,⟨Z1769,(zp false [3,30,33] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨Z2750,(zp false [23,24,30] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨Z353,(zp true [31,55] [32] 0 1 (by decide)),Z353,Z353⟩,⟨Z1176,(R (zp true [25,26,59] [] 0 0 (by decide)) u90 90),Z1176,Z1176⟩,⟨Z2028,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u94 94) u118 118),Z2028,Z2028⟩,⟨(R u122 Z3080 122),(R (zp false [33,39,53] [] 0 0 (by decide)) u118 118),(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,31,37] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1278,(R (R (R (zp true [28,47,62] [] 0 0 (by decide)) u63 63) u93 93) u127 127),Z1278,Z1278⟩,⟨(R u122 Z2195 122),(zp false [9,24,30] [] 0 0 (by decide)),(R u122 Z2195 122),(R u122 Z2195 122)⟩,(zb 20 0 (by decide))⟩,⟨⟨(R u78 Z819 78),(R (R (zp true [11,35,62] [] 0 0 (by decide)) u63 63) u127 127),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1471,(R (R (zp true [41,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1471,Z1471⟩,⟨bk49.1.1.1.2.1,(zp false [17,23,39] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 44 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 53 5 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u84 Z925 84),(R (R (zp true [11,59,62] [] 0 0 (by decide)) u63 63) u127 127),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1584,(zp false [3,6,39] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [17,39,53] [] 0 0 (by decide)) u118 118),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R Z268 u14 14),(zp true [22,31] [32] 0 1 (by decide)),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1104,(R (R (zp true [21,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1104,Z1104⟩,⟨Z1850,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),Z1850,Z1850⟩,⟨Z2841,(R (zp false [23,53,54] [] 0 0 (by decide)) u118 118),Z2841,Z2841⟩⟩,⟨⟨Z384,(R (R (zp true [38,62] [16] 1 0 (by decide)) u63 63) u127 127),Z384,Z384⟩,⟨Z1196,(R (R (R (zp true [25,38,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1196,Z1196⟩,⟨Z2060,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z2060,Z2060⟩,(m.conC 11 (by decide))⟩,⟨⟨Z605,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z605,Z605⟩,⟨Z1360,(zp true [31,41,47] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R (zp false [15,18,53] [] 0 0 (by decide)) u16 16) u118 118),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,(zb 27 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u84 Z1016 84),(zp true [14,26,47] [] 0 0 (by decide)),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1627,(zp false [3,17,33] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk113.2.1.1.2.1,(zp false [20,23,24] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z300,(R (R (R (zp true [25,62] [32] 0 1 (by decide)) u63 63) u90 90) u127 127),Z300,Z300⟩,⟨(R Z1142 u94 94),(R (zp true [22,28,47] [] 0 0 (by decide)) u93 93),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1885,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),Z1885,Z1885⟩,⟨(R u64 Z2857 64),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [7,11,37] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1222 u20 20),(R (R (zp true [26,38,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2081,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),Z2081,Z2081⟩,(zb 7 3 (by decide))⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(zp true [11,22,26] [] 0 0 (by decide)),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,⟨Z1410,(zp true [35,41,55] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [15,24,27] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [7,55] [32] 0 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u84 Z1032 84),(R (R (zp true [14,35,62] [] 0 0 (by decide)) u63 63) u127 127),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R (R Z1674 u94 94) u128 128),(R (zp false [3,23,53] [] 0 0 (by decide)) u118 118),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u84 Z2664 84),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z335,(R (zp true [28,55] [32] 0 0 (by decide)) u93 93),Z335,Z335⟩,⟨Z1159,(zp true [22,38,59] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨(R (R (R Z1990 u101 101) u110 110) u118 118),(zp false [5,23,24] [] 0 0 (by decide)),(R (R (R Z1990 u101 101) u110 110) u118 118),(R (R (R Z1990 u101 101) u110 110) u118 118)⟩,⟨(R u126 (R u122 Z2989 122) 126),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R u126 (R u122 Z2989 122) 126),(R u126 (R u122 Z2989 122) 126)⟩⟩,⟨⟨(R u78 Z496 78),(zp true [7,22,55] [] 0 0 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u84 Z1239 84),(R (zp true [28,35,55] [] 0 0 (by decide)) u93 93),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2097,(zp false [9,17,39] [] 0 0 (by decide)),Z2097,Z2097⟩,(zb 17 0 (by decide))⟩,⟨⟨(R u78 Z805 78),(R (R (zp true [11,26,62] [] 0 0 (by decide)) u63 63) u127 127),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1445,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1445,Z1445⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,18,20] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 38 5 (by decide))⟩⟩,⟨⟨⟨(R u84 Z175 84),(zp true [14,31] [16] 1 0 (by decide)),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1068,(R (R (zp true [21,22,62] [] 0 0 (by decide)) u63 63) u127 127),Z1068,Z1068⟩,⟨Z1780,(zp false [3,33,39] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨(R Z2758 u62 62),(zp false [23,27,51] [] 0 0 (by decide)),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z359,(zp true [35,37] [32] 0 1 (by decide)),Z359,Z359⟩,⟨Z1180,(R (R (zp true [25,28,59] [] 0 0 (by decide)) u90 90) u93 93),Z1180,Z1180⟩,⟨(R (R Z2043 u101 101) u111 111),(R (zp false [5,51,53] [] 0 0 (by decide)) u118 118),(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,⟨(R u122 Z3094 122),(R (zp false [39,53,54] [] 0 0 (by decide)) u118 118),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u63 63) u127 127),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R (R (R Z1302 u90 90) u93 93) u121 121),(zp true [31,35,37] [] 0 0 (by decide)),(R (R (R Z1302 u90 90) u93 93) u121 121),(R (R (R Z1302 u90 90) u93 93) u121 121)⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(zb 20 5 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,37,55] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1520,(zp true [47,55,59] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨bk49.1.1.2.2.2.2,(zp false [17,24,30] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 48 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,38,59] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R Z1541 u62 62),(zp false [3,5,6] [] 0 0 (by decide)),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [17,27,53] [] 0 0 (by decide)) u118 118),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨(R u84 Z187 84),(zp true [14,47] [32] 0 1 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1093 u93 93) u117 117),(R (R (R (zp true [21,25,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),(R (R Z1093 u93 93) u117 117),(R (R Z1093 u93 93) u117 117)⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2810,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z2810,Z2810⟩⟩,⟨⟨Z369,(zp true [35,55] [32] 0 1 (by decide)),Z369,Z369⟩,⟨Z1185,(R (R (R (zp true [25,31,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1185,Z1185⟩,⟨Z2049,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),Z2049,Z2049⟩,(R u64 (zu 63 0 [55,47,31] (by decide)) 64)⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [7,35,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1309,(R (R (zp true [31,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z1309,Z1309⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zb 23 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 54 5 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R Z959 u20 20),(zp true [14,22,31] [] 0 0 (by decide)),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1604,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z1604,Z1604⟩,⟨(R u122 bk113.1.2.2.2.2.2 122),(zp false [18,23,27] [] 0 0 (by decide)),(R u122 bk113.1.2.2.2.2.2 122),(R u122 bk113.1.2.2.2.2.2 122)⟩⟩,⟨⟨(R Z273 u14 14),(zp true [22,55] [16] 1 0 (by decide)),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1109,(R (R (zp true [21,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1109,Z1109⟩,⟨Z1862,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Z1862,Z1862⟩,⟨Z2846,(R (zp false [24,29,33] [] 0 0 (by decide)) u94 94),Z2846,Z2846⟩⟩,⟨⟨Z392,(R (R (zp true [41,62] [16] 1 0 (by decide)) u63 63) u127 127),Z392,Z392⟩,⟨Z1201,(R (zp true [25,55,59] [] 0 0 (by decide)) u90 90),Z1201,Z1201⟩,⟨Z2065,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z2065,Z2065⟩,(zb 3 5 (by decide))⟩,⟨⟨Z613,(R (zp true [11,14,25] [] 0 0 (by decide)) u90 90),Z613,Z613⟩,⟨Z1383,(zp true [31,55,59] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk43.2.1.2.1.1,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 29 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [7,11] [32] 0 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u84 Z1021 84),(R (zp true [14,28,47] [] 0 0 (by decide)) u93 93),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1636,(zp false [3,20,23] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨Z2628,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z2628,Z2628⟩⟩,⟨⟨Z310,(zp true [26,55] [16] 1 0 (by decide)),Z310,Z310⟩,⟨Z1148,(R (R (zp true [22,31,62] [] 0 0 (by decide)) u63 63) u127 127),Z1148,Z1148⟩,⟨bk45.1.1.2.2.1,(R (zp false [5,17,53] [] 0 0 (by decide)) u118 118),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2873,(R (zp false [27,39,53] [] 0 0 (by decide)) u118 118),Z2873,Z2873⟩⟩,⟨⟨Z459,(zp true [7,14,47] [] 0 0 (by decide)),Z459,Z459⟩,⟨(R Z1227 u20 20),(R (R (zp true [26,55,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2086,(zp false [6,30,33] [] 0 0 (by decide)),Z2086,Z2086⟩,(zb 11 1 (by decide))⟩,⟨⟨(R Z748 u16 16),(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1417,(R (R (zp true [35,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1417,Z1417⟩,⟨bk107.2.2.1.1.1,(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [11,31] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u84 Z1037 84),(zp true [14,41,47] [] 0 0 (by decide)),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,27,39] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u84 Z2672 84),(R (zp false [20,33,53] [] 0 0 (by decide)) u118 118),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z344,(R (R (R (zp true [28,62] [32] 0 1 (by decide)) u63 63) u93 93) u127 127),Z344,Z344⟩,⟨Z1164,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1164,Z1164⟩,⟨Z1996,(R (zp false [5,27,29] [] 0 0 (by decide)) u94 94),Z1996,Z1996⟩,⟨bk107.2.2.2.1.2.1,(R (R (zp false [29,53,54] [] 0 0 (by decide)) u94 94) u118 118),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,25,55] [] 0 0 (by decide)) u90 90),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u84 Z1245 84),(R (R (R (zp true [28,38,62] [] 0 0 (by decide)) u63 63) u93 93) u127 127),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [9,20,30] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zb 17 5 (by decide))⟩,⟨⟨Z812,(zp true [11,31,41] [] 0 0 (by decide)),Z812,Z812⟩,⟨(R u84 Z1456 84),(R (R (zp true [38,41,62] [] 0 0 (by decide)) u63 63) u127 127),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2479,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z2479,Z2479⟩,(zb 41 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 51 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z904 u20 20),(zp true [11,41,59] [] 0 0 (by decide)),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1573,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),Z1573,Z1573⟩,⟨(R (R (R u113 Z2521 113) u117 117) u121 121),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R (R (R u113 Z2521 113) u117 117) u121 121),(R (R (R u113 Z2521 113) u117 117) u121 121)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [14,62] [32] 0 1 (by decide)) u63 63) u127 127),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1097,(R (R (R (zp true [21,28,62] [] 0 0 (by decide)) u63 63) u93 93) u127 127),Z1097,Z1097⟩,⟨bk107.1.1.2.2.2.1,(zp false [5,6,23] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2832,(zp false [23,30,39] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨(R Z377 u16 16),(zp true [37,38] [32] 0 1 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1189,(R (zp true [25,35,59] [] 0 0 (by decide)) u90 90),Z1189,Z1189⟩,⟨Z2053,(R (R (zp false [6,15,53] [] 0 0 (by decide)) u16 16) u118 118),Z2053,Z2053⟩,(zb 0 1 (by decide))⟩,⟨⟨(R Z591 u16 16),(R (R (zp true [7,37,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1315,(zp true [31,37,59] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨(R u43 Z2225 43),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 59 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u84 Z969 84),(R (R (zp true [14,22,62] [] 0 0 (by decide)) u63 63) u127 127),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R Z1620 u93 93) u127 127),(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R (R Z1620 u93 93) u127 127),(R (R Z1620 u93 93) u127 127)⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u78 Z284 78),(R (zp true [25,31] [32] 0 1 (by decide)) u90 90),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1113,(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),Z1113,Z1113⟩,⟨Z1874,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z1874,Z1874⟩,⟨Z2850,(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),Z2850,Z2850⟩⟩,⟨⟨Z396,(R (R (zp true [47,62] [32] 0 1 (by decide)) u63 63) u127 127),Z396,Z396⟩,⟨Z1209,(R (zp true [26,28,55] [] 0 0 (by decide)) u93 93),Z1209,Z1209⟩,⟨Z2069,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),Z2069,Z2069⟩,(zb 5 4 (by decide))⟩,⟨⟨Z617,(zp true [11,14,55] [] 0 0 (by decide)),Z617,Z617⟩,⟨Z1391,(zp true [35,37,47] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 31 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [7,26] [32] 0 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u84 Z1025 84),(zp true [14,31,41] [] 0 0 (by decide)),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1646 u16 16),(zp false [3,20,39] [] 0 0 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2652 u20 20),(zp false [20,27,30] [] 0 0 (by decide)),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z326,(R (zp true [28,31] [32] 0 1 (by decide)) u93 93),Z326,Z326⟩,⟨Z1152,(R (R (zp true [22,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z1152,Z1152⟩,⟨Z1959,(zp false [5,20,24] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨(R (R Z2888 u118 118) u128 128),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩⟩,⟨⟨Z474,(zp true [7,21,37] [] 0 0 (by decide)),Z474,Z474⟩,⟨(R u84 Z1232 84),(R (zp true [28,31,41] [] 0 0 (by decide)) u93 93),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2090,(R (zp false [9,15,27] [] 0 0 (by decide)) u16 16),Z2090,Z2090⟩,(zb 11 5 (by decide))⟩,⟨⟨Z758,(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),Z758,Z758⟩,⟨Z1425,(zp true [37,38,55] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨bk45.1.2.2.1.1,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨Z159,(R (R (zp true [11,62] [16] 1 0 (by decide)) u63 63) u127 127),Z159,Z159⟩,⟨(R u84 Z1041 84),(zp true [14,47,59] [] 0 0 (by decide)),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1755,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z1755,Z1755⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [20,53,54] [] 0 0 (by decide)) u118 118),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z349,(zp true [31,47] [16] 1 0 (by decide)),Z349,Z349⟩,⟨Z1168,(R (R (zp true [25,26,28] [] 0 0 (by decide)) u90 90) u93 93),Z1168,Z1168⟩,⟨Z2018,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),Z2018,Z2018⟩,⟨(R u64 Z3069 64),(R (zp false [30,51,53] [] 0 0 (by decide)) u118 118),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,28,47] [] 0 0 (by decide)) u93 93),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1255,(R (R (R (zp true [28,41,62] [] 0 0 (by decide)) u63 63) u93 93) u127 127),Z1255,Z1255⟩,⟨Z2177,(zp false [9,23,30] [] 0 0 (by decide)),Z2177,Z2177⟩,(zb 18 3 (by decide))⟩,⟨⟨(R u78 Z816 78),(R (R (zp true [11,31,62] [] 0 0 (by decide)) u63 63) u127 127),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R Z1462 u90 90),(R (R (zp true [38,59,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R (R (R Z2485 u110 110) u111 111) u128 128),(zp false [17,20,51] [] 0 0 (by decide)),(R (R (R Z2485 u110 110) u111 111) u128 128),(R (R (R Z2485 u110 110) u111 111) u128 128)⟩,(zb 42 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 53 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z908,(R (R (zp true [11,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z908,Z908⟩,⟨Z1578,(zp false [3,6,23] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk49.1.2.1.2.1,(zp false [17,30,39] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [21,55] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1101,(R (R (zp true [21,37,62] [] 0 0 (by decide)) u63 63) u127 127),Z1101,Z1101⟩,⟨Z1841,(zp false [5,6,39] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨(R (R Z2837 u117 117) u127 127),(zp false [23,39,54] [] 0 0 (by decide)),(R (R Z2837 u117 117) u127 127),(R (R Z2837 u117 117) u127 127)⟩⟩,⟨⟨Z381,(zp true [37,59] [32] 0 1 (by decide)),Z381,Z381⟩,⟨Z1193,(R (zp true [25,37,59] [] 0 0 (by decide)) u90 90),Z1193,Z1193⟩,⟨Z2057,(zp false [6,18,27] [] 0 0 (by decide)),Z2057,Z2057⟩,(m.conC 5 (by decide))⟩,⟨⟨Z597,(zp true [7,41,55] [] 0 0 (by decide)),Z597,Z597⟩,⟨Z1324,(zp true [31,38,55] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 59 4 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z979,(R (R (R (zp true [14,25,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z979,Z979⟩,⟨(R (R Z1624 u93 93) u127 127),(zp false [3,17,20] [] 0 0 (by decide)),(R (R Z1624 u93 93) u127 127),(R (R Z1624 u93 93) u127 127)⟩,⟨bk113.2.1.2.1.2.1,(R (R (zp false [18,29,53] [] 0 0 (by decide)) u94 94) u118 118),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R u78 Z291 78),(R (zp true [25,55] [16] 1 0 (by decide)) u90 90),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1124,(zp true [22,26,31] [] 0 0 (by decide)),Z1124,Z1124⟩,⟨Z1879,(zp false [5,17,20] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R u64 Z2854 64),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z402,(R (R (zp true [55,62] [32] 0 1 (by decide)) u63 63) u127 127),Z402,Z402⟩,⟨Z1216,(R (R (zp true [26,31,62] [] 0 0 (by decide)) u63 63) u127 127),Z1216,Z1216⟩,⟨Z2078,(zp false [6,27,33] [] 0 0 (by decide)),Z2078,Z2078⟩,(zb 7 0 (by decide))⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u110 110),(zp true [11,21,47] [] 0 0 (by decide)),(R (R u78 (R Z719 u77 77) 78) u110 110),(R (R u78 (R Z719 u77 77) 78) u110 110)⟩,⟨Z1407,(zp true [35,38,55] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [7,35] [32] 0 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u84 Z1029 84),(R (R (zp true [14,31,62] [] 0 0 (by decide)) u63 63) u127 127),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1668,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z1668,Z1668⟩,⟨(R u84 Z2661 84),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z331,(R (zp true [28,47] [16] 1 0 (by decide)) u93 93),Z331,Z331⟩,⟨Z1156,(zp true [22,37,59] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z1967,(zp false [5,20,39] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨(R (R Z2892 u118 118) u128 128),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩⟩,⟨⟨(R Z485 u14 14),(zp true [7,22,31] [] 0 0 (by decide)),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1236,(R (R (R (zp true [28,31,62] [] 0 0 (by decide)) u63 63) u93 93) u127 127),Z1236,Z1236⟩,⟨Z2094,(zp false [9,17,27] [] 0 0 (by decide)),Z2094,Z2094⟩,(zb 14 3 (by decide))⟩,⟨⟨(R (R Z774 u77 77) u111 111),(zp true [11,26,47] [] 0 0 (by decide)),(R (R Z774 u77 77) u111 111),(R (R Z774 u77 77) u111 111)⟩,⟨(R Z1434 u20 20),(R (R (zp true [37,41,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨bk45.2.2.1.1.1,(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨(R Z166 u20 20),(zp true [14,26] [16] 1 0 (by decide)),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1064,(R (R (zp true [14,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1064,Z1064⟩,⟨Z1772,(zp false [3,30,39] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨(R Z2755 u62 62),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z354,(zp true [31,59] [32] 0 1 (by decide)),Z354,Z354⟩,⟨Z1177,(R (R (R (zp true [25,26,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1177,Z1177⟩,⟨Z2029,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),Z2029,Z2029⟩,⟨(R u122 Z3082 122),(R (zp false [33,51,53] [] 0 0 (by decide)) u118 118),(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,31,38] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1279,(R (zp true [28,55,59] [] 0 0 (by decide)) u93 93),Z1279,Z1279⟩,⟨(R u122 Z2197 122),(zp false [9,24,39] [] 0 0 (by decide)),(R u122 Z2197 122),(R u122 Z2197 122)⟩,(zb 20 1 (by decide))⟩,⟨⟨Z821,(zp true [11,37,38] [] 0 0 (by decide)),Z821,Z821⟩,⟨Z1477,(zp true [41,55,59] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [17,23,53] [] 0 0 (by decide)) u118 118),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 44 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 54 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R Z934 u90 90),(R (R (zp true [14,21,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1586,(zp false [3,6,54] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨(R u122 bk113.1.2.2.1.2.1 122),(R (zp false [17,51,53] [] 0 0 (by decide)) u118 118),(R u122 bk113.1.2.2.1.2.1 122),(R u122 bk113.1.2.2.1.2.1 122)⟩⟩,⟨⟨(R Z269 u14 14),(zp true [22,35] [16] 1 0 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1105,(zp true [21,47,55] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1853,(zp false [5,9,20] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R u64 Z2842 64),(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z386,(R (R (zp true [38,62] [32] 0 1 (by decide)) u63 63) u127 127),Z386,Z386⟩,⟨Z1197,(R (zp true [25,41,59] [] 0 0 (by decide)) u90 90),Z1197,Z1197⟩,⟨Z2061,(zp false [6,20,30] [] 0 0 (by decide)),Z2061,Z2061⟩,(zb 3 0 (by decide))⟩,⟨⟨Z607,(zp true [7,55,59] [] 0 0 (by decide)),Z607,Z607⟩,⟨Z1361,(zp true [31,41,55] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2242,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z2242,Z2242⟩,(zb 27 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(m.conC 7 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u84 Z1017 84),(zp true [14,26,55] [] 0 0 (by decide)),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u64 Z1629 64),(zp false [3,17,39] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.2.1.1.1.2.2,(zp false [20,23,27] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z302,(zp true [26,31] [16] 1 0 (by decide)),Z302,Z302⟩,⟨(R (R Z1143 u94 94) u118 118),(R (zp true [22,28,59] [] 0 0 (by decide)) u93 93),(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨Z1886,(zp false [5,17,30] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R u64 Z2858 64),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u94 94) u118 118),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [7,11,47] [] 0 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1223 u20 20),(zp true [26,41,47] [] 0 0 (by decide)),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2082,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z2082,Z2082⟩,(zb 7 5 (by decide))⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(zp true [11,22,38] [] 0 0 (by decide)),(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1411,(zp true [35,41,59] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk107.2.1.2.2.2.2,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(zb 33 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [7,59] [32] 0 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u84 Z1033 84),(zp true [14,37,38] [] 0 0 (by decide)),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R (R Z1675 u94 94) u128 128),(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u84 Z2667 84),(zp false [20,30,33] [] 0 0 (by decide)),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z336,(R (zp true [28,55] [32] 0 1 (by decide)) u93 93),Z336,Z336⟩,⟨Z1160,(R (R (zp true [22,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1160,Z1160⟩,⟨(R (R Z1991 u101 101) u110 110),(zp false [5,23,27] [] 0 0 (by decide)),(R (R Z1991 u101 101) u110 110),(R (R Z1991 u101 101) u110 110)⟩,⟨(R u122 (R (R Z2996 u90 90) u121 121) 122),(R (R (zp false [29,39,53] [] 0 0 (by decide)) u94 94) u118 118),(R u122 (R (R Z2996 u90 90) u121 121) 122),(R u122 (R (R Z2996 u90 90) u121 121) 122)⟩⟩,⟨⟨(R u78 Z498 78),(zp true [7,22,59] [] 0 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u84 Z1240 84),(R (R (R (zp true [28,35,62] [] 0 0 (by decide)) u63 63) u93 93) u127 127),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2098,(R (zp false [9,17,53] [] 0 0 (by decide)) u118 118),Z2098,Z2098⟩,(zb 17 1 (by decide))⟩,⟨⟨(R u78 Z806 78),(R (zp true [11,28,47] [] 0 0 (by decide)) u93 93),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1446,(zp true [37,55,59] [] 0 0 (by decide)),Z1446,Z1446⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 39 1 (by decide))⟩⟩,⟨⟨⟨Z178,(zp true [14,31] [32] 0 1 (by decide)),Z178,Z178⟩,⟨Z1071,(R (R (zp true [21,25,28] [] 0 0 (by decide)) u90 90) u93 93),Z1071,Z1071⟩,⟨Z1781,(zp false [3,33,51] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨(R Z2760 u62 62),(R (zp false [23,27,53] [] 0 0 (by decide)) u118 118),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z360,(zp true [35,38] [32] 0 1 (by decide)),Z360,Z360⟩,⟨Z1181,(R (R (R (R (zp true [25,28,62] [] 0 0 (by decide)) u63 63) u90 90) u93 93) u127 127),Z1181,Z1181⟩,⟨(R (R Z2044 u101 101) u111 111),(zp false [6,9,17] [] 0 0 (by decide)),(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,⟨(R Z3103 u128 128),(R (zp false [51,53,54] [] 0 0 (by decide)) u118 118),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z559,(zp true [7,35,37] [] 0 0 (by decide)),Z559,Z559⟩,⟨(R (R Z1304 u90 90) u121 121),(zp true [31,35,38] [] 0 0 (by decide)),(R (R Z1304 u90 90) u121 121),(R (R Z1304 u90 90) u121 121)⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(zb 22 3 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,37,59] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1521,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z1521,Z1521⟩,⟨bk49.1.1.2.2.2.1,(zp false [17,24,39] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,(zb 47 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
