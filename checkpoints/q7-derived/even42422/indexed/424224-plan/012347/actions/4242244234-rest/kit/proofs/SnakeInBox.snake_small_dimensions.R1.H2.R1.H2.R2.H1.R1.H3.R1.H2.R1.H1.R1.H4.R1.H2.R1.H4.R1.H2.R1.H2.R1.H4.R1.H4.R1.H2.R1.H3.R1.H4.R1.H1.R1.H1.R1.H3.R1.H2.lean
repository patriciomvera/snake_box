import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s31091 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 17347441217) (lf 8174478674646052) (lf 3589)) (node (lf 8104385361822854) (lf 15420594372684) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 25550742698) (lf 6767928951204904) (lf 25550742698) (lf 25550742698)) (node (lf 31769177) (lf 14523744937002) (lf 31769177) (lf 31769177))) (node (node (lf 27017941639) (lf 198961) (lf 9021515219640358) (lf 27017941639)) (node (lf 8200149547) (lf 6415394811697168) (lf 8200149547) (lf 8200149547)) (node (lf 25953661617) (lf 7190829419495470) (lf 25953661617) (lf 25953661617)) (node (lf 117443) (lf 7328538151626760) (lf 117443) (lf 117443))) (node (node (lf 6581132809) (lf 209251) (lf 6697974670850104) (lf 6581132809)) (node (lf 32124526223) (lf 7892864646271000) (lf 32124526223) (lf 32124526223)) (node (lf 8177645701663940) (lf 7895893671979072) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 31333126312) (lf 12116652214284) (lf 31333126312) (lf 31333126312))) (node (node (lf 14863981684872) (lf 26212366360) (lf 14863981684872) (lf 14863981684872)) (node (lf 30700069) (lf 11566111019038) (lf 30700069) (lf 30700069)) (node (lf 11828556983210000) (lf 8952252160589908) (lf 11828556983210000) (lf 11828556983210000)) (node (lf 33354359) (lf 6486038165872654) (lf 33354359) (lf 33354359)))) (node (node (node (lf 75403) (lf 201607) (lf 8316178236731428) (lf 75403)) (node (lf 14105727525) (lf 30115950688) (lf 14105727525) (lf 14105727525)) (node (lf 8740695583) (lf 14041353328680) (lf 8740695583) (lf 8740695583)) (node (lf 63003) (lf 15350796159024) (lf 63003) (lf 63003))) (node (node (lf 11279883) (lf 201023) (lf 8316453919946794) (lf 11279883)) (node (lf 14645746213) (lf 12526304652304) (lf 14645746213) (lf 14645746213)) (node (lf 5839625836689654788) (lf 45674542) (lf 5839625836689654788) (lf 5839625836689654788)) (node (lf 27576901) (lf 8315212405953544) (lf 27576901) (lf 27576901))) (node (node (lf 23660403848) (lf 213369) (lf 9023441780922424) (lf 23660403848)) (node (lf 6589012497) (lf 7893826718952472) (lf 6589012497) (lf 6589012497)) (node (lf 14651005453) (lf 14045649344584) (lf 14651005453) (lf 14651005453)) (node (lf 14657821229) (lf 17615036634124) (lf 14657821229) (lf 14657821229))) (node (node (lf 29838093454) (lf 11980317154348) (lf 29838093454) (lf 29838093454)) (node (lf 24878343831) (lf 24469072926) (lf 24878343831) (lf 24878343831)) (node (lf 108115) (lf 28355598344) (lf 108115) (lf 108115)) (node (lf 6777925770117435448) (lf 9020687364687886) (lf 6777925770117435448) (lf 6777925770117435448)))) (node (node (node (lf 39129733) (lf 203021) (lf 9021514951204900) (lf 39129733)) (node (lf 31321313959) (lf 5921439209238544) (lf 31321313959) (lf 31321313959)) (node (lf 25954184863) (lf 23398997036) (lf 25954184863) (lf 25954184863)) (node (lf 32815693) (lf 16795920558136) (lf 32815693) (lf 32815693))) (node (node (lf 10615537167) (lf 216393) (lf 6627329974497328) (lf 10615537167)) (node (lf 16243075668644) (lf 14038132103184) (lf 16243075668644) (lf 16243075668644)) (node (lf 60658375) (lf 27428165686) (lf 60658375) (lf 60658375)) (node (lf 64342693) (lf 6909074462504968) (lf 64342693) (lf 64342693))) (node (node (lf 40184453) (lf 217471) (lf 8600954971672636) (lf 40184453)) (node (lf 25950509737) (lf 26883428376) (lf 25950509737) (lf 25950509737)) (node (lf 16247379040964) (lf 52492360) (lf 16247379040964) (lf 16247379040964)) (node (lf 34288293583) (lf 13081949796364) (lf 34288293583) (lf 34288293583))) (node (node (lf 18979) (lf 23396677678) (lf 18979) (lf 18979)) (node (lf 17068599) (lf 13765133242398) (lf 17068599) (lf 17068599)) (node (lf 8600134121530564) (lf 28366627852) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 6849983639570143324) (lf 6486038971179028) (lf 6849983639570143324) (lf 6849983639570143324)))) (node (node (node (lf 43851399) (lf 199973) (lf 6627328632320038) (lf 43851399)) (node (lf 8175442375036040) (lf 7047751441333264) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 8740698673) (lf 27425544236) (lf 8740698673) (lf 8740698673)) (node (lf 33866321) (lf 16799286225004) (lf 33866321) (lf 33866321))) (node (node (lf 27824823947) (lf 221525) (lf 9023440707180592) (lf 27824823947)) (node (lf 14914706987) (lf 17474107535376) (lf 14914706987) (lf 14914706987)) (node (lf 5911824443228325896) (lf 24460193846) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 64868007) (lf 9023435338471432) (lf 64868007) (lf 64868007))) (node (node (lf 48049799) (lf 11222520970264) (lf 9023170124238928) (lf 48049799)) (node (lf 63792787) (lf 15413595389976) (lf 63792787) (lf 63792787)) (node (lf 8389164252632262) (lf 53540940) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 64874163) (lf 17623358165004) (lf 64874163) (lf 64874163))) (node (node (lf 8033879178167428) (lf 50415168) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 25952612009) (lf 15414401744926) (lf 25952612009) (lf 25952612009)) (node (lf 108231) (lf 14526155098132) (lf 108231) (lf 108231)) (node (lf 34560931519) (lf 9020138414176276) (lf 34560931519) (lf 34560931519))))) (node (node (node (node (lf 34311) (lf 17346904641) (lf 6626778608066596) (lf 34311)) (node (lf 6587436581) (lf 17482170301516) (lf 6587436581) (lf 6587436581)) (node (lf 33604330666) (lf 7261197358891048) (lf 33604330666) (lf 33604330666)) (node (lf 31765017) (lf 14526160865322) (lf 31765017) (lf 31765017))) (node (node (lf 27017945737) (lf 199987) (lf 6626779413372970) (lf 27017945737)) (node (lf 6051088909) (lf 8948669620967440) (lf 6051088909) (lf 6051088909)) (node (lf 13288409755824) (lf 13217525956654) (lf 13288409755824) (lf 13288409755824)) (node (lf 118467) (lf 6625950216243208) (lf 118467) (lf 118467))) (node (node (lf 6581131785) (lf 207209) (lf 8386824543696952) (lf 6581131785)) (node (lf 25681548943) (lf 6415395885439000) (lf 25681548943) (lf 25681548943)) (node (lf 8177645701663880) (lf 8951424842508352) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 28628523) (lf 15964957591564) (lf 28628523) (lf 28628523))) (node (node (lf 14868143220872) (lf 15415081746462) (lf 14868143220872) (lf 14868143220872)) (node (lf 30702101) (lf 23126890526) (lf 30702101) (lf 30702101)) (node (lf 30253883081) (lf 28486725716) (lf 30253883081) (lf 30253883081)) (node (lf 66973427) (lf 8385994272825358) (lf 66973427) (lf 66973427)))) (node (node (node (lf 99987) (lf 207763) (lf 7331290688813092) (lf 99987)) (node (lf 7663276553) (lf 17484863044704) (lf 7663276553) (lf 7663276553)) (node (lf 17062723103) (lf 14591109146664) (lf 17062723103) (lf 17062723103)) (node (lf 128733) (lf 16797529073712) (lf 128733) (lf 128733))) (node (node (lf 27156618379) (lf 215361) (lf 8317003675764778) (lf 27156618379)) (node (lf 25413638827) (lf 25807585296) (lf 25413638827) (lf 25413638827)) (node (lf 28642218693) (lf 7472305472045110) (lf 28642218693) (lf 28642218693)) (node (lf 28625445) (lf 7330462296989704) (lf 28625445) (lf 28625445))) (node (node (lf 27963499144) (lf 221561) (lf 8598068753628220) (lf 27963499144)) (node (lf 8737020433) (lf 8949357889481752) (lf 8737020433) (lf 8737020433)) (node (lf 5984586550283110412) (lf 27701320776) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 6561611424266754092) (lf 15966568210444) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 8139281) (lf 51206188) (lf 8139281) (lf 8139281)) (node (lf 33201943223) (lf 7050089782607902) (lf 33201943223) (lf 33201943223)) (node (lf 124627) (lf 14523467587592) (lf 124627) (lf 124627)) (node (lf 6777925769845846072) (lf 8601361114520590) (lf 6777925769845846072) (lf 6777925769845846072)))) (node (node (node (lf 51718789) (lf 200975) (lf 8390120394250276) (lf 51718789)) (node (lf 31319216805) (lf 6765864145661968) (lf 31319216805) (lf 31319216805)) (node (lf 34276212383) (lf 7260510700989484) (lf 34276212383) (lf 34276212383)) (node (lf 58043085) (lf 16795922131006) (lf 58043085) (lf 58043085))) (node (node (lf 4866635143709728266) (lf 210255) (lf 8597654826151984) (lf 4866635143709728266)) (node (lf 6589011471) (lf 7895887229528080) (lf 6589011471) (lf 6589011471)) (node (lf 60657287) (lf 7895892329801782) (lf 60657287) (lf 60657287)) (node (lf 29151847) (lf 9020136803563528) (lf 29151847) (lf 29151847))) (node (node (lf 14588969297028) (lf 13420736819216) (lf 9023442317793340) (lf 14588969297028)) (node (lf 6767586187497616) (lf 7895338547451928) (lf 6767586187497616) (lf 6767586187497616)) (node (lf 6020121941324106766) (lf 27702369356) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34288291503) (lf 16243057784844) (lf 34288291503) (lf 34288291503))) (node (node (lf 84643) (lf 14594749278262) (lf 84643) (lf 84643)) (node (lf 8739122713) (lf 27421874206) (lf 8739122713) (lf 8739122713)) (node (lf 8600133718083732) (lf 28374507532) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 6849877879488034876) (lf 6486176410133524) (lf 6849877879488034876) (lf 6849877879488034876)))) (node (node (node (lf 6977933276680327) (lf 197927) (lf 8597653483974694) (lf 6977933276680327)) (node (lf 10488109895271434) (lf 21244165136) (lf 10488109895271434) (lf 10488109895271434)) (node (lf 17071665) (lf 8951009841290284) (lf 17071665) (lf 17071665)) (node (lf 17622443342040) (lf 17624993693812) (lf 17622443342040) (lf 17622443342040))) (node (node (lf 6132957785691270) (lf 218455) (lf 6908805221740594) (lf 6132957785691270)) (node (lf 14910508559) (lf 6766277536267288) (lf 14910508559) (lf 14910508559)) (node (lf 31327621831) (lf 7472856570040384) (lf 31327621831) (lf 31327621831)) (node (lf 12674634408839240) (lf 12938336279564) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 7656974857) (lf 13423423281176) (lf 9023448223373416) (lf 7656974857)) (node (lf 14968341) (lf 39909400) (lf 14968341) (lf 14968341)) (node (lf 8389164117101710) (lf 28508203086) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 31779443) (lf 17624163474444) (lf 31779443) (lf 31779443))) (node (node (lf 7394316839) (lf 25812596800) (lf 7394316839) (lf 7394316839)) (node (lf 25818393768) (lf 34132786206) (lf 25818393768) (lf 25818393768)) (node (lf 126687) (lf 14522132745252) (lf 126687) (lf 126687)) (node (lf 34291441343) (lf 9023436949084180) (lf 34291441343) (lf 34291441343))))) (node (node (node (node (lf 71301) (lf 67501248) (lf 9019315927932964) (lf 71301)) (node (lf 7663276583) (lf 55658068) (lf 7663276583) (lf 7663276583)) (node (lf 32799277) (lf 13216719601704) (lf 32799277) (lf 32799277)) (node (lf 59093705) (lf 16383600024618) (lf 59093705) (lf 59093705))) (node (node (lf 7047339141565572) (lf 220469) (lf 8315766725174314) (lf 7047339141565572)) (node (lf 14641550861) (lf 11976547785744) (lf 14641550861) (lf 14641550861)) (node (lf 17618139967664) (lf 27426068526) (lf 17618139967664) (lf 17618139967664)) (node (lf 120483) (lf 6203875186985992) (lf 120483) (lf 120483))) (node (node (lf 10884489741) (lf 207213) (lf 9020280684969016) (lf 10884489741)) (node (lf 32123997839) (lf 23125317656) (lf 32123997839) (lf 32123997839)) (node (lf 54368971) (lf 50393152) (lf 54368971) (lf 54368971)) (node (lf 62248651) (lf 15965226028044) (lf 62248651) (lf 62248651))) (node (node (lf 57768084) (lf 26213937182) (lf 57768084) (lf 57768084)) (node (lf 10844766130423828) (lf 7189590321421342) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 28105347729) (lf 34150087776) (lf 28105347729) (lf 28105347729)) (node (lf 64868023) (lf 8597650262749198) (lf 64868023) (lf 64868023)))) (node (node (node (lf 5509637) (lf 198921) (lf 8597928093448228) (lf 5509637)) (node (lf 23800925861) (lf 99964) (lf 23800925861) (lf 23800925861)) (node (lf 17062190623) (lf 44101672) (lf 17062190623) (lf 17062190623)) (node (lf 128715) (lf 15971285258290) (lf 128715) (lf 128715))) (node (node (lf 9434636550935556) (lf 198981) (lf 9023165023965226) (lf 9434636550935556)) (node (lf 25413638821) (lf 7191375148781584) (lf 25413638821) (lf 25413638821)) (node (lf 8036632798268098) (lf 8950049110786102) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 62247653) (lf 7330599735944200) (lf 62247653) (lf 62247653))) (node (node (lf 47001235) (lf 212349) (lf 8317006091683900) (lf 47001235)) (node (lf 10699422554935312) (lf 7894513913724952) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 31864494789) (lf 28506630216) (lf 31864494789) (lf 31864494789)) (node (lf 16317982808236) (lf 12668289180684) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 25443857) (lf 13424771230766) (lf 25443857) (lf 25443857)) (node (lf 33199842983) (lf 25811255326) (lf 33199842983) (lf 33199842983)) (node (lf 6128983214411523140) (lf 14527762571272) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66975467) (lf 6625951826855956) (lf 66975467) (lf 66975467)))) (node (node (node (lf 3936775) (lf 213273) (lf 9023988852385828) (lf 3936775)) (node (lf 24876765833) (lf 7891764060893200) (lf 24876765833) (lf 24876765833)) (node (lf 50159263) (lf 7190829151060012) (lf 50159263) (lf 50159263)) (node (lf 48719) (lf 16795923703876) (lf 48719) (lf 48719))) (node (node (lf 27821153931) (lf 218447) (lf 8597929704060976) (lf 27821153931)) (node (lf 14911036967) (lf 30102568976) (lf 14911036967) (lf 14911036967)) (node (lf 14112034373) (lf 8951423500331062) (lf 14112034373) (lf 14112034373)) (node (lf 29150759) (lf 8598474091169800) (lf 29150759) (lf 29150759))) (node (node (lf 14433815) (lf 13216054804496) (lf 8600955240108094) (lf 14433815)) (node (lf 13217941770384) (lf 8950869717981208) (lf 13217941770384) (lf 13217941770384)) (node (lf 32132931275) (lf 14595940984908) (lf 32132931275) (lf 32132931275)) (node (lf 16455422287022) (lf 16793084132364) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 84517) (lf 51211318) (lf 84517) (lf 84517)) (node (lf 16255315481) (lf 27690310686) (lf 16255315481) (lf 16255315481)) (node (lf 60999) (lf 34418262028) (lf 60999) (lf 60999)) (node (lf 17076903487) (lf 8597238751192084) (lf 17076903487) (lf 17076903487)))) (node (node (node (lf 4757210232804084740) (lf 207143) (lf 7331290957248550) (lf 4757210232804084740)) (node (lf 10492233332311050) (lf 6415119933788176) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 17068593) (lf 8951422158153772) (lf 17068593) (lf 17068593)) (node (lf 54885) (lf 12937530972168) (lf 54885) (lf 54885))) (node (node (lf 7259959083474566) (lf 215393) (lf 8316454993688626) (lf 7259959083474566)) (node (lf 25682075307) (lf 7892177451498520) (lf 25682075307) (lf 25682075307)) (node (lf 31327621829) (lf 13769697693760) (lf 31327621829) (lf 31327621829)) (node (lf 12674634408824872) (lf 12114504722444) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 20574972553) (lf 13770107686936) (lf 20574972553) (lf 20574972553)) (node (lf 30702131) (lf 17475181279256) (lf 30702131) (lf 30702131)) (node (lf 10892384785) (lf 54063182) (lf 10892384785) (lf 10892384785)) (node (lf 32827989) (lf 8314800894396430) (lf 32827989) (lf 32827989))) (node (node (lf 5299825134215644166) (lf 14045659568200) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 25818386584) (lf 6767241756432424) (lf 25818386584) (lf 25818386584)) (node (lf 126615) (lf 14527769911332) (lf 126615) (lf 126615)) (node (lf 9024756338244798) (lf 6626091413294116) (lf 9024756338244798) (lf 9024756338244798))))) (node (node (node (node (lf 71303) (lf 67485888) (lf 8597240898675748) (lf 71303)) (node (lf 14107824679) (lf 17483252431956) (lf 14107824679) (lf 14107824679)) (node (lf 96941) (lf 26887622696) (lf 96941) (lf 96941)) (node (lf 47691) (lf 14523746509872) (lf 47691) (lf 47691))) (node (node (lf 7048439728771716) (lf 220471) (lf 8597654020845610) (lf 7048439728771716)) (node (lf 8200149517) (lf 7190138198191120) (lf 8200149517) (lf 8200149517)) (node (lf 102083) (lf 14591915501614) (lf 102083) (lf 102083)) (node (lf 8530729332999330) (lf 8174200038640648) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 23794622089) (lf 209263) (lf 8600954434801720) (lf 23794622089)) (node (lf 8386960926002318) (lf 6767926803721240) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 8247326714725514) (lf 17480549986368) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 62772907) (lf 12942094390284) (lf 62772907) (lf 62772907))) (node (node (lf 81439) (lf 15419379335208) (lf 81439) (lf 81439)) (node (lf 5588619561984091158) (lf 11978427882526) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 14390073069712) (lf 63608) (lf 14390073069712) (lf 14390073069712)) (node (lf 17345866297) (lf 8316450161850382) (lf 17345866297) (lf 17345866297)))) (node (node (node (lf 18094597) (lf 206089) (lf 9020690317477924) (lf 18094597)) (node (lf 24876765863) (lf 51181688) (lf 24876765863) (lf 24876765863)) (node (lf 50691759) (lf 6415536008748076) (lf 50691759) (lf 50691759)) (node (lf 25475661) (lf 14526164535352) (lf 25475661) (lf 25475661))) (node (node (lf 9434640309819908) (lf 209221) (lf 9023989657692202) (lf 9434640309819908)) (node (lf 12942929384612) (lf 13763255242768) (lf 12942929384612) (lf 12942929384612)) (node (lf 8036632797480068) (lf 7895067696074806) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64346853) (lf 8175436989231112) (lf 64346853) (lf 64346853))) (node (node (lf 22293011) (lf 210303) (lf 8317830725410876) (lf 22293011)) (node (lf 23802501777) (lf 8950045084254232) (lf 23802501777) (lf 23802501777)) (node (lf 15146256012484) (lf 15420037840968) (lf 15146256012484) (lf 15146256012484)) (node (lf 122479) (lf 15967641956364) (lf 122479) (lf 122479))) (node (node (lf 25461273) (lf 14182430317614) (lf 25461273) (lf 25461273)) (node (lf 8668024526163094) (lf 7261745772531742) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 29181184661) (lf 28362950668) (lf 29181184661) (lf 29181184661)) (node (lf 17346914925) (lf 6204151675507732) (lf 17346914925) (lf 17346914925)))) (node (node (node (lf 39654023) (lf 200993) (lf 6486041387098150) (lf 39654023)) (node (lf 6486041818646664) (lf 8947295231422480) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 34275683999) (lf 7472853885685804) (lf 34275683999) (lf 34275683999)) (node (lf 114383) (lf 16383609986128) (lf 114383) (lf 114383))) (node (node (lf 23529857679) (lf 212309) (lf 8598479459878960) (lf 23529857679)) (node (lf 8468059687) (lf 37810192) (lf 8468059687) (lf 8468059687)) (node (lf 10890807817) (lf 8952248134058038) (lf 10890807817) (lf 10890807817)) (node (lf 61197991) (lf 8599298724896776) (lf 61197991) (lf 61197991))) (node (node (lf 48050839) (lf 15419373043728) (lf 8601230923323460) (lf 48050839)) (node (lf 30174771) (lf 14588961663000) (lf 30174771) (lf 30174771)) (node (lf 32132931215) (lf 15420574711884) (lf 32132931215) (lf 32132931215)) (node (lf 124531) (lf 16245742149644) (lf 124531) (lf 124531))) (node (node (lf 30781297317) (lf 14594341644352) (lf 30781297317) (lf 30781297317)) (node (lf 14963225) (lf 14589768017950) (lf 14963225) (lf 14963225)) (node (lf 114393) (lf 14522128550932) (lf 114393) (lf 114393)) (node (lf 6886012573489609790) (lf 8316176089247764) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 4758337233298133510) (lf 203051) (lf 8598065800838182) (lf 4758337233298133510)) (node (lf 45962891) (lf 22586347536) (lf 45962891) (lf 45962891)) (node (lf 34544647869) (lf 34136456236) (lf 34544647869) (lf 34544647869)) (node (lf 6381115388755739682) (lf 6202225919532040) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 4464141) (lf 197987) (lf 8601228507404338) (lf 4464141)) (node (lf 23802498703) (lf 8947708622027800) (lf 23802498703) (lf 23802498703)) (node (lf 31325522569) (lf 14044574554176) (lf 31325522569) (lf 31325522569)) (node (lf 31333140680) (lf 16787446966284) (lf 31333140680) (lf 31333140680))) (node (node (lf 29165431433) (lf 51195928) (lf 29165431433) (lf 29165431433)) (node (lf 16020005) (lf 7470652983365662) (lf 16020005) (lf 16020005)) (node (lf 10891858449) (lf 17482429034574) (lf 10891858449) (lf 10891858449)) (node (lf 32946899156) (lf 6626088460504078) (lf 32946899156) (lf 32946899156))) (node (node (lf 23532490375) (lf 52512328) (lf 23532490375) (lf 23532490375)) (node (lf 65895091) (lf 7189591663598632) (lf 65895091) (lf 65895091)) (node (lf 23374409) (lf 14525086070822) (lf 23374409) (lf 23374409)) (node (lf 17347443321) (lf 9018628733160484) (lf 17347443321) (lf 17347443321)))))) (node (node (node (node (node (lf 5637) (lf 17347428929) (lf 8315216164049956) (lf 5637)) (node (lf 8104935117636742) (lf 53577292) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 33604335794) (lf 12529524829224) (lf 33604335794) (lf 33604335794)) (node (lf 25473561) (lf 14524550246442) (lf 25473561) (lf 25473561))) (node (node (lf 20573393541) (lf 201009) (lf 9023439365003302) (lf 20573393541)) (node (lf 6588487181) (lf 7048713514014736) (lf 6588487181) (lf 6588487181)) (node (lf 34544646841) (lf 7894516866514990) (lf 34544646841) (lf 34544646841)) (node (lf 117411) (lf 5851894024521736) (lf 117411) (lf 117411))) (node (node (lf 10876100105) (lf 199017) (lf 7331293373167672) (lf 10876100105)) (node (lf 25681548967) (lf 22588444696) (lf 25681548967) (lf 25681548967)) (node (lf 7614145052117128) (lf 28504533056) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 31332602024) (lf 12666410125324) (lf 31332602024) (lf 31332602024))) (node (node (lf 14868143221908) (lf 17480959458328) (lf 14868143221908) (lf 14868143221908)) (node (lf 30700053) (lf 8948396622106654) (lf 30700053) (lf 30700053)) (node (lf 28105874121) (lf 55636052) (lf 28105874121) (lf 28105874121)) (node (lf 31780407) (lf 6626775655276558) (lf 31780407) (lf 31780407)))) (node (node (node (lf 83595) (lf 203659) (lf 8597653215539236) (lf 83595)) (node (lf 7661177353) (lf 30107564128) (lf 7661177353) (lf 7661177353)) (node (lf 17062723127) (lf 14041354377256) (lf 17062723127) (lf 17062723127)) (node (lf 114397) (lf 15971284734000) (lf 114397) (lf 114397))) (node (node (lf 44899979) (lf 209815) (lf 9020141366966314) (lf 44899979)) (node (lf 14641547789) (lf 8949356815739920) (lf 14641547789) (lf 14641547789)) (node (lf 5840188786643076100) (lf 45676590) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 27576869) (lf 9018899852973064) (lf 27576869) (lf 27576869))) (node (node (lf 27955371144) (lf 214393) (lf 9023579219876920) (lf 27955371144)) (node (lf 6589010449) (lf 24467500056) (lf 6589010449) (lf 6589010449)) (node (lf 14649952781) (lf 8950876160432200) (lf 14649952781) (lf 14649952781)) (node (lf 16805829165) (lf 12668020744204) (lf 16805829165) (lf 16805829165))) (node (node (lf 29846224534) (lf 12530072972332) (lf 29846224534) (lf 29846224534)) (node (lf 33200369331) (lf 12528182651934) (lf 33200369331) (lf 33200369331)) (node (lf 43603) (lf 14519709476872) (lf 43603) (lf 43603)) (node (lf 6777925770117427256) (lf 9021511998414862) (lf 6777925770117427256) (lf 6777925770117427256)))) (node (node (node (lf 43324037) (lf 206093) (lf 8319476771639332) (lf 43324037)) (node (lf 31317118601) (lf 6062176698642448) (lf 31317118601) (lf 31317118601)) (node (lf 34276212407) (lf 11980306930732) (lf 34276212407) (lf 34276212407)) (node (lf 59095765) (lf 16246165788732) (lf 59095765) (lf 59095765))) (node (node (lf 4865508142411944966) (lf 212301) (lf 6697698719199280) (lf 4865508142411944966)) (node (lf 89647) (lf 14038133151760) (lf 89647) (lf 89647)) (node (lf 52792967) (lf 8950873744513078) (lf 52792967) (lf 52792967)) (node (lf 60132005) (lf 7331286930716680) (lf 60132005) (lf 60132005))) (node (node (lf 55915157) (lf 219519) (lf 9023167439884348) (lf 55915157)) (node (lf 23801975441) (lf 13764327936024) (lf 23801975441) (lf 23801975441)) (node (lf 106063) (lf 34143796296) (lf 106063) (lf 106063)) (node (lf 34288293551) (lf 13494268229644) (lf 34288293551) (lf 34288293551))) (node (node (lf 20003) (lf 26218133550) (lf 20003) (lf 20003)) (node (lf 14970409) (lf 13765134290974) (lf 14970409) (lf 14970409)) (node (lf 7755433910044820) (lf 28368203788) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 6849983639570143292) (lf 8315626333429780) (lf 6849983639570143292) (lf 6849983639570143292)))) (node (node (node (lf 52240007) (lf 202021) (lf 6697697377021990) (lf 52240007)) (node (lf 8175442375035016) (lf 7188488930737168) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 17071677) (lf 14041890199596) (lf 17071677) (lf 17071677)) (node (lf 6345578553394901072) (lf 17623916806252) (lf 6345578553394901072) (lf 6345578553394901072))) (node (node (lf 23529856647) (lf 210263) (lf 8601365677923376) (lf 23529856647)) (node (lf 14910510607) (lf 17474107537424) (lf 14910510607) (lf 14910510607)) (node (lf 5912387943877871624) (lf 17479207811126) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 60657319) (lf 9023985094289416) (lf 60657319) (lf 60657319))) (node (node (lf 6414433838244998) (lf 13421544225816) (lf 9023445002147920) (lf 6414433838244998)) (node (lf 16654588003474) (lf 15413596438552) (lf 16654588003474) (lf 16654588003474)) (node (lf 7825252091006094) (lf 27412983884) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 65922739) (lf 16386939738124) (lf 65922739) (lf 65922739))) (node (node (lf 15690632610948) (lf 51216448) (lf 15690632610948) (lf 15690632610948)) (node (lf 25952611993) (lf 8952244912832542) (lf 25952611993) (lf 25952611993)) (node (lf 126675) (lf 15971277393940) (lf 126675) (lf 126675)) (node (lf 34560929519) (lf 8598475701782548) (lf 34560929519) (lf 34560929519))))) (node (node (node (node (lf 34315) (lf 17345856065) (lf 8174890991509540) (lf 34315)) (node (lf 7661178405) (lf 17482178690124) (lf 7661178405) (lf 7661178405)) (node (lf 96829) (lf 7472303592996904) (lf 96829) (lf 96829)) (node (lf 59093717) (lf 14527771484202) (lf 59093717) (lf 59093717))) (node (node (lf 27022140041) (lf 205107) (lf 8315629286219818) (lf 27022140041)) (node (lf 14641550885) (lf 6415532250651664) (lf 14641550885) (lf 14641550885)) (node (lf 9020487664496816) (lf 7895066622332974) (lf 9020487664496816) (lf 9020487664496816)) (node (lf 118435) (lf 7329637663262728) (lf 118435) (lf 118435))) (node (node (lf 10876099081) (lf 209257) (lf 8597930777802808) (lf 10876099081)) (node (lf 32128196267) (lf 7189452077160472) (lf 32128196267) (lf 32128196267)) (node (lf 8177645701662856) (lf 30115151936) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 29152811) (lf 16239836547084) (lf 29152811) (lf 29152811))) (node (node (lf 58030741) (lf 15419376713758) (lf 58030741) (lf 58030741)) (node (lf 30689813) (lf 11840987879454) (lf 30689813) (lf 30689813)) (node (lf 28105872017) (lf 17483234340948) (lf 28105872017) (lf 28105872017)) (node (lf 64874167) (lf 8597100506931214) (lf 64874167) (lf 64874167)))) (node (node (node (lf 6836920372497540) (lf 209815) (lf 8175715625236516) (lf 6836920372497540)) (node (lf 14107828777) (lf 83576) (lf 14107828777) (lf 14107828777)) (node (lf 8470158879) (lf 14591110195240) (lf 8470158879) (lf 8470158879)) (node (lf 114379) (lf 17620552187952) (lf 114379) (lf 114379))) (node (node (lf 10339228171) (lf 219457) (lf 9020691122784298) (lf 10339228171)) (node (lf 31856089771) (lf 13213498376208) (lf 31856089771) (lf 31856089771)) (node (lf 30789702341) (lf 25817546806) (lf 30789702341) (lf 30789702341)) (node (lf 30722629) (lf 8174887233413128) (lf 30722629) (lf 30722629))) (node (node (lf 13380115) (lf 199555) (lf 9020281221839932) (lf 13380115)) (node (lf 8737018385) (lf 7050088977301528) (lf 8737018385) (lf 8737018385)) (node (lf 28105348805) (lf 14183087250504) (lf 28105348805) (lf 28105348805)) (node (lf 31871310509) (lf 16241447165964) (lf 31871310509) (lf 31871310509))) (node (node (lf 17055257) (lf 26217607212) (lf 17055257) (lf 17055257)) (node (lf 24878337687) (lf 7190827272011806) (lf 24878337687) (lf 24878337687)) (node (lf 108179) (lf 14523736024072) (lf 108179) (lf 108179)) (node (lf 128635) (lf 9023985899595790) (lf 128635) (lf 128635)))) (node (node (node (lf 51726981) (lf 203023) (lf 8601226628356132) (lf 51726981)) (node (lf 24874666633) (lf 7188076613873680) (lf 24874666633) (lf 24874666633)) (node (lf 50163375) (lf 7893829403307052) (lf 50163375) (lf 50163375)) (node (lf 113365) (lf 14527778299972) (lf 113365) (lf 113365))) (node (node (lf 4866635143709728262) (lf 213327) (lf 9019867294363696) (lf 4866635143709728262)) (node (lf 14911036971) (lf 28491950096) (lf 14911036971) (lf 14911036971)) (node (lf 8106588688450694) (lf 28501911606) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 31248999) (lf 7331424369671176) (lf 31248999) (lf 31248999))) (node (node (lf 8139287) (lf 11222518873104) (lf 9023579756747836) (lf 8139287)) (node (lf 13217941772456) (lf 27420301336) (lf 13217941772456) (lf 13217941772456)) (node (lf 6020685853485732878) (lf 8951014136257612) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 34288279215) (lf 16792815695884) (lf 34288279215) (lf 34288279215))) (node (node (lf 85667) (lf 15417633194038) (lf 85667) (lf 85667)) (node (lf 16257413687) (lf 14040011151390) (lf 16257413687) (lf 16257413687)) (node (lf 48729) (lf 31730751500) (lf 48729) (lf 48729)) (node (lf 6849983638762731580) (lf 6626913899537428) (lf 6849983638762731580) (lf 6849983638762731580)))) (node (node (node (lf 70153) (lf 200999) (lf 9019865952186406) (lf 70153)) (node (lf 10492233332577826) (lf 10877036149776) (lf 10492233332577826) (lf 10492233332577826)) (node (lf 8740172337) (lf 7895890987624492) (lf 8740172337) (lf 8740172337)) (node (lf 17622443342032) (lf 9776422983688) (lf 17622443342032) (lf 17622443342032))) (node (node (lf 7258857692533894) (lf 207763) (lf 8316180115779634) (lf 7258857692533894)) (node (lf 14914706959) (lf 7047752515075096) (lf 14914706959) (lf 14914706959)) (node (lf 28104298121) (lf 7895069038252096) (lf 28104298121) (lf 28104298121)) (node (lf 12674634408839208) (lf 16236883745804) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 14955017) (lf 13424765463576) (lf 9023997979191400) (lf 14955017)) (node (lf 30700083) (lf 34131213336) (lf 30700083) (lf 30700083)) (node (lf 107089) (lf 14596209420366) (lf 107089) (lf 107089)) (node (lf 16808995413) (lf 17624968783884) (lf 16808995413) (lf 16808995413))) (node (node (lf 7394315783) (lf 26222852160) (lf 7394315783) (lf 7394315783)) (node (lf 25818393752) (lf 21238968350) (lf 25818393752) (lf 25818393752)) (node (lf 114327) (lf 14522669618212) (lf 114327) (lf 114327)) (node (lf 34290392767) (lf 9023986704902164) (lf 34290392767) (lf 34290392767))))) (node (node (node (node (lf 75397) (lf 34560655552) (lf 6486178557617188) (lf 75397)) (node (lf 6587436553) (lf 55674452) (lf 6587436553) (lf 6587436553)) (node (lf 21732014455340) (lf 13216720650280) (lf 21732014455340) (lf 21732014455340)) (node (lf 59093657) (lf 16795916888106) (lf 59093657) (lf 59093657))) (node (node (lf 7048438653193348) (lf 210231) (lf 9019454172193834) (lf 7048438653193348)) (node (lf 8200149541) (lf 11976548834320) (lf 8200149541) (lf 8200149541)) (node (lf 17618139443376) (lf 7895891256059950) (lf 17618139443376) (lf 17618139443376)) (node (lf 124611) (lf 6485350165793800) (lf 124611) (lf 124611))) (node (node (lf 12853769) (lf 209261) (lf 8317005554812984) (lf 12853769)) (node (lf 6697148857535630) (lf 11840182573080) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 61709003) (lf 50395200) (lf 61709003) (lf 61709003)) (node (lf 62248619) (lf 17614499761164) (lf 62248619) (lf 62248619))) (node (node (lf 112828) (lf 21918971934) (lf 112828) (lf 112828)) (node (lf 93751) (lf 7893277768440862) (lf 93751) (lf 93751)) (node (lf 30253882001) (lf 30097338464) (lf 30253882001) (lf 30253882001)) (node (lf 17487962426550) (lf 9019862730960910) (lf 17487962426550) (lf 17487962426550)))) (node (node (node (lf 9703941) (lf 200969) (lf 9020140561659940) (lf 9703941)) (node (lf 24874667685) (lf 66668158) (lf 24874667685) (lf 24874667685)) (node (lf 11193036840655902) (lf 44103720) (lf 11193036840655902) (lf 11193036840655902)) (node (lf 17209723299018) (lf 16246163167282) (lf 17209723299018) (lf 17209723299018))) (node (node (lf 4830535838627795972) (lf 200005) (lf 8601227433662506) (lf 4830535838627795972)) (node (lf 31856089765) (lf 7895062595801104) (lf 31856089765) (lf 31856089765)) (node (lf 7473132551373956) (lf 7191380249055286) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64344805) (lf 9019449608791048) (lf 64344805) (lf 64344805))) (node (node (lf 14455020267667) (lf 213919) (lf 8598481070491708) (lf 14455020267667)) (node (lf 10700453749739536) (lf 25809682456) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 31867642573) (lf 14595404113992) (lf 31867642573) (lf 31867642573)) (node (lf 31871047852) (lf 16791473513484) (lf 31871047852) (lf 31871047852))) (node (node (lf 25461279) (lf 13426113413166) (lf 25461279) (lf 25461279)) (node (lf 25683644055) (lf 13215377424414) (lf 25683644055) (lf 25683644055)) (node (lf 6128138514200037396) (lf 15352396292104) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 130811) (lf 7329639273875476) (lf 130811) (lf 130811)))) (node (node (node (lf 10228231) (lf 218393) (lf 6626366559638566) (lf 10228231)) (node (lf 31321318057) (lf 20438855696) (lf 31321318057) (lf 31321318057)) (node (lf 66944687) (lf 25814925356) (lf 66944687) (lf 66944687)) (node (lf 65119) (lf 17620557430852) (lf 65119) (lf 65119))) (node (node (lf 21378702983) (lf 221519) (lf 9020142172272688) (lf 21378702983)) (node (lf 8468585999) (lf 15412521648144) (lf 8468585999) (lf 8468585999)) (node (lf 9816541705) (lf 30112530486) (lf 9816541705) (lf 9816541705)) (node (lf 62771943) (lf 8177086256685064) (lf 62771943) (lf 62771943))) (node (node (lf 40185491) (lf 13426105548816) (lf 9023167708319806) (lf 40185491)) (node (lf 13217941246096) (lf 27688737816) (lf 13217941246096) (lf 13217941246096)) (node (lf 28105873039) (lf 14595942033484) (lf 28105873039) (lf 28105873039)) (node (lf 17486886575278) (lf 17617720998924) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 11817509) (lf 17480967322678) (lf 11817509) (lf 11817509)) (node (lf 17068585) (lf 7895889108576286) (lf 17068585) (lf 17068585)) (node (lf 60951) (lf 14522663851022) (lf 60951) (lf 60951)) (node (lf 6886012574028586078) (lf 9019451219403796) (lf 6886012574028586078) (lf 6886012574028586078)))) (node (node (node (lf 4758336132710927364) (lf 208167) (lf 8175715893671974) (lf 4758336132710927364)) (node (lf 45963947) (lf 6766963657297936) (lf 45963947) (lf 45963947)) (node (lf 5769115597764849712) (lf 30109909036) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 54887) (lf 14311925749768) (lf 54887) (lf 54887))) (node (node (lf 7259959083209862) (lf 217441) (lf 8597929972496434) (lf 7259959083209862)) (node (lf 23802500751) (lf 21246262296) (lf 23802500751) (lf 23802500751)) (node (lf 28104297097) (lf 8950600208781376) (lf 28104297097) (lf 28104297097)) (node (lf 12674634408300584) (lf 12251944200204) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 24870465173) (lf 14044985595928) (lf 24870465173) (lf 24870465173)) (node (lf 13388309) (lf 6133646834028574) (lf 13388309) (lf 13388309)) (node (lf 13040393801) (lf 54065230) (lf 13040393801) (lf 13040393801)) (node (lf 32946899156) (lf 8596275873204238) (lf 32946899156) (lf 32946899156))) (node (node (lf 5299825683971458054) (lf 14045667956808) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 50166451) (lf 23129511976) (lf 50166451) (lf 50166451)) (node (lf 8670640303869078) (lf 17620549042212) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 9024755801373886) (lf 7329778860313636) (lf 9024755801373886) (lf 9024755801373886))))) (node (node (node (node (lf 75399) (lf 197891) (lf 9019453366887460) (lf 75399)) (node (lf 14103629321) (lf 58803808) (lf 14103629321) (lf 14103629321)) (node (lf 50690733) (lf 7473128226723880) (lf 50690733) (lf 50690733)) (node (lf 63069) (lf 14524551819312) (lf 63069) (lf 63069))) (node (node (lf 71179) (lf 198973) (lf 9019866489057322) (lf 71179)) (node (lf 14645748269) (lf 7893825645210640) (lf 14645748269) (lf 14645748269)) (node (lf 104131) (lf 30110433326) (lf 104131) (lf 104131)) (node (lf 117349) (lf 9018624975064072) (lf 117349) (lf 117349))) (node (node (lf 28089589385) (lf 218023) (lf 9023166903013432) (lf 28089589385)) (node (lf 8386960790473870) (lf 7049401782529048) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 105037) (lf 17480549988416) (lf 105037) (lf 105037)) (node (lf 65918635) (lf 15965762901004) (lf 65918635) (lf 65918635))) (node (node (lf 16530967) (lf 51204136) (lf 16530967) (lf 16530967)) (node (lf 5588619561984085014) (lf 7049402587835422) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 15421268400272) (lf 66649208) (lf 15421268400272) (lf 15421268400272)) (node (lf 16271069753) (lf 8597925140658190) (lf 16271069753) (lf 16271069753)))) (node (node (node (lf 9710085) (lf 208137) (lf 8177090014781476) (lf 9710085)) (node (lf 23800925833) (lf 34142485624) (lf 23800925833) (lf 23800925833)) (node (lf 50691743) (lf 6767379732257836) (lf 50691743) (lf 50691743)) (node (lf 32817757) (lf 15971286831160) (lf 32817757) (lf 32817757))) (node (node (lf 73231) (lf 211273) (lf 6486180168229936) (lf 73231)) (node (lf 16241464267940) (lf 8950593766330384) (lf 16241464267940) (lf 16241464267940)) (node (lf 101959) (lf 26891292726) (lf 101959) (lf 101959)) (node (lf 62245573) (lf 8316174478635016) (lf 62245573) (lf 62245573))) (node (node (lf 22295061) (lf 211867) (lf 9021518172430396) (lf 22295061)) (node (lf 25950510761) (lf 7191376222523416) (lf 25950510761) (lf 25950510761)) (node (lf 16245767640260) (lf 15420038889544) (lf 16245767640260) (lf 16245767640260)) (node (lf 17074789935) (lf 16242520911884) (lf 17074789935) (lf 17074789935))) (node (node (lf 25461265) (lf 14594747181102) (lf 25461265) (lf 25461265)) (node (lf 8668436978551958) (lf 7472852006637598) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 32940337813) (lf 28363475980) (lf 32940337813) (lf 32940337813)) (node (lf 17346914877) (lf 8315214016566292) (lf 17346914877) (lf 17346914877)))) (node (node (node (lf 43848327) (lf 203041) (lf 8174891259944998) (lf 43848327)) (node (lf 8175442375036068) (lf 5921851526102032) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 34275679903) (lf 7895066353897516) (lf 34275679903) (lf 34275679903)) (node (lf 130783) (lf 17620560576592) (lf 130783) (lf 130783))) (node (node (lf 27824824975) (lf 214357) (lf 9020691928090672) (lf 27824824975)) (node (lf 6319525391) (lf 37812240) (lf 6319525391) (lf 6319525391)) (node (lf 14112033289) (lf 47771702) (lf 14112033289) (lf 14112033289)) (node (lf 64872167) (lf 9021511193108488) (lf 64872167) (lf 64872167))) (node (node (lf 41758355) (lf 42803216) (lf 9023443391535172) (lf 41758355)) (node (lf 10774259140674578) (lf 14588962711576) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 27836386959) (lf 15420575760460) (lf 27836386959) (lf 27836386959)) (node (lf 30729779) (lf 17620136927244) (lf 30729779) (lf 30729779))) (node (node (lf 30780246661) (lf 14594751899712) (lf 30780246661) (lf 30780246661)) (node (lf 31748649) (lf 8951420279105566) (lf 31748649) (lf 31748649)) (node (lf 111303) (lf 14522665423892) (lf 111303) (lf 111303)) (node (lf 6885977045520137278) (lf 8597651068055572) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 4758337233298133508) (lf 207147) (lf 9020278269049894) (lf 4758337233298133508)) (node (lf 8245123388097674) (lf 11564230922256) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 25954185905) (lf 17477865631788) (lf 25954185905) (lf 25954185905)) (node (lf 118501) (lf 6624438387743752) (lf 118501) (lf 118501))) (node (node (lf 6581132813) (lf 200035) (lf 9023440975616050) (lf 6581132813)) (node (lf 32124526247) (lf 6415121007530008) (lf 32124526247) (lf 32124526247)) (node (lf 31329723081) (lf 14044575602752) (lf 31329723081) (lf 31329723081)) (node (lf 31333140648) (lf 17612083832844) (lf 31333140648) (lf 31333140648))) (node (node (lf 29173822101) (lf 21917397016) (lf 29173822101) (lf 29173822101)) (node (lf 16019989) (lf 7892865451577374) (lf 16019989) (lf 16019989)) (node (lf 13040392721) (lf 30120394836) (lf 13040392721) (lf 13040392721)) (node (lf 32946899156) (lf 6204150870201358) (lf 32946899156) (lf 32946899156))) (node (node (lf 31052353159) (lf 52528712) (lf 31052353159) (lf 31052353159)) (node (lf 65895083) (lf 23397948456) (lf 65895083) (lf 65895083)) (node (lf 31765077) (lf 14527770435622) (lf 31765077) (lf 31765077)) (node (lf 17347443297) (lf 6204153822991396) (lf 17347443297) (lf 17347443297)))))) (node (node (node (node (node (lf 9733) (lf 17346916961) (lf 9018903611069476) (lf 9733)) (node (lf 8104935922943110) (lf 27431596108) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 33604335786) (lf 8949360036965416) (lf 33604335786) (lf 33604335786)) (node (lf 31765065) (lf 14525087119402) (lf 31765065) (lf 31765065))) (node (node (lf 22720877189) (lf 204081) (lf 9023989120821286) (lf 22720877189)) (node (lf 14642600491) (lf 7189451003418640) (lf 14642600491) (lf 14642600491)) (node (lf 34544646833) (lf 25815449646) (lf 34544646833) (lf 34544646833)) (node (lf 120551) (lf 6203737748031496) (lf 120551) (lf 120551))) (node (node (lf 12853775) (lf 201065) (lf 8175718309591096) (lf 12853775)) (node (lf 23533014671) (lf 11565304664088) (lf 23533014671) (lf 23533014671)) (node (lf 8177095005538440) (lf 14594330372160) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 120427) (lf 12941289080844) (lf 120427) (lf 120427))) (node (node (lf 7612489329617032) (lf 13216058474526) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 16009749) (lf 6133921711937566) (lf 16009749) (lf 16009749)) (node (lf 30253883085) (lf 55638100) (lf 30253883085) (lf 30253883085)) (node (lf 33353331) (lf 6697144399978510) (lf 33353331) (lf 33353331)))) (node (node (node (lf 99979) (lf 205711) (lf 9019865683750948) (lf 99979)) (node (lf 14107824677) (lf 30115952736) (lf 14107824677) (lf 14107824677)) (node (lf 8740691487) (lf 27692932136) (lf 8740691487) (lf 8740691487)) (node (lf 113363) (lf 16246162642992) (lf 113363) (lf 113363))) (node (node (lf 53288587) (lf 211265) (lf 8316591358901290) (lf 53288587)) (node (lf 14645746189) (lf 7190825392963600) (lf 14645746189) (lf 14645746189)) (node (lf 5840189336398889988) (lf 34136980526) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 30726757) (lf 6486037360566280) (lf 30726757) (lf 30726757))) (node (node (lf 14317311564936) (lf 215971) (lf 9023991536740408) (lf 14317311564936)) (node (lf 8737021457) (lf 12527377345560) (lf 8737021457) (lf 8737021457)) (node (lf 5984586550283113540) (lf 7473269960645704) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 12815647313020972) (lf 12942899699724) (lf 12815647313020972) (lf 12815647313020972))) (node (node (lf 29846224526) (lf 14594746656812) (lf 29846224526) (lf 29846224526)) (node (lf 25684176551) (lf 12528183700510) (lf 25684176551) (lf 25684176551)) (node (lf 109267) (lf 14521856968712) (lf 109267) (lf 109267)) (node (lf 6777679273082794040) (lf 8600948797657102) (lf 6777679273082794040) (lf 6777679273082794040)))) (node (node (node (lf 51712645) (lf 208141) (lf 8600951750447140) (lf 51712645)) (node (lf 24876765861) (lf 6132545443344400) (lf 24876765861) (lf 24876765861)) (node (lf 25954180767) (lf 8948810818018348) (lf 25954180767) (lf 25954180767)) (node (lf 59095757) (lf 17620555333692) (lf 59095757) (lf 59095757))) (node (node (lf 4866634042318787590) (lf 216397) (lf 8175442357940272) (lf 4866634042318787590)) (node (lf 6589011495) (lf 8950868644239376) (lf 6589011495) (lf 6589011495)) (node (lf 60661447) (lf 7895480012938294) (lf 60661447) (lf 60661447)) (node (lf 8601235784829092) (lf 8175711867140104) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 28628560517) (lf 221567) (lf 8390123615475772) (lf 28628560517)) (node (lf 25950509713) (lf 13764328984600) (lf 25950509713) (lf 25950509713)) (node (lf 14919441935) (lf 26876112968) (lf 14919441935) (lf 14919441935)) (node (lf 32139746991) (lf 14318905096204) (lf 32139746991) (lf 32139746991))) (node (node (lf 22051) (lf 13218609922102) (lf 22051) (lf 22051)) (node (lf 14970393) (lf 8950595645378590) (lf 14970393) (lf 14970393)) (node (lf 8600134121530516) (lf 28369254412) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 6849983639570135100) (lf 8597101312237588) (lf 6849983639570135100) (lf 6849983639570135100)))) (node (node (node (lf 43855495) (lf 207141) (lf 8175441015762982) (lf 43855495)) (node (lf 87595) (lf 7469963909544976) (lf 87595) (lf 87595)) (node (lf 8740696625) (lf 8950872402335788) (lf 8740696625) (lf 8740696625)) (node (lf 9022690991124688) (lf 17623919951980) (lf 9022690991124688) (lf 9022690991124688))) (node (node (lf 27824823943) (lf 214359) (lf 9023990462998576) (lf 27824823943)) (node (lf 8468057615) (lf 5921852599843864) (lf 8468057615) (lf 8468057615)) (node (lf 31325523653) (lf 7191381591232576) (lf 31325523653) (lf 31325523653)) (node (lf 119401) (lf 11289062546444) (lf 119401) (lf 119401))) (node (node (lf 78361) (lf 13422886408216) (lf 9023994757965904) (lf 78361)) (node (lf 16020019) (lf 8952244107526168) (lf 16020019) (lf 16020019)) (node (lf 8389164252632206) (lf 17482160599116) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 125557) (lf 16799258171404) (lf 125557) (lf 125557))) (node (node (lf 15691169481860) (lf 25812594752) (lf 15691169481860) (lf 15691169481860)) (node (lf 24878338713) (lf 41480222) (lf 24878338713) (lf 24878338713)) (node (lf 108183) (lf 16246155302932) (lf 108183) (lf 108183)) (node (lf 34560929471) (lf 8599300335509524) (lf 34560929471) (lf 34560929471))))) (node (node (node (node (lf 4650039322884967428) (lf 34560918209) (lf 8315628480913444) (lf 4650039322884967428)) (node (lf 5513169417) (lf 54101582) (lf 5513169417) (lf 5513169417)) (node (lf 32801341) (lf 7894516061208616) (lf 32801341) (lf 32801341)) (node (lf 56994505) (lf 15971283161130) (lf 56994505) (lf 56994505))) (node (node (lf 27022144137) (lf 211253) (lf 8597104265027626) (lf 27022144137)) (node (lf 8199099917) (lf 7893275889392656) (lf 8199099917) (lf 8199099917)) (node (lf 17618139969720) (lf 13767281774638) (lf 17618139969720) (lf 17618139969720)) (node (lf 124651) (lf 8174062599686152) (lf 124651) (lf 124651))) (node (node (lf 12853773) (lf 199021) (lf 9020143246014520) (lf 12853773)) (node (lf 32123999887) (lf 7259820821862424) (lf 32123999887) (lf 32123999887)) (node (lf 104011) (lf 15418964099136) (lf 104011) (lf 104011)) (node (lf 62773995) (lf 17614231324684) (lf 62773995) (lf 62773995))) (node (node (lf 96404) (lf 42810398) (lf 96404) (lf 96404)) (node (lf 10844766130430996) (lf 8948671500015646) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 30253883025) (lf 58781792) (lf 30253883025) (lf 30253883025)) (node (lf 66973415) (lf 6627325411094542) (lf 66973415) (lf 66973415)))) (node (node (node (lf 68101) (lf 220075) (lf 8316453114640420) (lf 68101)) (node (lf 14105727497) (lf 99960) (lf 14105727497) (lf 14105727497)) (node (lf 17062194735) (lf 30108860456) (lf 17062194735) (lf 17062194735)) (node (lf 108235) (lf 17622162800688) (lf 108235) (lf 108235))) (node (node (lf 10346570253) (lf 220481) (lf 9021515756511274) (lf 10346570253)) (node (lf 25412589221) (lf 13213499424784) (lf 25412589221) (lf 25412589221)) (node (lf 28641168005) (lf 13218598649910) (lf 28641168005) (lf 28641168005)) (node (lf 30722597) (lf 8315624722817032) (lf 30722597) (lf 30722597))) (node (node (lf 39660179) (lf 201607) (lf 7331843665856572) (lf 39660179)) (node (lf 5478632320136138768) (lf 7190826466705432) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 31864494795) (lf 14183088299080) (lf 31864494795) (lf 31864494795)) (node (lf 31871060172) (lf 16791205077004) (lf 31871060172) (lf 31871060172))) (node (node (lf 25443865) (lf 17477875334188) (lf 25443865) (lf 25443865)) (node (lf 33200369319) (lf 7472302250819614) (lf 33200369319) (lf 33200369319)) (node (lf 109141) (lf 14524541333512) (lf 109141) (lf 109141)) (node (lf 33356411) (lf 6274108103346196) (lf 33356411) (lf 33356411)))) (node (node (node (lf 13491068014725) (lf 206095) (lf 9023439096567844) (lf 13491068014725)) (node (lf 31321313957) (lf 7258445358575632) (lf 31321313957) (lf 31321313957)) (node (lf 50163359) (lf 24472742956) (lf 50163359) (lf 50163359)) (node (lf 113357) (lf 15971289976900) (lf 113357) (lf 113357))) (node (node (lf 21378702987) (lf 215375) (lf 6697973597108272) (lf 21378702987)) (node (lf 8468586023) (lf 14587887921168) (lf 8468586023) (lf 8468586023)) (node (lf 102985) (lf 14592988194870) (lf 102985) (lf 102985)) (node (lf 27577927) (lf 9020274242518024) (lf 27577927) (lf 27577927))) (node (node (lf 6565383) (lf 13421542128656) (lf 9023992073611324) (lf 6565383)) (node (lf 12186746441872) (lf 14039205845016) (lf 12186746441872) (lf 12186746441872)) (node (lf 6020685853485730830) (lf 7895895282591820) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 17486886587598) (lf 17617452562444) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 87715) (lf 15419383005238) (lf 87715) (lf 87715)) (node (lf 7664849433) (lf 14040012199966) (lf 7664849433) (lf 7664849433)) (node (lf 45639) (lf 32804497420) (lf 45639) (lf 45639)) (node (lf 130687) (lf 7330601346556948) (lf 130687) (lf 130687)))) (node (node (node (lf 5509489161) (lf 202023) (lf 6697972254930982) (lf 5509489161)) (node (lf 5372023466279846922) (lf 10877037198352) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 17070649) (lf 28499290156) (lf 17070649) (lf 17070649)) (node (lf 17622443339984) (lf 12112894105608) (lf 17622443339984) (lf 17622443339984))) (node (node (lf 7259957204161670) (lf 211297) (lf 8597655094587442) (lf 7259957204161670)) (node (lf 5444221935647476750) (lf 7188490004479000) (lf 5444221935647476750) (lf 5444221935647476750)) (node (lf 31325523593) (lf 26893914176) (lf 31325523593) (lf 31325523593)) (node (lf 12673603213496360) (lf 17611278523404) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 23343625) (lf 13216056901656) (lf 9023998516062316) (lf 23343625)) (node (lf 16016933) (lf 20433661976) (lf 16016933) (lf 16016933)) (node (lf 10892384841) (lf 30118821966) (lf 10892384841) (lf 10892384841)) (node (lf 32830069) (lf 6203738553337870) (lf 32830069) (lf 32830069))) (node (node (lf 5298136284355380230) (lf 17480559688768) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 24878076056) (lf 17475986583582) (lf 24878076056) (lf 24878076056)) (node (lf 126663) (lf 14523474927652) (lf 126663) (lf 126663)) (node (lf 9024756340350174) (lf 6203878945082404) (lf 9024756340350174) (lf 9024756340350174))))) (node (node (node (node (lf 83589) (lf 34560655552) (lf 6626916047021092) (lf 83589)) (node (lf 14105727527) (lf 28505337940) (lf 14105727527) (lf 14105727527)) (node (lf 50690733) (lf 8950047231737896) (lf 50690733) (lf 50690733)) (node (lf 56988313) (lf 17620550615082) (lf 56988313) (lf 56988313))) (node (node (lf 7048439726935172) (lf 213303) (lf 6627329169190954) (lf 7048439726935172)) (node (lf 6588484109) (lf 8948807059921936) (lf 6588484109) (lf 6588484109)) (node (lf 35395) (lf 28499814446) (lf 35395) (lf 35395)) (node (lf 124579) (lf 6626087655197704) (lf 124579) (lf 124579))) (node (node (lf 21242377) (lf 205711) (lf 8598480533620792) (lf 21242377)) (node (lf 8386960926004390) (lf 8948670694709272) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 53843595) (lf 34141699136) (lf 53843595) (lf 53843595)) (node (lf 65920747) (lf 12117457523724) (lf 65920747) (lf 65920747))) (node (node (lf 57768084) (lf 14044989790248) (lf 57768084) (lf 57768084)) (node (lf 7664854567) (lf 23395327006) (lf 7664854567) (lf 7664854567)) (node (lf 30253879953) (lf 17484844953696) (lf 30253879953) (lf 30253879953)) (node (lf 17345867369) (lf 6697969033705486) (lf 17345867369) (lf 17345867369)))) (node (node (node (lf 18092549) (lf 201993) (lf 8316590553594916) (lf 18092549)) (node (lf 22726658697) (lf 66684542) (lf 22726658697) (lf 22726658697)) (node (lf 11197297584794670) (lf 34135407656) (lf 11197297584794670) (lf 11197297584794670)) (node (lf 113245) (lf 17620552712242) (lf 113245) (lf 113245))) (node (node (lf 9434640309819914) (lf 202053) (lf 9023439901874218) (lf 9434640309819914)) (node (lf 31859237549) (lf 26881331216) (lf 31859237549) (lf 31859237549)) (node (lf 8036082504795268) (lf 7261748993757238) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61196997) (lf 6627324605788168) (lf 61196997) (lf 61196997))) (node (node (lf 76309) (lf 215421) (lf 9020693538703420) (lf 76309)) (node (lf 23802501801) (lf 13214572118040) (lf 23802501801) (lf 23802501801)) (node (lf 31867640517) (lf 8951425916250184) (lf 31867640517) (lf 31867640517)) (node (lf 16317982808236) (lf 17616110380044) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 17052177) (lf 13770113454126) (lf 17052177) (lf 17052177)) (node (lf 6697699689188502) (lf 13215378472990) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 6128983214411523092) (lf 17620541702152) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 128755) (lf 8596276678510612) (lf 128755) (lf 128755)))) (node (node (node (lf 10231303) (lf 220441) (lf 8315216432485414) (lf 10231303)) (node (lf 31319216777) (lf 10464719286288) (lf 31319216777) (lf 31319216777)) (node (lf 66944671) (lf 13217256472620) (lf 66944671) (lf 66944671)) (node (lf 48671) (lf 15971293122640) (lf 48671) (lf 48671))) (node (node (lf 23526186631) (lf 206161) (lf 8598067143015472) (lf 23526186631)) (node (lf 14914708015) (lf 15412522696720) (lf 14914708015) (lf 14914708015)) (node (lf 14112034313) (lf 15417621921846) (lf 14112034313) (lf 14112034313)) (node (lf 64869095) (lf 8317823746088968) (lf 64869095) (lf 64869095))) (node (node (lf 41759383) (lf 13770105589776) (lf 9021519246172228) (lf 41759383)) (node (lf 91699) (lf 7895888303269912) (lf 91699) (lf 91699)) (node (lf 32132931271) (lf 8951426453121100) (lf 32132931271) (lf 32132931271)) (node (lf 17486885526702) (lf 16793889441804) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 5263725831013024772) (lf 13770118172736) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17068569) (lf 28495620126) (lf 17068569) (lf 17068569)) (node (lf 6165082517612825622) (lf 14523469160462) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 6886012574028577854) (lf 6627326216400916) (lf 6886012574028577854) (lf 6886012574028577854)))) (node (node (node (lf 4758337232222555140) (lf 197931) (lf 8316453383075878) (lf 4758337232222555140)) (node (lf 45438603) (lf 7189176125509648) (lf 45438603) (lf 45438603)) (node (lf 25954187961) (lf 45150252) (lf 25954187961) (lf 25954187961)) (node (lf 58987) (lf 16236078438408) (lf 58987) (lf 58987))) (node (node (lf 74257) (lf 218465) (lf 9020142440708146) (lf 74257)) (node (lf 32124526251) (lf 10878109891608) (lf 32124526251) (lf 32124526251)) (node (lf 31329718981) (lf 7895343916161088) (lf 31329718981) (lf 31329718981)) (node (lf 31333388969) (lf 12664262633484) (lf 31333388969) (lf 31333388969))) (node (node (lf 24870465161) (lf 14594741413912) (lf 24870465161) (lf 24870465161)) (node (lf 30696997) (lf 6415121812836382) (lf 30696997) (lf 30696997)) (node (lf 13040393745) (lf 34145369166) (lf 13040393745) (lf 13040393745)) (node (lf 64349412) (lf 9018488341415950) (lf 64349412) (lf 64349412))) (node (node (lf 5299825684776764422) (lf 14183106911304) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 50166443) (lf 6415535471877160) (lf 50166443) (lf 50166443)) (node (lf 111193) (lf 17622159654948) (lf 111193) (lf 111193)) (node (lf 8989227831901374) (lf 8174203796737060) (lf 8989227831901374) (lf 8989227831901374))))) (node (node (node (node (lf 83591) (lf 199555) (lf 6627328363884580) (lf 83591)) (node (lf 7663276581) (lf 58820192) (lf 7663276581) (lf 7663276581)) (node (lf 97855) (lf 7895340694935592) (lf 97855) (lf 97855)) (node (lf 42571) (lf 15349722413104) (lf 42571) (lf 42571))) (node (node (lf 3938827) (lf 199997) (lf 6697972791801898) (lf 3938827)) (node (lf 14642600461) (lf 24465402896) (lf 14642600461) (lf 14642600461)) (node (lf 100933) (lf 15416548180014) (lf 100933) (lf 100933)) (node (lf 28627557) (lf 6485625043702792) (lf 28627557) (lf 28627557))) (node (node (lf 28097979023) (lf 203659) (lf 8390123078604856) (lf 28097979023)) (node (lf 90673) (lf 7190139271932952) (lf 90673) (lf 90673)) (node (lf 14651005509) (lf 7895344989902920) (lf 14651005509) (lf 14651005509)) (node (lf 61707947) (lf 16240641856524) (lf 61707947) (lf 61707947))) (node (node (lf 16530959) (lf 26216558632) (lf 16530959) (lf 16530959)) (node (lf 25684176563) (lf 7190140077239326) (lf 25684176563) (lf 25684176563)) (node (lf 15421268398224) (lf 66649212) (lf 15421268398224) (lf 15421268398224)) (node (lf 17345860153) (lf 9020137608869902) (lf 17345860153) (lf 17345860153)))) (node (node (node (lf 18098693) (lf 198925) (lf 8317827504185380) (lf 18098693)) (node (lf 31319216807) (lf 34142485628) (lf 31319216807) (lf 31319216807)) (node (lf 66945727) (lf 7189592200469548) (lf 66945727) (lf 66945727)) (node (lf 24422989) (lf 16246164740152) (lf 24422989) (lf 24422989))) (node (node (lf 6316368399) (lf 213321) (lf 8597242509288496) (lf 6316368399)) (node (lf 16243075668650) (lf 7895337473710096) (lf 16243075668650) (lf 16243075668650)) (node (lf 20746823) (lf 8950598866604086) (lf 20746823) (lf 20746823)) (node (lf 62245541) (lf 8597649457442824) (lf 62245541) (lf 62245541))) (node (node (lf 40184467) (lf 213375) (lf 8319479992864828) (lf 40184467)) (node (lf 23802499729) (lf 7472851201331224) (lf 23802499729) (lf 23802499729)) (node (lf 16247379040970) (lf 8952250549977160) (lf 16247379040970) (lf 16247379040970)) (node (lf 12886153764588590) (lf 16792278822924) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 19799807111184) (lf 45696558) (lf 19799807111184) (lf 19799807111184)) (node (lf 8668436843023510) (lf 7895064474849310) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 32941386389) (lf 28364526604) (lf 32941386389) (lf 32941386389)) (node (lf 17346910781) (lf 9018901463585812) (lf 17346910781) (lf 17346910781)))) (node (node (node (lf 52236935) (lf 205089) (lf 8597103728156710) (lf 52236935)) (node (lf 8174891678910600) (lf 6414432739015696) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 8950050333482142) (lf 26888671276) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 114335) (lf 16798746208360) (lf 114335) (lf 114335))) (node (node (lf 27829019279) (lf 217429) (lf 8600953361059888) (lf 27829019279)) (node (lf 14910510631) (lf 34129116176) (lf 14910510631) (lf 14910510631)) (node (lf 14114132489) (lf 47773750) (lf 14114132489) (lf 14114132489)) (node (lf 62770887) (lf 8600947992350728) (lf 62770887) (lf 62770887))) (node (node (lf 41758343) (lf 51191824) (lf 9023580830489668) (lf 41758343)) (node (lf 48064147) (lf 8951419473799192) (lf 48064147) (lf 48064147)) (node (lf 32132404879) (lf 8952251086848076) (lf 32132404879) (lf 32132404879)) (node (lf 65923827) (lf 16248963387404) (lf 65923827) (lf 65923827))) (node (node (lf 11842341913732) (lf 15418975371328) (lf 11842341913732) (lf 11842341913732)) (node (lf 31748633) (lf 30106239006) (lf 31748633) (lf 31748633)) (node (lf 126681) (lf 14523470733332) (lf 126681) (lf 126681)) (node (lf 34560931575) (lf 9019863536267284) (lf 34560931575) (lf 34560931575)))) (node (node (node (lf 20573393543) (lf 208171) (lf 9020690585913382) (lf 20573393543)) (node (lf 88621) (lf 11564231970832) (lf 88621) (lf 88621)) (node (lf 34544647865) (lf 7893829671742510) (lf 34544647865) (lf 34544647865)) (node (lf 120549) (lf 7328125834763272) (lf 120549) (lf 120549))) (node (node (lf 10876100109) (lf 202083) (lf 9023578414570546) (lf 10876100109)) (node (lf 25682075279) (lf 6766964731039768) (lf 25682075279) (lf 25682075279)) (node (lf 29180138121) (lf 8950875086690368) (lf 29180138121) (lf 29180138121)) (node (lf 16042568028328) (lf 11429454825484) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 29173822089) (lf 26212364312) (lf 29173822089) (lf 29173822089)) (node (lf 30702137) (lf 22590017566) (lf 30702137) (lf 30702137)) (node (lf 13040390673) (lf 15421648453716) (lf 13040390673) (lf 13040390673)) (node (lf 64342228) (lf 6626363338413070) (lf 64342228) (lf 64342228))) (node (node (lf 6415535501558918) (lf 14183643782220) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 50161323) (lf 11979770059816) (lf 50161323) (lf 50161323)) (node (lf 23374361) (lf 17620549566502) (lf 23374361) (lf 23374361)) (node (lf 17347443265) (lf 6485628801799204) (lf 17347443265) (lf 17347443265)))))) (node (node (node (node (node (lf 5639) (lf 17346916929) (lf 6486041118662692) (lf 5639)) (node (lf 86569) (lf 27431598156) (lf 86569) (lf 86569)) (node (lf 33603806378) (lf 7050091124785192) (lf 33603806378) (lf 33603806378)) (node (lf 23368217) (lf 14525355555882) (lf 23368217) (lf 23368217))) (node (node (lf 22722978441) (lf 207153) (lf 6486041923969066) (lf 22722978441)) (node (lf 8199099941) (lf 23123220496) (lf 8199099941) (lf 8199099941)) (node (lf 34544644785) (lf 13217524908078) (lf 34544644785) (lf 34544644785)) (node (lf 124647) (lf 6485212726839304) (lf 124647) (lf 124647))) (node (node (lf 4463113) (lf 202089) (lf 8316455798995000) (lf 4463113)) (node (lf 32123999911) (lf 6133920906631192) (lf 32123999911) (lf 32123999911)) (node (lf 8177644761352328) (lf 14594331420736) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 29153899) (lf 14315683858444) (lf 29153899) (lf 29153899))) (node (node (lf 14868143221896) (lf 13426109218846) (lf 14868143221896) (lf 14868143221896)) (node (lf 30702117) (lf 6415396690745374) (lf 30702117) (lf 30702117)) (node (lf 28105874065) (lf 34146942036) (lf 28105874065) (lf 28105874065)) (node (lf 33353271) (lf 8315625528123406) (lf 33353271) (lf 33353271)))) (node (node (node (lf 83603) (lf 206083) (lf 6697971986495524) (lf 83603)) (node (lf 14103628297) (lf 17484854656096) (lf 14103628297) (lf 14103628297)) (node (lf 17062723119) (lf 28498241576) (lf 17062723119) (lf 17062723119)) (node (lf 113355) (lf 16795918460976) (lf 113355) (lf 113355))) (node (node (lf 53302923) (lf 213313) (lf 8598066337709098) (lf 53302923)) (node (lf 23801976485) (lf 7894512839983120) (lf 23801976485) (lf 23801976485)) (node (lf 5840189336935760900) (lf 23386452014) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 28625477) (lf 6626774849970184) (lf 28625477) (lf 28625477))) (node (node (lf 27963499150) (lf 219513) (lf 8316593774820412) (lf 27963499150)) (node (lf 8737020457) (lf 12527378394136) (lf 8737020457) (lf 8737020457)) (node (lf 5984586550283113484) (lf 7895482428857416) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 12814616116631596) (lf 13080339177484) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 15281266961550) (lf 45172268) (lf 15281266961550) (lf 15281266961550)) (node (lf 25684176535) (lf 8949358694788126) (lf 25684176535) (lf 25684176535)) (node (lf 108227) (lf 14522662278152) (lf 108227) (lf 108227)) (node (lf 6777925770114281528) (lf 8601223675566094) (lf 6777925770114281528) (lf 6777925770114281528)))) (node (node (node (lf 43330181) (lf 197903) (lf 9023164218658852) (lf 43330181)) (node (lf 23800924809) (lf 6414020422152208) (lf 23800924809) (lf 23800924809)) (node (lf 34276212399) (lf 7190141956287532) (lf 34276212399) (lf 34276212399)) (node (lf 115421) (lf 17622165946428) (lf 115421) (lf 115421))) (node (node (lf 4866635141830415366) (lf 218445) (lf 8316179847344176) (lf 4866635141830415366)) (node (lf 8468586027) (lf 27686640656) (lf 8468586027) (lf 8468586027)) (node (lf 54365831) (lf 27696602166) (lf 54365831) (lf 54365831)) (node (lf 118375) (lf 8316449356544008) (lf 118375) (lf 118375))) (node (node (lf 55913093) (lf 11221713563664) (lf 8601229849581628) (lf 55913093)) (node (lf 25950507665) (lf 8950594840072216) (lf 25950507665) (lf 25950507665)) (node (lf 6020685853485732934) (lf 17481623728200) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34288291535) (lf 15968178829324) (lf 34288291535) (lf 34288291535))) (node (node (lf 26147) (lf 14044993460278) (lf 26147) (lf 26147)) (node (lf 31748663) (lf 7895339352758302) (lf 31748663) (lf 31748663)) (node (lf 8599858840176788) (lf 28371355660) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 6849983639568037948) (lf 9019313780449300) (lf 6849983639568037948) (lf 6849983639568037948)))) (node (node (node (lf 52252295) (lf 208165) (lf 8316178505166886) (lf 52252295)) (node (lf 14373640747) (lf 7892176377756688) (lf 14373640747) (lf 14373640747)) (node (lf 17071673) (lf 27693980716) (lf 17071673) (lf 17071673)) (node (lf 15491736383696) (lf 17624990548084) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 27829026447) (lf 217431) (lf 6627330242932786) (lf 27829026447)) (node (lf 14914706983) (lf 6062590089247768) (lf 14914706983) (lf 14914706983)) (node (lf 27030030985) (lf 7261750335934528) (lf 27030030985) (lf 27030030985)) (node (lf 16267907625) (lf 12113699413004) (lf 16267907625) (lf 16267907625))) (node (node (lf 6564361) (lf 11841667356696) (lf 8601235755161704) (lf 6564361)) (node (lf 14968357) (lf 39907352) (lf 14968357) (lf 14968357)) (node (lf 8389164252630158) (lf 17482160601164) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 16271074901) (lf 17623895037964) (lf 16271074901) (lf 16271074901))) (node (node (lf 85543) (lf 26222850112) (lf 85543) (lf 85543)) (node (lf 25952604825) (lf 41482270) (lf 25952604825) (lf 25952604825)) (node (lf 114375) (lf 17622155460628) (lf 114375) (lf 114375)) (node (lf 34560925375) (lf 8601224480872468) (lf 34560925375) (lf 34560925375))))) (node (node (node (node (lf 69253) (lf 67501280) (lf 8597103459721252) (lf 69253)) (node (lf 14103629349) (lf 15421668114516) (lf 14103629349) (lf 14103629349)) (node (lf 16794286637) (lf 25813876776) (lf 16794286637) (lf 16794286637)) (node (lf 56994457) (lf 16246161070122) (lf 56994457) (lf 56994457))) (node (node (lf 5921439234722948) (lf 219445) (lf 9019316733239338) (lf 5921439234722948)) (node (lf 14645746219) (lf 23391656976) (lf 14645746219) (lf 14645746219)) (node (lf 17618139969712) (lf 7895341500241966) (lf 17618139969712) (lf 17618139969712)) (node (lf 120515) (lf 9018487536109576) (lf 120515) (lf 120515))) (node (node (lf 21242381) (lf 203117) (lf 8598068216757304) (lf 21242381)) (node (lf 32128196263) (lf 7893139524179992) (lf 32128196263) (lf 32128196263)) (node (lf 20748875) (lf 15418965147712) (lf 20748875) (lf 20748875)) (node (lf 65919723) (lf 12941557517324) (lf 65919723) (lf 65919723))) (node (node (lf 112788) (lf 51199006) (lf 112788) (lf 112788)) (node (lf 10844765591980052) (lf 6767377853209630) (lf 10844765591980052) (lf 10844765591980052)) (node (lf 30253882057) (lf 58783840) (lf 30253882057) (lf 30253882057)) (node (lf 66973367) (lf 8316175283941390) (lf 66973367) (lf 66973367)))) (node (node (node (lf 3412485) (lf 222127) (lf 8386821859342372) (lf 3412485)) (node (lf 14107824649) (lf 83580) (lf 14107824649) (lf 14107824649)) (node (lf 17062194719) (lf 15415743922216) (lf 17062194719) (lf 17062194719)) (node (lf 128723) (lf 14526162962482) (lf 128723) (lf 128723))) (node (node (lf 9432437527680004) (lf 222127) (lf 8319477576945706) (lf 9432437527680004)) (node (lf 31855040165) (lf 8950044010512400) (lf 31855040165) (lf 31855040165)) (node (lf 30791801541) (lf 13218599698486) (lf 30791801541) (lf 30791801541)) (node (lf 26511909) (lf 8597099701624840) (lf 26511909) (lf 26511909))) (node (node (lf 47000211) (lf 211325) (lf 8176268602279996) (lf 47000211)) (node (lf 10700453750265896) (lf 7472301445513240) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 31863445189) (lf 7895894745720904) (lf 31863445189) (lf 31863445189)) (node (lf 31871060140) (lf 17615841943564) (lf 31871060140) (lf 31871060140))) (node (node (lf 17055249) (lf 17480964701228) (lf 17055249) (lf 17055249)) (node (lf 25683650215) (lf 7894514719031326) (lf 25683650215) (lf 25683650215)) (node (lf 15725791765) (lf 14526151952392) (lf 15725791765) (lf 15725791765)) (node (lf 66975475) (lf 6485214337452052) (lf 66975475) (lf 66975475)))) (node (node (node (lf 69127) (lf 211225) (lf 9023576535522340) (lf 69127)) (node (lf 31317117577) (lf 7469551592681488) (lf 31317117577) (lf 31317117577)) (node (lf 66944695) (lf 8949360573836332) (lf 66944695) (lf 66944695)) (node (lf 49759) (lf 16246167885892) (lf 49759) (lf 49759))) (node (node (lf 23526186635) (lf 216399) (lf 8316454725253168) (lf 23526186635)) (node (lf 6589009423) (lf 14587888969744) (lf 6589009423) (lf 6589009423)) (node (lf 10890808901) (lf 14592989243446) (lf 10890808901) (lf 10890808901)) (node (lf 27577895) (lf 7331836686534664) (lf 27577895) (lf 27577895))) (node (node (lf 14430743) (lf 13422884311056) (lf 8598481338927166) (lf 14430743)) (node (lf 13217941772432) (lf 14039206893592) (lf 13217941772432) (lf 13217941772432)) (node (lf 6020685853350202382) (lf 28507678796) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 17486886587566) (lf 16243326221324) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 91811) (lf 47793718) (lf 91811) (lf 91811)) (node (lf 16255315497) (lf 8950870523287582) (lf 16255315497) (lf 16255315497)) (node (lf 61017) (lf 34415116300) (lf 61017) (lf 61017)) (node (lf 17347436095) (lf 8315763772384276) (lf 17347436095) (lf 17347436095)))) (node (node (node (lf 9804456457) (lf 204071) (lf 6909078489036838) (lf 9804456457)) (node (lf 10492233063875594) (lf 8947707548285968) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 17070641) (lf 14591646017580) (lf 17070641) (lf 17070641)) (node (lf 52837) (lf 12662652016648) (lf 52837) (lf 52837))) (node (node (lf 7259959083474570) (lf 213345) (lf 9019867562799154) (lf 7259959083474570)) (node (lf 23802500775) (lf 7469964983286808) (lf 23802500775) (lf 23802500775)) (node (lf 29180138181) (lf 13769696645184) (lf 29180138181) (lf 29180138181)) (node (lf 6489412817325690920) (lf 11702186289164) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 5047131659050690568) (lf 13426107645976) (lf 9023998784497774) (lf 5047131659050690568)) (node (lf 16016917) (lf 17475181277208) (lf 16016917) (lf 16016917)) (node (lf 13040393805) (lf 15420843147342) (lf 13040393805) (lf 13040393805)) (node (lf 31779413) (lf 6625951021549582) (lf 31779413) (lf 31779413))) (node (node (lf 5299825684777029154) (lf 17480969944128) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 13219017609368) (lf 17475986585630) (lf 13219017609368) (lf 13219017609368)) (node (lf 102039) (lf 14526159292452) (lf 102039) (lf 102039)) (node (lf 9024756340341950) (lf 6485353923890212) (lf 9024756340341950) (lf 9024756340341950))))) (node (node (node (node (lf 99973) (lf 34560655552) (lf 7330603494040612) (lf 99973)) (node (lf 7661178377) (lf 28505339988) (lf 7661178377) (lf 7661178377)) (node (lf 99005) (lf 7472853348814888) (lf 99005) (lf 99005)) (node (lf 48733) (lf 17622161227818) (lf 48733) (lf 48733))) (node (node (lf 7048439728771718) (lf 214327) (lf 8316179042037802) (lf 7048439728771718)) (node (lf 14642600485) (lf 6767925729979408) (lf 14642600485) (lf 14642600485)) (node (lf 101059) (lf 14591914453038) (lf 101059) (lf 101059)) (node (lf 100003) (lf 7329775102217224) (lf 100003) (lf 100003))) (node (node (lf 10884489737) (lf 207215) (lf 9020693001832504) (lf 10884489737)) (node (lf 8386960926004366) (lf 23393754136) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 54367883) (lf 25802371136) (lf 54367883) (lf 54367883)) (node (lf 62772939) (lf 12667215434764) (lf 62772939) (lf 62772939))) (node (node (lf 57768084) (lf 15415754145832) (lf 57768084) (lf 57768084)) (node (lf 8470160935) (lf 11978426833950) (lf 8470160935) (lf 8470160935)) (node (lf 15421268400328) (lf 17484844955744) (lf 15421268400328) (lf 15421268400328)) (node (lf 17345866345) (lf 8175712672446478) (lf 17345866345) (lf 17345866345)))) (node (node (node (lf 9705989) (lf 204041) (lf 9020278000614436) (lf 9705989)) (node (lf 31317118629) (lf 42793080) (lf 31317118629) (lf 31317118629)) (node (lf 50691767) (lf 22581145640) (lf 50691767) (lf 50691767)) (node (lf 25475669) (lf 17622163324978) (lf 25475669) (lf 25475669))) (node (node (lf 9434640309031940) (lf 206149) (lf 9023577340828714) (lf 9434640309031940)) (node (lf 31859235493) (lf 13763254194192) (lf 31859235493) (lf 31859235493)) (node (lf 8036632260609156) (lf 7472855227863094) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61196965) (lf 7331012052807688) (lf 61196965) (lf 61196965))) (node (node (lf 11415071251) (lf 219517) (lf 8177093236006972) (lf 11415071251)) (node (lf 25950510765) (lf 13214573166616) (lf 25950510765) (lf 25950510765)) (node (lf 8318658068976836) (lf 30117249096) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 31869474988) (lf 12943973445644) (lf 31869474988) (lf 31869474988))) (node (node (lf 25440785) (lf 14044991363118) (lf 25440785) (lf 25440785)) (node (lf 8668436978558118) (lf 7191377027829790) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 6128982939130169364) (lf 28358748172) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 128747) (lf 9018489146722324) (lf 128747) (lf 128747)))) (node (node (node (lf 37556871) (lf 210207) (lf 9018903879504934) (lf 37556871)) (node (lf 31321313929) (lf 10464720334864) (lf 31321313929) (lf 31321313929)) (node (lf 34275684015) (lf 7191378906877996) (lf 34275684015) (lf 34275684015)) (node (lf 115423) (lf 16246171031632) (lf 115423) (lf 115423))) (node (node (lf 27821153927) (lf 211285) (lf 9020279611227184) (lf 27821153927)) (node (lf 14911036943) (lf 8952243033784336) (lf 14911036943) (lf 14911036943)) (node (lf 14114132549) (lf 15417622970422) (lf 14114132549) (lf 14114132549)) (node (lf 61198023) (lf 8388192490790920) (lf 61198023) (lf 61198023))) (node (node (lf 40185479) (lf 14044983498768) (lf 8600956045414468) (lf 40185479)) (node (lf 14444051) (lf 28494047256) (lf 14444051) (lf 14444051)) (node (lf 28105870991) (lf 30118297676) (lf 28105870991) (lf 28105870991)) (node (lf 8953285932850350) (lf 17618526308364) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 23264053893) (lf 14044996081728) (lf 23264053893) (lf 23264053893)) (node (lf 31752761) (lf 14589766969374) (lf 31752761) (lf 31752761)) (node (lf 111315) (lf 14525079779342) (lf 111315) (lf 111315)) (node (lf 6886012574026480702) (lf 6908801195208724) (lf 6886012574026480702) (lf 6886012574026480702)))) (node (node (node (lf 4758337233296296964) (lf 199979) (lf 9020140830095398) (lf 4758337233296296964)) (node (lf 61692587) (lf 7892863572529168) (lf 61692587) (lf 61692587)) (node (lf 25954187953) (lf 45152300) (lf 25954187953) (lf 25954187953)) (node (lf 54851) (lf 17610473216008) (lf 54851) (lf 54851))) (node (node (lf 2285640201) (lf 220075) (lf 8599304362041394) (lf 2285640201)) (node (lf 25682075303) (lf 10878110940184) (lf 25682075303) (lf 25682075303)) (node (lf 29178038921) (lf 27430787136) (lf 29178038921) (lf 29178038921)) (node (lf 31332864681) (lf 16237689055244) (lf 31332864681) (lf 31332864681))) (node (node (lf 24870464137) (lf 15419375140888) (lf 24870464137) (lf 24870464137)) (node (lf 30696981) (lf 7048440515153950) (lf 30696981) (lf 30696981)) (node (lf 13040392777) (lf 27681419342) (lf 13040392777) (lf 13040392777)) (node (lf 64349396) (lf 6203875992292366) (lf 64349396) (lf 64349396))) (node (node (lf 24607806119) (lf 15420057501768) (lf 24607806119) (lf 24607806119)) (node (lf 49637035) (lf 6767379195386920) (lf 49637035) (lf 49637035)) (node (lf 25473621) (lf 14522670142502) (lf 25473621) (lf 25473621)) (node (lf 131713) (lf 8314941286140964) (lf 131713) (lf 131713))))) (node (node (node (node (lf 99975) (lf 199939) (lf 8175440747327524) (lf 99975)) (node (lf 6587435529) (lf 30107562080) (lf 6587435529) (lf 6587435529)) (node (lf 8740695599) (lf 27424495656) (lf 8740695599) (lf 8740695599)) (node (lf 63051) (lf 14526162438192) (lf 63051) (lf 63051))) (node (node (lf 11278859) (lf 197951) (lf 8175716430542890) (lf 11278859)) (node (lf 8199096845) (lf 12526303603728) (lf 8199096845) (lf 8199096845)) (node (lf 11428729413) (lf 15416549228590) (lf 11428729413) (lf 11428729413)) (node (lf 30724709) (lf 7330049980126216) (lf 30724709) (lf 30724709))) (node (node (lf 28097979017) (lf 211321) (lf 8601229312710712) (lf 28097979017)) (node (lf 8737021485) (lf 7471614250740760) (lf 8737021485) (lf 8737021485)) (node (lf 10891856397) (lf 27432884296) (lf 10891856397) (lf 10891856397)) (node (lf 121453) (lf 16790399767564) (lf 121453) (lf 121453))) (node (node (lf 5155429569463331854) (lf 26216560680) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 24878343847) (lf 7893827524258846) (lf 24878343847) (lf 24878343847)) (node (lf 15421267873936) (lf 28364553770) (lf 15421267873936) (lf 15421267873936)) (node (lf 6777925770117435480) (lf 8598062579612686) (lf 6777925770117435480) (lf 6777925770117435480)))) (node (node (node (lf 18106885) (lf 199949) (lf 8599302482993188) (lf 18106885)) (node (lf 24874667657) (lf 5569595485728784) (lf 24874667657) (lf 24874667657)) (node (lf 25954184879) (lf 7893279647489068) (lf 25954184879) (lf 25954184879)) (node (lf 32815701) (lf 16792278836792) (lf 32815701) (lf 32815701))) (node (node (lf 10611335695) (lf 214345) (lf 9019454977500208) (lf 10611335695)) (node (lf 16243074880676) (lf 27418204176) (lf 16243074880676) (lf 16243074880676)) (node (lf 54366919) (lf 7895342573983798) (lf 54366919) (lf 54366919)) (node (lf 64342725) (lf 9019861925654536) (lf 64342725) (lf 64342725))) (node (node (lf 55913107) (lf 215423) (lf 8389848737566780) (lf 55913107)) (node (lf 25950510737) (lf 7895063669542936) (lf 25950510737) (lf 25950510737)) (node (lf 16247378252996) (lf 52490312) (lf 16247378252996) (lf 16247378252996)) (node (lf 12885122300288046) (lf 17616915689484) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 19804102078480) (lf 51207214) (lf 19804102078480) (lf 19804102078480)) (node (lf 94777) (lf 26885001246) (lf 94777) (lf 94777)) (node (lf 32939281045) (lf 28366102540) (lf 32939281045) (lf 32939281045)) (node (lf 16807942717) (lf 6274932737073172) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 39657095) (lf 198949) (lf 9019453635322918) (lf 39657095)) (node (lf 8175441434724488) (lf 6766276462525456) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 98881) (lf 8950597524426796) (lf 98881) (lf 98881)) (node (lf 115297) (lf 16799283079276) (lf 115297) (lf 115297))) (node (node (lf 23529856651) (lf 218453) (lf 8601228238968880) (lf 23529856651)) (node (lf 8468059663) (lf 19359920144) (lf 8468059663) (lf 8468059663)) (node (lf 5912387943877872708) (lf 34139077686) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62770855) (lf 9023160460562440) (lf 62770855) (lf 62770855))) (node (node (lf 48053911) (lf 26210269200) (lf 9023993147353156) (lf 48053911)) (node (lf 63794867) (lf 30104666136) (lf 63794867) (lf 63794867)) (node (lf 32132402831) (lf 53538892) (lf 32132402831) (lf 32132402831)) (node (lf 64349875) (lf 16798721298444) (lf 64349875) (lf 64349875))) (node (node (lf 15691170269858) (lf 15419385626688) (lf 15691170269858) (lf 15691170269858)) (node (lf 16257413657) (lf 15414400696350) (lf 16257413657) (lf 16257413657)) (node (lf 111255) (lf 14524544479252) (lf 111255) (lf 111255)) (node (lf 34560931567) (lf 8597925945964564) (lf 34560931567) (lf 34560931567)))) (node (node (node (lf 22722974343) (lf 210223) (lf 8177090283216934) (lf 22722974343)) (node (lf 6588487205) (lf 8948394743058448) (lf 6588487205) (lf 6588487205)) (node (lf 34544647857) (lf 24473267246) (lf 34544647857) (lf 34544647857)) (node (lf 124645) (lf 8594763239398408) (lf 124645) (lf 124645))) (node (node (lf 4464137) (lf 207203) (lf 9023990731434034) (lf 4464137)) (node (lf 32128197295) (lf 7189177199251480) (lf 32128197295) (lf 32128197295)) (node (lf 31327621769) (lf 27699223616) (lf 31327621769) (lf 31327621769)) (node (lf 16042568028328) (lf 11704333781004) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 12664958429320) (lf 21917399064) (lf 12664958429320) (lf 12664958429320)) (node (lf 14961173) (lf 11566109970462) (lf 14961173) (lf 14961173)) (node (lf 11828556983734288) (lf 15421649502292) (lf 11828556983734288) (lf 11828556983734288)) (node (lf 126583) (lf 9018900658279438) (lf 126583) (lf 126583))) (node (node (lf 8104935923207842) (lf 14595960645708) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 65889963) (lf 8948810281147432) (lf 65889963) (lf 65889963)) (node (lf 25473609) (lf 14523476500522) (lf 25473609) (lf 25473609)) (node (lf 17347441249) (lf 6626366291203108) (lf 17347441249) (lf 17347441249)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x754a35a163875e76563c30c58c652dee3c274f43f78c59d02157855a76183b213e825e023840e8e29d520e487fa1ff84e613a84ee76588c20fd8d263af805676c809e1be9d6e119849a74b9da61668d9e0f8865e264d0d249591010fde38a7549d8676588c276a83928b982c276c86fa3df9d6e11987c274b859a64442c30e4a2e6765825e0239b626d989920b089363198b7a3bd42c334c80560fd82c1905dce676a892e7678a76291936d0b0cd320158f220b08775264c3928b9825e023a38a7549b626d984661f087421d187ca74b82921668b764d98be634c899201563178c59d3e904e4123609db21c4a3ad904c26a1fb9d861c49db2903e37632583298e5dce68e29d5214ca3ad8c5e38a754a3168e1c50673963178e587268c5a3be76c870675b84ca8e284668d6a40e35e8d868e19daa7678a46739640f0e483ca009805a02586c67399d9e346a39e28d8a4639a9da98efc3923608ebe0f280261b16317132840e8e284fa0eca40e75b84661269d2e8d69da6367a3be76a8e1234e84d643a903a481921a375a3163b6a4098efc56e76187129026397132840e8e29d528e5a40e8ef9d6d903c3b21c1a40b76ca4073af8ee98e5e3c675b86f61c19d868e59db18f1c4ca8f0c40e8e29d528efc4661269d2e8d69da636783de435904243ba3bb739a3a304f85061346397103a38a75483923608ebe0f2802e01680967399d9e1f9813e1419d9616384d243a90ee40e904244090d68e59d2e1199d6e232865d8e5c3de3638da28e58d3276b8a463869da98e2c3928f0a3ba75ba3c674086d28e886f61c1a3be7589d3e7619db210384621248ebe0e28d8274b9da60f28d9e00986c673987e61c99d9644583de8e2a403435925a43b63eb1188392177a4020f08cf633ea3e9900c01e008840234284f58efe3c28ec9d9e0e483be8ef83b98e2c13e1388e0a3848e5e76a511716ca38a74f504b41291158e2c58617385ca8e263ff0e483c98fec92e0258d8625a63f724b8096361896d8fcc39235b83bd8fbd25643a63c78f08392023a3c676a8d7a0f263c7739a3c20e4a3c68e89d3d8fac4028f8c03213d63c71488e3e023a3c28ee9d6e0e483ca35b8d863609da67679db22918f3629d98c52a0cbbe1dd4a772a08c4e29d63c30e48566158854e76a9d867399d3e8f1a3c2767892e36183c6122849275ba3e2740a3ee8fc896e8f9a3e98fccb7e1be9db18fac92e8fa89718fbc25e1b29d618fac0563268a2a29e63e700d89860a48c2a28463e375b86f676163df488a3db47590858f5cc1a8f4cc962e263cf420a3cb48e91698f0dce601c856676a8a461539d3e04f84fa8f0903a8e563c376a9ce604f8e120e2a3c18f1c13e384838a13e805a0259d9e291816e41e903a8f0d0ea13763bb12283928ec9d9e8ee83be8efc08e7409ce60168026008892a0e48cfa33f8d3635b8d7a3609da676a9db22918b5e253916245a903a41190d247c90828ef9d3e04f852205b63bf13d858617a85e61779dae73e9d2e3838d9202a838633c83ea3ad87261b19d618eec48a8edc3920ee63b30e4809636183c18ead21e8e9d23a43163a38e99d028ea9d6e12283be3609db21bb87128e863af1fb9d858eac6f61b4a3a18e9c08e0ee83ca1228d8275b9db21be86d68e8dd861fb9d618e7c13e8e5a39b40e90ea134639741e816d8e4d04647e8cf18e3e35a16785a28e2dcfa76b814638c84f58e1cd3635e9daa38484d68e0ce4e43a9256486637f739863a73e824a07d950939bcc863058ccd399ce6633e8e6d42bc38a02a85b60f841e349d90ad077c1de00c81e18ded7ca56c817e6b863773af8ef18dcdd16761870a740559b5668ee256f4f733cb8f718dbc0a636783e18dac39e015825e0c74f733dc9b318d9c14e31963632ec8bae8d7c14a3195153491924a4544e07381977d460d236460635b74b9d521629d3d8d5ccae3088b2a33363530698341381d6fa37397c9380ce0633d8e018d3ccae2d28c162f9634b10a841274663470a4831d8c8ccb28c849eb1839c41272c9ea2728be5710ce323a85c3f7109c3e2f94e3738d84f53dbcf6e3da8d31285cd9e0f94a0b2858bb6282634324b8b7e35f89718cfc39236183c98cece2e38a8c658cdcc2a0c2633330a830d8cbd1de379d26646c4de33798cde378632b0e4839612f51a332d8be63ee8c65416d05a468632732c897e2888b062b1632325f8acd8c7cf663f8631b32b8b1e3228cc93aadd2275284327554ea73aa8d0a3a9431313d8e3638e8c650bfc3122ef82fd8c5ce123924e7f3648e1639f63130ad834d8c3c622102630b3598df18c1c11a283630330487a23d162fb0c0830604387d15d9d7668be97be0d795a58bec3660dd94d55d9d76668683625554c2f30b9766686835a59a4c2f8be97be0d596c12e5cb462e58c2e2da62ff8bf87aa1e299598bfd66a1e096498bec3720d995e98bdcc723278af63018cc58bccd2233ea2ef02383c98bac38a17084d58b9c25e1b162e30e083a9) (ReplayFast.packedGroup 6 0xe39d620e2a39674f401300483b60de9db1002e38a754839200283ae13e8abe0ef43af00283920eb8d7a0ef83c615b808e7619d021c486de76c86139019d610ebc00a0049db20ed837a74f83ae76a8d4a0fd9d9e739813e291a38213743f70e4809636183c50eecd4a24a8072291894e3b88e510edddaa8ec8e4276743af0049db276aa38a75483923828e0e3849dae74f837a8ec83ba767802213d9ce629d861a291a37d0deddaa8e29d520e4855a7619ce61be86e21c49d6e7589d0202383c633f8d6e361a2e67699d9e29d873e1ce84e62919d2e0de9d95004ddaa8e29d520e48d820ef83c6009802e01680960239ce67678a767408a460048e0a3838e1276b9d3e1569d861bd86de75b9d623af86c634c87fa139873e3699d9674b9da60dec42a16697f1095cda637d401376a8d4e291892a3608e4e4879222411905245a90862538b5a05b813e74f855a76186de8dd9d61002e38a754840e0fd9d621d3800a75b86ca1b486d644e8a0a7619d0276c9d3e13e83ae15ba41a7399daa43a90ee384903a410910248690d61d7865e39387823378d3a0f79da611b9d2d002c74e0fd9d62103a38a75484661269d2e7698d9e00282560ec83ae0ed855a1579d8676a86de1b88d3a7409db2184837a004892a33b83e276790d28d0903a28d921a393461333a86b20f790d240e9102486865e2068e490dee38a754849a7699d861199d2e367840e0de83de434903a1ad437b8e29d521269da676a8d3a761846674b8d9e10387261cb9d961ad903a43491f233c8e0a3839dae0de83e202a9cf90dec49a8e2814618483791add10290843b7002849a769846674b8d9e1d383f6758840e74f8b7a90686b243b904243583e200483b676a8d3a36d43b71199d2e1269da6367840e1d3825674fa41a43b904243583e2004800e00090f241191fa43a903a41e83f67588b7a1ac83ae0ec800a8e29d5215b9d8673986de1b89d0276c83b6767a34228d816d0edd07a3508cf238283b608681650edca363964257002849a769846674b8d9e1d383f6758840e8e29d52437805a02583b60239ce67679d0224a8d421b786ee7619db20959d3e8f1a3a28e786b243c8a36291904676a91fa33c8e0a39a42570959d9e350892a367904a3898e6a1fa8a36765872e0f790d2435903a4109162444894e1ad8b5a3ac8ef1412d04a76750df00290dd436d04643650df0e483ca3619d9e35e904b76a8e437398a7629198c136de41e38490fa33c9056480400b8e29d52002a38674f400b13e849a769846674b8d9e1d383f6758840e8e29d520e4800a76b8db60f28d3635e8d863609daa7679db214d8e0e24a8eb67618cf21fa91f676590421cb90d60f74db71269da61199d2e367874e0fd9d62103a38a75483b60239ce674085321bb82567619db21fa9d961cb8eea0f78eb2437904a1ad400b36d84fa1199d2e1d383f6758840e0e48e3213d861a1859cfa76580aa1cb83da43490d640e9042458920640f911247d800a0f2805a025808e7399d9e740813a24a8256006400b1269da61199d2e36783f6758840e34d8d7a3618d8276a9d9e76c892a3ad8dd633c86b63b78e42002894d36dc4fa8e29d520e480220f28abf7398d7a14e9da91d3c3f6758a38a7548392161874e13e8a0a75b84668e39d2d282c3921b486d67408abe76c474f0fd9d628e283921d39d3e8d6846611b9d6e76986ca1b486d67619d0276c808e36083ca15b9ce676a813e34e8e1213790ea40e921a393875f28d8a468d09d9d1d3c5868e29d520e4875e765913a75b84661269d2e168859e76b9cfa38c814613d87ea0ec9d861b786e27409db21d3855e0dedce6761840e7549b626d98a0a2378379282c87a21d82523a781d23438db602f8a0a3bc437b76a9d86754837a76d8f7a689437b3f387d622e82ca0cc821a199837a44290bb48a90b944ec3921b286d21b59d867409db21568abf0238d820f2474f360875e765a38a7549b626d987ea76186ca1b79d6e7408466126874e1d49d2e168859e76b9cfa3be8a0b2dd8b7e2f98a0a232c9320318abe36e89951d7c5868e29d520e485aa16685a676b9d2e73e8e32119814675b84f61b2855a76143f78e29d520e4a316740808e0fda2f20f28cfe35e8d828b99daa76c88ca90a913a161875e13d87fa0519d961699cf990ac50a14da3af8eb9d3d44ec40e1979102441903a41090ea44ea41e74f87ee7618f7e209641f38484d5232e316740839202383f60f28cfe8b987263609db28e29d529079d861fb87e674f9d968f188ca75b641f1be88c275b873a76543f78c59d02103a38a754839213e83f674fa41e75b84661268b7a74ba35a76987269068d9e8b990ea43b90f23ac8ebe40e90424119db244090d647e8d3e0f8801233c8e1276a856e761a423237865d907e3167408392907a2e63af9db21bea421909ce1e3888c65907c3f674fa38a1d7a41a43a903a440a41e908c832761641f13e840e8e29d52235865d906e38a8ee9d511d7dd3e)) (q (ReplayFast.packedGroup 6 0x17984f5486c8c2005921a15a9d8636dc39e0029d161c38db61b1637f07a815d8d6cd6239663170b090bd442d10a739505f0029d16351838241762ef0029d160e086a61a7840e129858676984d235190f28e983a98bacc4e0c957f30e78cfe1b1505f0ea905e5fc521b230839e1b18cfe3468e69230c00a745921a2309d861fb9d3e1449ce5486c00a097a3720029d160979d0201d86c200d80160e7838243787ee1f9890274f9d96486871676c922a76aa41e758d0f248e90c60ea840e1f457f31079d2d48acd723ba521b16185b274b84720fe520f1c39db147ecd663ba510b04f815d3acc4a637f4a170029d160e09b626d9897225b8a362729da61078a16003816e73948c30029d1614f9ce5135c5b213584d2339800e0fa461323d85fa1a843df2618055098c92a2d78949005dd520029d16005841274b840e1cf839e1109da636c840603280ce00d9b626d986c633f8ec22f987da30a8dfd005dd520e7800a74583820f7873e44285860989d3e13f88c2483840612090de769921a3ac91fa42f925643a91f218480160509dae1889cf947ec00a745838247e521b0029d1613f85860e783828b9921a7409dae01d86220ea9cfa42f81428e6520f0029d163438dbe36c9dae7698d4648648c3030920e73e8ebe2309db1098dd520f7910a161800a74586061fb9d967618526098475f35884821d7510b1cf839e0029d16442920e0fe840a1208dbe7699dae351921a74f87ee1fe9d86765852616a8261486c39e0029d160e084fe1658e1613590f248e90c60ea80768b99d01483c73e480c39e00d86c5442c73e0e78d0e3af840a76c80c273e88c274f87ee41748c30029d16356838216484fe05084d243c923a43191f9005ce1636480150efce168ba426309888c243083be19743df7549d2e0f7a35a16687fa76543df754800a74583820f7925642f910a43791fb41083a9098c00a745838220585261c39db23af826276a8d520eaa37201f9d9e35f8b7e3bc42630e78ebe098800a74583826d89b6635c913a0eaa3723578d468b99d9e769874624b80922df89ca25b513b0029d16410c06e73943df74b9d520f79041444c13a07d815d0f7d13e43a90d20029d160e087260f7873a0f68d8e3398da2765800e02a9dae73e910a1369d3e38c861a1fb9d86230886a3e68e9d442c00a745852a739504374b9d520e7800a74590421b18ebe76c910a0029d160e090aa74f87ee1c39d8542ad0ea43484d61348ce600383e1410d0ea754825e42a800a7459042442c52613fa3ad410c00a7458382135904142ac00a745825e43a90d274b9d520e08ce60f8800e184904374f87ee8dc46130e084fe13443df0029d160e087261cf9d2e10483dd004c13e0029d160e0801213442631d082621b140130049d2e43b9042435921a45890be132800a745806e7659b626d9861276a857615f8e12354a2e210384161079d6e76989021cb9db21ba87160ee9d627409d9e3c5cd6a1f487e21d087460bd89ca2f98dae37f472f74b800a74590be01b8d528b8841e769841675b840e35987d21f882b21cb9d621de86e63c88f16740910a3bc8b7e767472f359a405184c00a745838242a9db235c91128b88cde0f7872e184511335c800a7459b626d9840e10484161079d5275b9da615a9d868dc8df638086da3438d1636b8daa758a2e63bc8742440cc1a2f950ab0029d16356870e8b89d86104856a754401342f800a745806e0049da636c90aa75890de8b8840e4409d9e4429daa4449db21c0870e75b9d861cf882a1f45113358a405442c92a0029d1642f806e8b8840e48691623848a460ee894676c899a3598df9440cd6a36c83960029d166d89b664409db21c0871675b9d021cf84068b980ca3b089ca37e510335aa405437c00a7458d36356a40942ac0127698db2458800a74586ce1b986ea75b9d0276c84823598dfe26690aa7678b7e3be50ab0029d1601b892a357894a2d68ef9004d21a42f800a745806e351a2e210384421129d5275b905e15a890276a8e12393801228d9d9e42a9d621cf87d142ac00a74586e61ba9d0276c907f024a341417c3960029d16761a3721b6870e7589db21cf90573afa2e5005c4da0058cf1414d23a483504b496907d411d27648f503f43c90da42b503b2218e9d40dcd1a3a74e4b40d8019390c60a03084f63428409382d03e0064db73af9db133bcd7a3974ceb22f87d52dec92a3558b5e2534a6b0e4a2ed297ca6a2978c652afd05e42a43c70e48d6e0f14a0b35e88d70e483c51d7cdb237d474f0318be51adc92e25c4013384838a04f8a4600443cb03084010efd25a44143b736083af0e483bd004e382136400b00480090ded05648942c349590d1004e38a75483860e2838e74b9d3e75880121199d6e0de83b21569d861bd86fa2359d0276c8ebe13a84ee13987fa1ff82c10dec38674b80121199d6e0e39d620e29d3e0e4a412740808e0f28d8276c87ee1be9d85004c38a74f83920de801235e855e0ef437b) (ReplayFast.packedGroup 6 0x397458f35c8e5d0efcd0e3ba43bb3468ee9004c7261f4400b0049d6e0029d160ef83ba74f43bf219886a76583be754858e1fc83be754800a74584fe0049d6e10e83821bf87027409db244e88260ea90be49590ea8ee48270029d166d89b6641043bf0049d6e0029d160ef86f223043bf36d801275b800a74583be1bc882e76143bf2099d960ef801275b88ce5f887b662a482776583be0049d6e0e7800a74583826d89b661038f1674f882674b911642a925642f86fe1c086f27409db2761913a1fc83aa410cd5e3549d9e76a8092297a341209c40e0049d6e0e7800a745847a41083ee1bf87022099d01410c00a7459da63518f1674f83be0e0913a0ea90c648e90821a781ea4424f170049d6e0029d160eec7ee0ee4e5336f8e328f884092dccd6236c847a37d4a1738585c605084d925cc5f236c847a0f248c31f99d8521ac7e6219c01275b800a0ee9d15209d05676c474f05085b613643bf0049d6e0029d160ef9daa15a83b90efc00a0ef8e3e20c857d1d0cc862e243bf0049d6e0029d1615483bb1bc9d85005c0ce10040136d9801623087421ce873e1ae9d9674b83ba1d387c60d189720ef866e1a2801216c85ca74f9cfa13a81d200787fd004c0161d383be1a2866e25c8db66d988c21ce87420d1890e76d87c622f83ba761873e74b9d961ae87260049d3e15584ea76a8f7a20991361ff9256007913e07488660ce9cf91ffc292135cc960c94013765800a745838213592560049ce50efcdb66d988c21ce8742005874e0d1890e76d87c622f83ba761873e74b9d961c9839e44587fe74f8a160ef90ee4969142219886a0ce8f9e73e860276b4a17583970a0d6987e3238cd51ffc39e230873e74b873a765911636d9b661d080161d383462439db61d187fe3f78b720ce9cfa17989ca6228e322854b735c2971a17a8a173e79dad272c1468e049730ee89711d3c3ba1d38973002a3711d3c8c21cf9d2e1ce9d961c980160029d160e0874e25c84fa1559d3e73985b2135925600449731d383ba761800a7459b626d9897276789ca74f850e6d99b6200583ba1d3897276789ca74f88c21cf9d2e1ce9d961c9800a7458382135925642f913a4179da61298f15272cd761ff8e262978e6925cc74e0ee9d86230873e74b873a76586be1c9800a745838224e8d5e01f897274f850e27290be49584d743490ea13549cb761800a74583820ea905e1c3840e7699db235889c90efc00a745850e0e083be1349dae050860273e49730e788c21cf9d2e1ce83ba1c9801636d9d964459d8625c9876206988525cc00a745807e357838217a85e676b9cfa36880aa0fa90d249590be0ea840e09186a51d3c3ba76188c21cf9d2e1ce9d961ae87461d08726005839e0029d160e09daa354854241090be431925648e90d243a921e42084d67399d3e1d3911625c9d9e29d8a4661e98a217a881a76b8e0e3944973445800a7459ce601b9d8676a85421c9892e0248972285829213c81461f282461a44973761800a4219d151d3c00a745839e23087421ce86ba1cf9d2e0ee9daa41090be49590d2739806e0e08726761854243a9d961359d3e43291d645b8d521d19b626d984ea43785ca73e89722d6872e767892e0248b721d3805525cc00a745838223087260ee9d86150904242f925643a873e74b873a76590d21359d3e13984ea0e780161ae9ce6431923a420920e28d8a46767892e0248972259805635aa3e5483c00a745806e0e0816e05c800e07a920e0f9840e1a8520f3679da645ac4a61a850df0029d160e088c21c983ba7619daa150904242f925643a873e74b873a76590d21359d3e13984ea0e787421ae9ce601b90ca475916e431923a420921e354874690590de2859d9e29d8a46640816e206800e3948ce60fa4a170029d160e08092015809e28583ea35a8d9e76950df0029d1601b9daa3549d862d6872e76790872df920d410c00a74590420ee9d860029d161508d5223086be0e09b626d983aa417870e1039da676c8d663c589cb3bc8df63808b7636b8a051cbc92a291894d0eec8c21cf9d2e1ce9d961d18742005839e43787ee74f85b236d921a76a9ce60029d160e09d9674b85b290790fa451922643d91d642190f248e916a43190ea4958e122409b626d9806e04f80120ea872e1079db276987160ee9d02767a2ee24b80922728d6a07a896a28d8165486c9020029d160e0856a739806e8e184d243d91d6421a37e8bb4db78e39ce5230c00a745921a76a88c215085168eb48c34869daa0029d16230a39e76c8d5a0058382739806e36d9d861fb890274f8e1204f9d621374db72308db5486e39a486639f0e78ebe1b1639b230a38b0e78ec61b1521b23080160e7800a7459b626d9921a28d8a5e7679ce6357807e8e1a38e8e26397475916d8e3c00a745851214fa3ad8e2c39e0029d160e0816e420907a48e925643190ea0ea840e36d86c67618d0e1fb87e674f9d96134858616c83fe74b638704d813e04e9d3e73e8556389a383))) (q (q (ReplayFast.packedGroup 6 0x47d634b35a89698c3c3ee1dd4f3f8c38f3d8cfc0968cf630f2e889bd49dca1e2a352670248969496c3ee1da525728a8055492d0ca8f68171491c0820228b8548ecc769165237007a3e50c4c39a0c452333c3a431485c71292051ff193a4350eacd5e0ea4e430e68e411d3c3861d3472f353872d394c39a39451ef109a349457c4368db43db0e183d93eac3968c343e30e183e10fac3860fa44db0e284d9134c38a13444df0e284dd138c38a138494724a8945252c92a252494324a8941253c92a2534b6f2d18b6d2a4cca22a44b6b2d18b692d8cb462d84cc73278cc5329cca63ea433f32a833d3ebcca63eb4fa73298fa53edcca63ed4a9f3288a9d2a6cca22a64a8f3288a8d2a5cca22a551234579121474d1ee474506b48e9069473d25a4734e0b4968e09459d25a45950c349690c1462d23646251cb49291c947cd24a4915187499918543fd27643f51474519231475d1464855173451917146ad1d646a509b475909941cd1d641c4cf34958cf1392d256392508f495908d33cd1f233c51f747f8cf1473d1f633c4bab4738ba9472d1ca2ea51d34748ba992ecd9e0f9c3860f94fb33298fb18c0cf068c05cfb32b9cf9915cc2a91550572d290552dec07a2de4a170e28a15272c39a27243cb0e583c961dccba61d49eb36f89e938dc39a38d631f32da31d258c92e258496f24b896d099cb5609943c30e483c1101c396101440b0e58409335ccae3354ccf32b8ccd332ccae33244030e584010ffc3960ff43fb0e583f92e4cb4a2e44b872d28b852e3cb4a2e34a3324d8a31259c92e259496b24b89692b1ccb22b14cdb32b8cd9265c93226544f70e684f52b2ccb22b24ac332c8ac12b3ccb22b34ad332c8ad13faccb63fa4fdb32d8fd93f8ccb63f846c70e786c58b9c39e8b9434332e83413f7ccb63f74fe732d8fe591bcc2291b6417226a41525cc39625c63eb153a3e98c6cc228c6631332ea31192dc05645e82a60c04cd33238cae3088cd192cc26a0c7434f32e834d92bc83a90a49832608be592ac26a929cc9a0c764a300d8291927c1b2228834b32e8349926ddb23d1434732d8345925cd0e37d649331d8f5a3c0a4590d1c2be22c8345923cc960a3831d922cbe20c1648732c897e2f964831c1871680e57e332e97e191fc93a281647b38f8a7591bccae91b518f49b91ee463647746f926d91ccd6e37e51b344f89bd428d1b22e9926642882dd069e3ba3d2419b06681a6015646f3228b1e333645b300900a916646b1e78f063d164671db8f89918ccae4088cd1917cc8a2c28a6d916d2623e2515345488e542ad0aa239517f492917d915c2aa044830149cd27632992723ea588b32e897e2c59889914c79e3c18f4d2d9cb462d9504f32b8cd1006c01a475904d36dccb636d644f1179d1d912c2fe911c3020ac87d1910ca0690fcbde0c051bf47b91bd90eccae3098cd1464d2764646437195950d5c2c39a5c264332168735255c95629d505f22a8cb6417642f32e905d90accba0d1642382d845e3aa47370f48735498cf461dbc76e498641f45b914d906e3ba3d1641732e82be0d364132888c65902c86a3d1476f49992411dac76a2f8876d901c2860ac8c1e0c163e331488058f5cb463b58b6944dccba44d4db72278db58f4cab207763c7044a3318eecde649063af04180fa01563a33b78f458e6ccba0d09876066823645e83018e3cf0244263872d2a3d58e0cb4624f8b618dfcf5a48363732d18bf631f8b698d4d0461cc512749d91258d0cc8e32e82aa309834633488f20c962ef3b68f89486cc964864e873a19dad76dcf46411d0464495db3583923d471d2764718ba976bcf123c68d3176accb664088922f88fdd767cb4a8f4515b4579159765c81609a8321761d282467d2364675d6f3b68f45758ccba22a8345754c86e74fc82e2445d2f2d48c65745cdb237e5d0332e9d012f4cbd22f89d0321d83451d0cb4a1d05cfb3228b263335ce71c3a0356d9c73244bd24a44b50ab42a9271640ccb6224834562acf623d78d31628ccb63d988aa3fa588b06d8ac52e2cb4a2e258873268b0e2888a7161fcd623974b832d28b8147ad1ee47a4827386882504cc9862f9412f04b801e04c587b3698d6237e51173a18e9234c488332e888244558770aea3515f8c19a0d051334579131429c81a42950eb43a91b15c2ce2613d560f49d9271489cca63c388463ea521f32e834620182b60af86c5486c2860c8520f3298f0e2178fa946dcf0e211910945ec28209e805545bd266498514346d8f8a492926944fd1b2499917944ed24a46d513722691170af8345442cca63d68ffa4298faa43bd26243ad26649e50df46c926642850d30aa8305431d1ea47b924d42ad27645250a73fe90873d68f89417c2aa0d14e6f32b8e6d0eac07e0ea50573068c962e1504303a90d24959061371cdc63708be53c5ce323a74db73d98f1e3f748c334f8f2e37540170e587d21d68be6371801521ad24e47b90a5219cd6237d48273588e611fcc4fa) (ReplayFast.packedGroup 6 0x2fd8c0a59e5dab4069daa4138bbe640665f99895b976acc5276a6503940a65d998cff256d665f2248fdd996cc222ca8cd9069cbf60698b69995cb26335665325e91d1993d20e323a64b20b8321294cc7a24f8a51991cf06976511f2da911e1c666438e99081928ce463e359c73c18f0267142c70b1a642928a11214f9e29990c4fe14a852678c64a3143851279242c70b1a012780851a7fd42c70b19dfe14c9ffd5aac4fe14b85268505253143851686742c71418502782425b09682c544cc01e928509f0238f4b360a3fd2e5c022010829126acc025aa49a32d189a246b91c237991c62af92420b789aa3d24b6f44c8dad269c0921ad49a32d18b962db89a60b7909e2af91c649489a1269c9a626d91c648f8f495aacbf630496a936bcc7a2da49d327d89d22f94dab36b8daa2f9663f31b8b6998ecd823bc661f5afa61e5ee66375b5835a5f466335c5835a589662f3ffa611989cb0629c65ef14385268475ce797ba626739a1e9989c6e21baa06597be0a297ba29949cd272331513344c91c1987c352568661b3c08f06551661331ba51197de61e984650709782917d5e1ca0829f55668cbf65edcede31ea5115aedcca3df9cd12d9c93e2d9549b91d9085483d49a97d87ce20b826a1f0877e0c98c5231a8c8e483a3e2202a2e60978d1a0a480225ae868219d84f55aec77e1f087ce09aa5f6526882e0c98c6a323920e98c891d483c83a21d920e5ae97b66c996c266a9b2a5ef8ee22fe99a15edcbee5ed96da5b7964a57a8ee2668e5068df57b72fb835a5f697465f58f5a3c391f643a8ca55aed6b26be835a5eb520f98699a24838c025ae520f5aa9b026bf99925e98f5a3b6920d5aed6ba5ad835a5ec56bb5ed835a5aea5d292657b75eda6233b6a49b3d6a49a32959a33c08f06668661b2fda62298ba61a3c08f06989835a5d3662f2fda62d988cbf6988663320b8326323949a4076623985a62198be62e3c1a62198bcbf66718ede3c0a51198acf46431d0c633166273c08f0659466233b7a511985cf023c199b1526e5f61f3882e09a87c21df887a3d9a59a202a2e60978ec233f8d1a0a48fde3fa8022020808e243901a0c98c6a3268e5a16084f63a5861a090834a526a616987e61e57a83625b0661f0db83525ef66179858c120db83525cf97a65f08f06986ceda94466175af949f0d895e5526e612568a616300949e52594ae5268ade90c66170d694d1984d4aa535835a569660f3b0a2e5982cebe8b965f797d8fee1f3882e1f0891e1a08676982832538dc80638d8801982cc528f8880a8b9825e3468292980c02213d65f71f3887621ea5fa323a5f6980a6073fc900a6c8660398096de5f6835a6ca66033fd9b1997de5f697f96e25f7835a6cb65ff3ff9b1d134c14216484d197ec82e0c965f76c9a5f35b6835a5f565ef1b6a1fd97ac4e620265e73268325978c68216065df13b8d31976cbf6975ced631fa511447d1be447599f3b78eda66765d33b78eda5ad65cf3b78eda6c265cb2efa4296d9cf0e6d9927d971cc520c7505704687ca0aca331256c95a0a3905549cd27247665c33b58f4596fc0220484a4b2fc8a4996ec1460154e430518e4196dcab22ce65b338c860e13d4cef3898ced96bcaf62be98ad96ac93631965173b6a515268c9a23d265a724e8a71968cbe20d34def3c08f4537acdea37b8d31967ce1a34c659b3d98805965c6223a865938f38945963cc9a319658b22198aa3f7658745c90cd3a3cc264624e833a38e8234c658335d896995fc9962f9518b323904d294cb624628a51474d1d2493657b0a8a37e3c391ca49f657703189958c2cd660efa30995cca2a29f656f1e38f4595acf663fa656725f8ac1958c2b20c3655f30f8a4d956d1f245f8f3d955c1120bf65532ee8be20c0654f25e9275932cc6e2fb8aee24fa4c906bc1ae015654b326988628881c725b8d7629e41bf06f81c60154fab0308fa9914cdce914653f2bb893e33191de379a53d951c10e0bf65430aa97e261d917994fcee22d8653b3c3a48194dcd861ad65330aa834194bcc4a0c8652b2f8830d479d19e47965271f4830d948c93a8ee651f0aba4b58e6c2aa8e6651b3868e612f6cbda2b465171ee8f45944e41a2da650f3b1a2e5761ca8e7618fa5942cc8e0c9650749e8de62da65032f8a42993fc0920c751f731f827647d64fb3188a7d93dc0ae04864f322aa4ef3d98fdd04cc0be04c64eb2898d31939cc3e3e964e33d68f023e9520f4839db28c064df020812144fd13e2d852574958c6591fe47e2d84abb8ce8aba28c51cf25f8ac5375cdd64739209936c08a25964d7323a355934cf5a3e0632f8cb8b61933dd862a34a4b24f8b66292918b46291b98f9cc6e3b7a3e5932cb6637991de33151b331e893e46c8b65931cc8e0c764c30ad805592fcf02920cf5a329645b35f89698eee3ba2d84efb2888ac13bbcefa33f8eed90dcc8e333643331b900a3b5a3e7331a32e2da636f325831d099c2b609951f73b88b69006c01a)) (q (ReplayFast.packedGroup 6 0x5169462a1383523238ee650992f231f8bf63b5a43a309901a333946a2808b122c28df24fd940624fa2b28ab8b623918dce46b93524cd960e20da64e1a0a7b292f4a030cd8c8e4ae83524bca43a406946a3098cce3fb9462516a84e5098ed62fd8b463408d263b9a842347804a344803e32a8332075941a3a6817e7d39f5239d937e280940691b8df24fd9f4a25e8dce95e93364e886760fb887e18c4a034ae802e3408a363918b324d4866e7c5822673f89fe0469f4a4cd84422359ee50cde84224b8d263408caa9968fee4068a0229ba82e506945a50193f6518946a2b68a1e25e8f023208c0a3d69d8639d937ea138ee65098b463b5893e95e8b624e891ae21f91c60cda29da14cc163218b81a0bc93634789323448b1aa0b8ac529bc92e24d8c8a2c98a6da13c92e3498d023058c86a114a0324b89323448d023088b2a2808a060458df5996e6de995a65a3408d1237c8d263b9892e51694064fd9462509893e3b5a2ae8af8dce3ce9336993a229a12c15a29468473ba8b81a10cd023478e5e396a83f20da5e5a0ec92e24d8a7da0dc11aa0568333009426501a3e69328ad6a0193f5a0bc1ba3a78ac1a0ac6de88568277e49fb61b39f69a08ce9e2b4681f12383c1a06cf061e889a19ffe7fe4ac83524bb67ff0d683624a45d0751a8e764df51ef741a7fe47b9fea10f9d31a05c92e24c8c2a28368139a5a331a03c36250e680b1a289259fec3a29be85429c153fb3c7a7f94fad3fa2b78aee4fa53fb4fe8ae64f952cb30792c9a01c92e24c811230a8a0551de806405900651d68074f38ffe4f768037919e761429e2d9ffdd06755a016106a0b59fec2b22f952fb0d692f99fdc3624a967f31558e619fbc1a228b8ac59facbee3314b873218b85489cffa4896373229a4ed3e5c26a0a1a3725ea4f873e18c363e56433300a4319f9c14638ca74d9f8c362524594b65299363ff99414e0d3824e18d31687da1e5da835a59b67df6c69b323fd9b35457c39e0e6880d0e1c38645767db34284f59f5c37257367d370b85126e8561f0d5836658767cf1d2a7cb36c83fd732c54673267c735b849e02183c19eac4869ea67c303aa7bf41c90c99eecd0a39867b729198ad9ecc83a24467af36c84059eacdb29e9c0b610167a338484d96b9ce766b9679f36f83fd9e6c0c20fe67973838e4d39fca8a39f5cc30208125716c0b61005c5302d83f95aecdb21004f7b5ae8f7a3dd9cc170edc3a7168f76714580b07b80a203857079e5970621598099e5c86221696e99e4c99a2cb678f990815d9e2e3da0576773029a7719e1cdbe100678302983e59dfd0164039b2d9dece1613667773648dd99dccda20f8560337691d6439548352096f6572836e52d5483580835a0d89481580d6020d494ed9dbcdbe0f2676b1bd86fe8186767811a232110a191096c2e20966763051860a13d675f01c89468f381619d6c0668b86757389855627263ab354a7528ea8e4d9a9cd92351a6a69d465973868dbe2aca5959d4c06e8b8499302a89919d3c61a13d4993367859e19889920f84cdf3378ce6393674b45c9075162c13e16284d99d1c88a99a67433099cf93ebce763eb673f0d68366597673b30983059cdc67e24467339cc9a3e2b99a919cccade2bb9a519cbce1a396672b08d8b3d04ac0b20b8812992fcff292f4a532fc8a514a0cbfe2b98cc52e6cc76331428b4a0928646791ea2a38b9a331410730781060a283019c9c2868db6723792a012151a19d9c7c08a35a89f225a671b3898d7a1578e6198de6366c867170f4885a83155f71ed878e1ee95f59bac5ea13d52cb0a18b854a7d29e4cc836e4b25d2328f89ae68f5d07748844210a845a7415d239ba844e1079d219bae6ea7426713808853e797412b02081299c3c0421b1670b2b18ea19bee70a9be9e321459e099bec5229be670b7a4a05a144a1419c1e706146853e801670778e850e785670379b8f3a7a666ff18383fd9bec5467ff66f748387d99bcc6ea7f566ef8089e1a14ea0993d3d0c63d366eb10d9fd99b9c48e8ed5f937e4a6e680c87067d666e71c086fe7e85f938769f921c5a0259b8cd7a0eb4fab36f8fa99b7cc86305904d9b6cc7233166d73418d2a3ba66d3224819912ec3960e484b99b3c08e0258b859b2ccfa3a8410b04282519b1cc962e066c32b582519afcc9699266bb3af92299adceea35f8b859accc5220264cf3fc8f5a3d19db23e9432f325828e0cb4fb739d897a287a4ce3ed419b9a48199943c80a9438801066c19a0d266af76b8fe5067c19e06a805562acb220944e8762a8fde3a18fe1957cf82056a55d9aac82e24766a7376a6a347590cd9a7cc9a0c8669b21d891d9a5cbbe2f78a0d98bcf0298b66930ada4299a3cfee247668b2088e469a065879618945483d20e9a1c82e0c666833d1876e3e5667f37680ea99ed07248465033d9a50199dcab22cd66734648ade2a5ca1e2a5666f3188fe1930c2ba930666b06c8349995cc8a9955fc724f9fc5999cb1a3356663) (ReplayFast.packedGroup 6 0x245868a244831a1ff873e02380829eca74e47b491728d9712399a8f220883a68a3a05a3608ee91ccd5e627187a23c18c123208edaa1d97aa325a8f65c4a8f29b9471f2718c8246196be3048eda1ee8732669871e4079b223c0a622933926220e886239c88162089936639866e1398916200873e18a471f27196bea41882e1cc99a622187ba3b68296304a59a9a287c21aa9af661683aa09d91c237991222af92421c782de1138f419a2cc962d28f1e2218cb628d8f6695aa55e2028c668ce8a323a5a8f60c447331ee8eda0a58c123208f068c0923e20b9126583a37e6c88f6621e88061aa87322159936a37a68a63966e7208a68198dcaca2b4897e2cf51872718c02461835aa41a6e6407a63620b886e3c0891ea43867e988886258b66e728d882e0c68f1e2218cb63d9a59a95a880a1ae8e329b98b4a325a8f69578c660c48e9628c66e738c826a0a496ae020a4322b58246094868a9b9655f32d8f668d98809932ce463e1518730089c60d6a9065918f060a8a90a3b68f4620b923e493912658391ea8dfa6da98d8ad62bb8ade3d9887a5a096a6201897ea1a86aa58b88561cc517f45b91863208e4695749c76c797ce31c8c02a4996d2a4b87c60aca4066c2836256da3c66a08aee932893e331826a47882fe951917e035986637389c5a4bc82ea4b921a6c2692f66e878e3c199a2a4ac26a0c669270d69b1da48e3fa2e4691f2b5a47da46caee55a6917307a899a44cede2da690f1df87b6244868e581690b1ee878e5916907987835aa40c36252947c31f0868e75468ff2bb8af256868fb0a1a45a4918301a3dc8320c962ef206a2ed907c8e69078f850a3c27e0a38055a3ce87e5f368ef906a8eb1e39955a39c76e3e068e3806925284568df2298f6697a68db3b68ede68365eb20ca5e9a35e12e3cda165a34c9322d38be5a33d666a32d7620d4955112ecd063458df212e63bb2fda3b9a31c866a30cd629ee68bf5eaa8bb0d99af5a2dd7b20d99afda2cc5f617b8fe9916d2ca307a45aa26651f2efa51d026c49a2788099922cbba2f88f1e8be64472eb8bca0c1643f2eea489034c2ae034620330a8112911a555866cdf69a5618728b8151238cbb690f48df23788da238a1a5237e196237a219231c8c623688ce238a199231c8c686188de88048c723488c686068178929fba2d7a22d95ec11295ea81591fca122818d6a1ad637340ca3718e8cc2a0c0830604687d1564c3660dd94d944fd13e0d783765e9513f53283665644f532fda3a126fcc2a4b28286279830103dd13e26f40f32fd8ede5ed8f4609a92420c08de62f7a47d000c0f200080f53d0cf422e78f51442cf023208eda2069109a2ada82a2a99b9a2bcf061e59d973b59d952a5ca1e2a38a9625d833a7248be58eee3ba3d441074b2a89a041a459a2acf0690668a70ac810e1f2830d8c3c8ae3c782b21f2a30da28c2ae0408301a27c2860c7641b3028c7a24f8ede906689b0a19d9da25d77e0d79569a24c8a290a688f3c08852442688b2c591cda21cf1e3c486c5765cbf69a09d9697668833088b12333687f3919711a1ecc8224fa855a1dcc1209d97b5a1cd5ee0d794ada1bcbb6333686b06e8e962b368672c68cce2ef83412d9cc7a2d96863a18835e0d994a1a18d5e20dd947d8eac5468ea499310a8991933cf02933662f300a62d2aecc4e2ae63e7300a3e546ccbf246c67f3389a7f1162c506162685f0ad83419dac7069da650322aa501494c4fe4946667323a6659facc6e9fa52273d692259d3cda621966ff36fa6fd096c0b209666eb38ca6e99b9c1469d36663021a6e547dcc1299843ab2fe91f50e0c3820ea472f01c872d394c60e3944ec73b08d1a3438ea23b18fe9a16c2aa7404b873058b859cec7c60aca739329cf0232951032d29101a15ced6906e41a2d868472b9897a2a368433198abb0528ab9498cf024989085273c0ba2738995a0ec92e3498d02325a845a0be82e404900a4f3682f4f5901651c680b1a2883615e665b09382420458b2d4cfd33e99686fa1c3a0419ecc68a160665b883a28e1c0a059993e20e1b5a28d4cad32a4ce8d263478052012a64e19f84f620ba65a1b1880e9d9cc520c9665b4ca882e21b8919993d32a502c82e249533b20da8094cad32a20d868a244887a0c98c8e407532b340802e344803e8ff932a043868e12c9d5220b840a21c89114cacd0200ba3fe8ac8d1e39a892e4b28d263bda57a4ca935651c942a502933a0e98ee2391a0954cacd0200ba3fe8ac8d1e39a8d263bda45e4ca890a4cf9352518533f88fa0961bca28d4cacd023478e6a99397e64cf932a2088e4620ba28d993cd0200ba3fe1eda76595ecd123408df5917cede3b6942d8accd1e3408e5e7b962af50e945a8a7d00a51851433b891417d4cbee31f8ed640291434508b697d3e2668a38a467a553535018e464d45ee7326a839761c82e21ea59973fcd263408ef54b2cc964b24a6f45b9085280c92e24da45d0cdc336a10892e3498d1234092ba)))) (q (q (q (ReplayFast.packedGroup 6 0x4106a0f64d863e6396a0b3b58f89a81cf1a3fa6a0340c8fdda7fce4618fa41da7ec84a21098f9a7dd03236d69f33c7a371a7bcbbea0e69eba539a160d596bd0efccf60ef69e70d596c9a78e2161c2a045a77e9626c269db102898a36f8ad13c9cd123498f26a3469d73418d1637c69d33408d1237c4a2f24d8a2e45e682334489323478936a0869cf3418d1637d69cb3418d160e5839237c84b5a71cf06a70cbf694469bf0ac8775a6ec55639969b76fa9bce1b99c6d131c9e627884c694dc09694d69b325980920c669af33e8d0a37d69ab02388d5a69c9fe38069a3023a909a67c52a7a4699b20ba989902c98e2f962a3304a40a8a869970fe83fe0328dc5a64c90a0c662a330482960b7510326191017d2e2a20ce9f49a63c3920e685711afd01a21e86be413698b249891221e901da61c9262448886407634b278a349a60cf66319697f3618a698f5cbf68f5696b358a96a219697b3d98809a5dcaa63196973887833a7c8696f3898e59a5acd0a39669670238291a58ce46636695f39198f10eeccfa0ee695b323a95720d8325a54c17e2a4522ba4d9229a53c8be03ca94b323a5f9a51c0ae04769433b6a23d8cbcf068cb693f1598e65a4ecf1e3f94bb32ec8c65a4dccfe3468e59a4cc8be03c692f302a681a49cf1e971e5c63fa69232fd8c0a6974fb32878ade39d828a3ec690f2b7a6d9a42cd7a8ff41afa398f45068c1a206b690713a8809a3fce462088f85a3ccd8223566233c0a621a3bc3a61c86387325a386a48689b851a11e149a009a1acc9631967b31eea8759adcc96767e6b6767668b3738c7a24fa3b995bc87a24764d33c18c0295b64cf21ea31d915c8360c662f720da7b12a0cbba2a057b721e891945fced645f4f973b58e46934495b21ea4ed03cc0f2256a85a4f09a164f197b609a82869509a063e595515edcc0231ca42e5ed8cc647891f222699563c1878e3d49af79c99a055edcaee2bd99da9159551431e542915495b03c90c65999a1625699da44d99563008c722bb8cc647891f28c08eda689495b03c90c66858c0259993c64f097b66558f061e8836e554a876681895a0669a2620ea62222a9a295edd13603c50c722097b643196be66987a23c1a8766bd50c720ba2f69a2a4ce8bd882e3b684d63008c7243164cf8bd8882a0c99958cbcf0266f50c75ab9a628c08aee43162f73008c728bd8ede1c762f7220a32e3c1a2f65a0632f2d68c0231ca4ce3b599b95edd7b65afa32e6bddaf6a0ccc9697e632f220a32e66962f71e8a8755edd7b68bd8eda20ba68b1359b098bdcede5edc8825eda2f697e655b06d83418bdcc023138c965ab99968c0924e47aa6da8bd8ade565988a6b457b722097b65b499ba8cbc7a23c1a8755edcc02220a68609aa4322bd8adea42a61298b8f0666f953a66388924cec1b60d2417b0db953903cc17a03c9a2543fd0568804abf6768f06a3b40f32af817a6858c0231c976228d903243f80f265582b24ce99da2bb871e3319a0647892ca3258c1e0a1a45a24e9246956830a37387ca607533b36d9a2a4ce9a060a18362415a202554533b3c090fe30083624159552880981e09a87b698440f305e8abe43f9a1603c933943fced643f8c1e681533b3008c726768aee33191e247c873103ccabe05e8c2a03c90ff3b28ed6a269a0503ccabe30a8f0605e9a163008c721e38f4649391ea9b68ad62bd9552044a72603c9a052afc17a68597620d69665271d27667f46bf2eea4ed05ec9c632086be05e97ba3008abe17697421f182b290197aa3b5871e5df8c2a8f18306534826a3e5caf68f94abf4908de620b8eda3e58319176cf063008eda95b417b2af87c60aca4063bb8eda4ce817a8f19a6e1f0985a38087b60f3cdce88c417b4ce8abe1f1a4063b68eee28d95a205e901e89287b661690562cf9a6ea3fa2c905ed33a2af8c8220b87c63c782b222187760f3a4066bd8bf6244831a18e826a8f58f6646b8feaa2c90fe39c993605e85da13288094cecabe1f1a4063b68eee0ac8c8228d8c025ed901e89283628cb933a8f18e669a2a2d98cbcc028cb90569b9c7b653c57b73008abe1f1a4063b68eee20b87c63c782b222187769018c8228d89120c682823d98feaa2c8dbe5eda32e1a3868a399a3b64cfa68b391a6898cbc362565871e55a57b70ac90568cc81021004abf2af99a63c1878e20b921a6bd9187a4aa5d92afc82e3008c8228da32e0c6826a09e82860a0a8322af8eda9b68ad62bb8ade9b98f064618c2a044a47e2f7897e8cc9ad21df97b59b9e4ce663a6e69fbc97e9fb51873c18c024619a619b9ca364e7a4ce663a3ae30a897e91f668b636871e62e64cf665871e65d632f3008c820c6826a0a18abe9b68af654e95963c191871e397b52afceda47791e237991f28f599961cccf0695b471f2bb893e8cb8cc51afc9c61c795e65ee87325d08eda1ee86be5f48f02924a87620897aa5c48917325a8f51afc82e579836e5348eda3c78886966a56a1f086ba1af96fa) (ReplayFast.packedGroup 6 0x3058b262c28e2e0aca34ea4582864b283be273830138bc3560d794a5321c81a3b687ae3218e2d635da3e373983d38bceee3c783560d78cb60788f662278fea6358586212a21e724a2526688c2263e82b22f9a48636e8ea238b8c8e31959a3724858622f969630982b21f280162f9877a83c88ca1fb9f3e16da14d635ceee0d5835e07898d563ee4d652558d72278f1e3d98fea32d992255f96968c3a4d6323983e3809a3e3739f4a72ea841321c3560d781e23218c1655f96968d582b20414efb3228b0aa1b8ef9612cc92a2751bb2c28ccd30fcb2a39b495f257a85130ccc3e30ca2ed455cc76416cc0298a4f471298e010fbc3ee19e877a09480828da4daf32d8f1e0aca56a2aa8be5271d05a45541e30d98dad060c9c6078918236b8182a539a0536bc7ae0788c8e271a89e36b8f4606081e26c299969739a62320881a3c18c0a9a0a4caa774daf27181e236b91830a1a4c536bc1820788c8e8d58dad45fc6a2a3786a53d1ca360788c8e2718c260ac8f46a3e81820d7917ea29959545fcf4627181e23098c8e3808a360aca8fa060a4ca28d8e663bb984e9739a62a778dce8b34f4727181e23098c8e33382b226fa3560608daf0d79595060c18227181e23a3a94e4084abf1ed980d2a5c93e635418306081e22718c26323a94e2a5a8ea1df8b5aa368c7a2fd82b245f4a97a5381e227181822a58c263238cce36b95522ca8abe6554dafa538b5a07889c6060a8da2a58c263238cce5548b2aa2999da9a2981d060cede1eb81e22718c263238cce2a5818236b8f462ca8c7a2fd8c8e93291823c1a8aea1e8e4662e518365d989a24fa8fe91d98d53d1c1e22718c263238cce2a5818236b8c7a2fd953a3c1a8ae9448e4609a98965434daf66e95b61e58b2aa2a41833b787ae06089c60788c8e2a58dae3c782b22fd8c263238cce2b5889e95a8e723d1a68a24fa87a6358ba246b91ba464918249d89c2035830e1f294f22c698493d1cad6323956a2068b1a9329a5262e8e463d1418327181e23238a9636ba356a2087ae20681e22718a965638b5a3bb8f1e3098c8e3338ad60cc889e95a8e723d18e46543a8de20c81de54781827cd4f4731e9d963e18ba2497919249d4daf3098cce30995b62caa8a61eb9a829a298652a5cb5aa53835ea368dae2a5835ea53a8e936bca960d798fa2fd89c60788c263238cce2b5a94e6558f063d18dae49058fb0d7a94e6894a970d781e22718c7a2fd8b5a3098c8ea5382b2a368a961df917f0c1826a2da913a49a9a26a3fa8f66294a97a5389c60788c8e0d79a262d6a8da3bb8f1e0ac8c263338ad632b8f662278fea39c8dae4658a9663e99fe1f28ab2a5c4daf2fd8de645f8dae629998b09a989563ed81e67fa68a2c499d9078c1e20d7985d635cbf631e8b6162de55e3194f2324f9991260cf2226046571959859310ced6310589720c8329617e94e68550ff3c7889e95a41e307895a13cfcd762584c433028f3d078e88e07880f10cfcf069a041e3271a94e28d87ae43f826a0a18282a1d989630a811225f985e2fd8c7a2da99a246b8efe2e98f06078a372a7d99ae662a9fa63e881a4508182310833d625c9c643f82863bba8760a0826a1eba94e28d896661799a23bf8f068dca9f6a7f99ae65c8832206893e89948d3234a191617c9c643f8286a2e50ff1eb89c6a53a48a6178c2a044a5569c9a20243fa2faa1d8eee40ca372a7aa9faa8398d6625a1ca2fd8c7a3c184a63d1a5229a5585fa5389c692287ae9c9a876a48a372a7a98d6a7fa5466179a76645aa3a62d585f31e893e2d8a3ba44e8dce49a985ea3f97e5a7fc7aea7e98963c1a41a69d9916a7f98b5625d89666b98faa7fc81ea7f58d76bf9926635aa3b206884aa7f69eb20c831925fc97e2c5a47d951c7ca951688f27180f29c9a8766c78c82206a88e6c864a3320881e92868773b68ede6bf56a73258c1ea3e49c7a5389c6a7a51b325e91b1332cc222c48cc9271d6a627196d13cfcb6246e8de646092423cf56a7a1d835e5a9655f3d9a55e2028a3338e8a315a9d6a6271a4d652956a7a1d835e5a96a37214a4bd896e25a2919e89a8cc81a3e156a7320a87627194a65a08c0aa8c96aea878e6e2b58b1a5a9897a3b6a4ca588881e39187aea3fa6824978efe3c1919259192762278e7295a6a333028c8224f8ed62d8913a932926a6799621a1dc9c659964cb323a8f51d0cc161d05a372e892750f7c9320f749c70d589c5679c81e93249c79428332271a4d6a3349c767989c60cca8cd271cf6620c98a62058c126898c823918eda1eea8fe9a0925e49b8efe2e88f0646491be65583aa2279a063fa8e6e39c8ad62c689c5679c81620c98a6a8787baa368c1268d8f023d1924237999e6a1d5a37a369a36679a476a3f63832e5a4c5684cf1e22b8fe9679cc824989a128e099e5a8bcb1a39b6a2b024a581a89c2764506a2313fa065a1dda36a878f02a1d9a0da87d0229b763678d98311a86cf061e58f45a85cd6237c6a130e180a6)) (q (ReplayFast.packedGroup 6 0x45992092c1ca222c1a56534ccd323db9d2d7a8cf1e2218fe5769dda681d841a83f5d9719e819e0904fb331c8fb1754ca1e6035cbb0a182fd720cbba94a5af7a75a3296a6cd761ad55fb1ee87b657e58fb060983962bc08e8ed585f2c3a549604c2420948b160794f5319c8f51603c24209481762b58a91567c4269dc526b0e7839a2005123023a8f112fc35659f424f0059a2644884be093959d12fe74212f523735a8df544ecf1e227a56a1de89ea20449c325e8ada270512300599ee12f8cbe0604cab229a31d1cdc2a221587351c8cd7635c8b810fbceda1cc424f0059a2648d980e3b584be995902273e8c162ef8bba2eb8b2691b8c8a32b8c120a582ca0058caa6768f669328eee8e098a692982760ea882244ca81a470913a655912249a8f861ee98a620893c63b5824e373981e0fb87228d985461459e3d603c4be48d9cfa3059d95559cd763975237005835a48d538b37983a948dc18267b4abf0d6965912fcabe694801612f985e6ab4abf12f801668549cf3428e5d12fc4be69484be63e80169c989ce30a81124e280f248d81123b6877e1f18abe3c19981273d8fa9c98eee12f882e005938a03c956660399823b68f061e389ce976a21609a882291598ad603c82e3b687c2754868a38098d68a0a23220887b65f9556720b87c6660877e461cf06461538b63ea7265599a9d48de5568f1826a0a08bdea47a3e52afcc2a31d8c02976a856416826a24e8ad691049cf2d18eda31d8c0232a9a9912fcc0263e80160cc8eda7208c9a9c99cba09a8282a3da5e6629a2b22059af690c81e27d48ad64708de644e8f563d69122490926a1cc8f8638f8a7a29d8a2a28884be30a81120918abe92d81e64e289ce4f64abf04482ae48da3c6372877e09344bf30087322b5827a0a0826a25b8d063618d6a45ea3ae09180c22af84be1f299552afcabe2b989526044abf2afa8ee6035d970059a0572ee4a67205c9347a91be3318b622b5a5a5720c01603c99ed254c7b62545a9b3c1878e0a88732416a85648f899e4715a5320ba5e563ec01663e985e6949a6320ba5e66ab5a5300598fa68550eb92f90ea07858fb005835a63e882e97999a303c969563ec35a567568331f9141587ce3ea00852214ea10d567c016599558731faa25559c01603c41af3c08f5a06b51ff407891906be8564168a3a06b51d32fda5c1454cc0aa1e513f302a4513d4c4e615c44e317184e138bd59e55c893e56141c70718a71321cb2639b4c37619864e63b4c333408055273cf1e22baa0126ace4662648d317d8695225cada953484b09a81e331fa3d5005c01607883321eb8896234884a0d99b2e6ada7263c08852a2da8762fd89cd254cdce3d0484b23488961eb81e20cc881a0d7836626a8852a8d884a4a28bf6302915a239863a30c913e55e956625492c930ccbf69c9a9226a6811262a49ab0d980162259b21234c89623483660d596c5234c01622588d226a884a0d9a9e5234c8d22068eda22580160cc83660d5a8625b2aa36212927a302916e59f8f862548b2291e48d322581e20d983565a4489700588be2348c8a30c8c3622583320d5a87130dc89600588be2348c8a30c88bea87a46e47d884a0d7835652c48d3225801607888be32388d230ccc2691848d30d7835652548971eb801622faa1e22588d291ba74247d83565b896b69748f0221489cf3d4923e5838ca630da4aa94448d322588be00581e20d589ce5a7489722f8016234902299543ef22583ed212c7ae21248d322f801623489cf4088e8d234c8be005aa1e1eb81e293591f60d596a2212c852988424f3b58c7e3d09242379a4aa8f540170d9824e0059b1d093c0160d795b607883560059ac29d096d1005c1e20d987ae005824e2129aae0d98332929826a6698f06976a8bd212c1e20d98356093884a32488be40c80169c9881a3b687ae0d5836622f87d6590a21a210a22279f88a61faa8f6a83a136273961d212e7265a4424f00581e2093884a3098c3291b8c8a9d08cce2c287ae0d78caa0cc953aa25958e234959530ccc260d78c8e333957e1eba4d62c68caa6609a3e6a49a9e234cf060a88c0a25e8b464748f51212d182093c0162068eda1eb81e22128eee0d5835e52983565a58c8a3d988be1f59c8232d833273e8b262eea4ca9298c6679e8b9644c8a22234a366079a1320939f22091863a1a5833a123a41e103a046384a3a9234c8a695aa21ea5c8602234484b0d581e25a58e6e0d5835e2c994a50f3d1523d0401700588bea7d43bf30c8a91005c3be3bb8c86322a46e2068eda1eb8cb622f833222783ce309a7420ac8cce2c28e2e161884a077a21e7249f3e1f280161a8a0f2167a1a938bc35e0cc889e3d988be547a8968c3a5ea38094f245f8dce47fa1b90f3c89e3d98eee0d58cb60f3884a7248586322a4ca588a3667a8863e85389cf148a41d0f3c89e3c78eee0d5835e22f8c8a91b962e52996824bc9cfa2c9a3822efa4a644c83ee58187e238083cd0efcc863c78e6e) (ReplayFast.packedGroup 6 0x3d990fe18c862e8439ef60e584f245e83f202da5252a8cc8e2a8832564ce5ce6cc8ee26c14daf3b68ede64c4aa32059baa3a39fa23238c2632d8f6620c8c660c7a81a36b9eda7c48fce2a888123b1a2e536bccb60ac8f1e22790fe36b8be68cea0757bdc8a618ca56a90fa55211f87d17b6df0620c8f663238cb66ea8c668439fa2309a81a7bd9f0e0c79dce0a182823bb9f167b68a2e73ca0130839eef5658ede5664a2f09e82820bb811a03fa9ca0158a2e28a8b317b6dbaaa65a3b67bb9eda16e85126205f0f9d08e667c39dce09085220439c5262085ba7bb43cf1eb8eda0f3525380496aa494a111804e012816850a7ff68bb91d81e1a2de21a819841683b68af060991d8a0e8ae3ce8f328a068af8a68f368a168ab111842e7f85fab838841681452177ea9216a7860271c3a025873c6e21b2602b87386d61c0a029873e03a1baa1cda25c4928fc687b21ba2e5a19e90601568632218f1e93b684332d88863c78be63178fdd9ebc4829eb5d2f0188d3e26d8b5e2529d2e37764370bba4358c5c0669e0a3168b8681b1fda365642c48a642680b158a66190dc0821288232a5161e735485469d451bb32291b9818c8762464faf11e96b90a2ce76287828a3eb60332f8834aa108fe97e8cc2690d489b226a42d7e5c2be90a41030ab81028cc4f8f45b8f8d64fc87213d503f40f874d644cd6a25b4f5328e89b22514cdb3098cd9398c4fa3984c0f3d48c0d642c5620eb44df38484dd641e82e532d3be512900e51054c353094ca64e900e64154cb4049909530d94e64f901664448bb0d088b9310d4c653094da532893e4038c41455d00a4554f4f4058f4d005d00e0055f5b157a7c51c2c2ee0c646db7d6870a7e5870e1b69fa17d6df5a80ca0621bba02980cc6de1c4a0317d6df5a7d886e27da5f971c29f961ba9fbd1c2c7161c286e687967e35688ffe40295c59c1c032008811d9bee6fa9c1854a1479dfd9dfc06aa0680e99afc3e200384d93e3cffa3e365479fa91de0c68de609aa45192dcb1a95162f745e831d866c2869af46ff86686fe1b9a1dd866dfba1b39fa568ce862574a7e25985a1b6869a327db86de80d5a331c286da7e95a1b8199fc21b9a1e9604dd9226da269303cc0e6c690066cd4f533d49a2a3ff9a153d4d0029df4c0f68c9a19269e88261642a70448c2a1a298aa9c9a866a2587cea16882a0a9891e21c8242269981200780c60aba2f6a5a9a9a28349a7008a8090a9c2a620aa89623ea3e2a3d42a720aa8961f387c69c981121a298aa30a89a630383020a986c633f8d0e86683f61ad8f52008a879269c1121a2a726a19a8961f3a57a1f198aa30aa2e633f8d0e37d89a6283898692d68a321ca555a25c1121a282522caa68192dc68a090a45620d8282a02a4b5a23c2829156883618900a619687b044a85a604680b051a3a98bdc11230a83021a2a2f6a02827a090a74a05183dda1bd7da3fd97d5a19c68a0e4839a20d8571866c1128666723402a721a06e7be0e04f4f3008f4d9fbd00a3b68f06455674b0fd88d635b8a0d9c8ceda45566f740299a59a0c82aa62657f35089b6000a74a25162a7282857a8ed5d9b766890289561af0aa990130cc39230c88d5766e1ae83d842a10984128a99d9a81ba38302183c5885c0a201781ee03a61db95fa3811b2c6ca80ca1e61bca1d91b2c6ca81886ce88546cb1b286da811663f5d38362551662b0c38bca2f58c6571ac36254e5a3732ea10d434e2fa71a48eb0a083190c8e42e0c888ea4344fa7583919239d9a363e9661336f868a1a3a6ea970c03210065ab156a3b5969c4429d4658b04e8165803e00e80f842a7f75f5f7d786ee811657f95fa58a149a99d962e57e795853e9c8657f150854614b9e498e0e57e8e09e02152a7218e0c5368e0657f8069e1614ca059959cdc695f655f22f87ae8bf655719b882a2445fd77f5a24a1bfa0a1953cb4a2d48ef5952cf061e78735951c1b6a198c4e2b18bde0d04e0b1f1a3c5055c92a43590e24598e0a41c894605580e994ac05e34e8a46948c9b62516513157a909922c0be0318be60bd87d57d2df4a6855fab7ea9fb61c39f5d38ece3a13d641f1e3a41d76cddb2489647b00e804607464639bd87d5914cbee98f4b632fb8b61910cc02a484b672fc8b65303cc2aa2849a330389a13edcada3ed641f2fda611904cf1e962521f49a921d559d56629c4bdb2f68fe5657c7aa1e2995d8f5c8a695a63bb2d582918eac57a28285718e0c53a7824a6f29b91dd8dcc05200b82918dac25ea59632b35b8a698c9c7e61dd4f8f3d68f8d8becb562d486c5255cb222555a3368c8ff668b62538c986022c1424b2c382497cdcc027cd5a372b79a3558cc7ba1e396312c5cb169fb62232ef8779880c86292f614f3b2a916a36613397a98a5293ce46293610f2d3a5a983fc51a8475f4b7d299d981dcdba3a85f53802a09a1489e197d2cafa554508731d90857cfcede1cc5f3731ba9112d8cc6e2d85d6f1eb9d6d7c8ccb29045d2f))) (q (q (ReplayFast.packedGroup 6 0x93837e42d90b241a904a038800e057816213e86292a9dabe3bba8f618ade5a399a1be291a1b2131e4fe25942eb04c81263bb862e1038e8e3fb9fa20b28cbe2cc8a8613182ea2749eee7969d5e04e805e02880e24189066423904a062816206095b1131c4ba18b8e8e3fb8cbe131862a232c96e3b68ede0609aa518ac4c63a3862e04c9fa22cc8ab22a98aae66784ba3bb901a3fb8cbe232862a265d4be060954918acc263bb8c8e3a387ae864862a26182e64684987954a5c518ace8e3238cb63f08c65131ceee13188ca56c44c77bb8e8e406959a12e898d075e45e816413312e81261038e8e3fb9fa20b28cbe266a4d62c4862a0ba813200f804a075413332f82ca3a38fee049840e12e899a9359fa22c4862a0ba999e18b8c8e04c82ae32d81d626580460c78f623d782e637a84c6a04413330981269359fa22c4899a12e862e1038e8e3fb8c8e0b28cbe18a82ea3d9813118aceee2749eee7969d5e04e805e885906641b904a42e81620df81828de41336678cb6077899600c813226183f23f28fc618a8a3246849978d781d512ec62e0498e8e4068c263239fa232da42e0aa83420c7834622d8fca3f0830ea3484ba9358b12667a48a319814a07644bb0aa834212ea39a667a9762cc462f0498e8e4068c263239fa232d8b1e9d084ba18ba42e0aa83420c783463f28fc20c3828209e8286a34999e922925518bdfa22c7862e265a30aa4549977e88b1e18ba9d204984ba3098c8e32d89963bb9e5a75788ca0c78282370830e9478a2a3d9a629370c05e713840e0b282e6120849a36aa0ba807aa16029a1be038a7be87949979d08e8e406959a2639eed18bce8e0499fa22c7a742103901a0b2a4c60a0828618b8eee232959a263c35e25bc96e5f58ee25eb496f3b68ede5ec48cb796820e757462f3bb8a367bb9e5a86e9d5e017a57e86c8a6225ba1be361a01e0f7c546492a1e5049c1263a3901a32d83de30987d20c382aa2f78bca91282863bb827a0a08e8e3fb82ca232959a18b9eee263a74a2659d0a1c09d49265c30e2f782aa263a74a0838996780844679149970d796f9263ce02730462f56687d29358242380862e8169862265898e3aa49970e5819ea65498f1e9a18a10da0b1232de5a8649d5e083898e0fd8a0a86c88ca86f498f7969d5e0838cbe6eaa01e935a46e11198d5232c05e3538a46232a75e251800e45c907603948cb26689b6380a1b90f7cc263a3901a049a44a0a18eee09e8282232839223583f62828d36263899a9d283de04d89967969d5e86ca1be0838dc14fee3ce05b49d307f81f273649973098e8e4068126912828664c498f32383263a3901a3098126912828223288d634d8cf628283f60f182863bb827a7e8a5aa0d189d266793fa2638b322658a3603182ea6df9e5a6d4a1b96dfdcf25665b533bb813a07c9eee757a1b230cc9b69d7498f2aba1862638c31274c1267e88c269d08b1a090a5763c782b24fe9c3e6df9c467128a465c748cb3a3901a309812691282863fb89d2380834623293fa6f69b526679c461138e060939861232cc263a3901a049a44a0a18fee3bb89d20d19baa5669cf209088ca43f5cf33809eee730dcc2794820e7555cc30d78e056eace02796a1ba8079d5e381820e113986209394f1274e46e9358f1e0ac8c263a3901a049a44a0a18eee3fb9fa232f8cb60d1999e2749baa796a1ba8079d5e113820e6355bab3a3901a309812691282869359eee5669fa20ac8f1e32d999e27483460d79baa7949e02736844e6188eda5c05bab30993fa2619fa232d83462c4a4d632381f20ba81d6052a981667ceee6df9c4e8049b51049cc8e92c81254feccb64fe58d761894b606094e95c7d8d66af41274608eee64c8125275cee261b462f566824e6678e061e5a189049c62e6ea82ea7e88e8ea69901a3fb8c2632d9c4e86e9f8a0a082e20bb83428648e060cea1aa3f28be602e81260938b1a618a56610ca0b918bcc267e889e64b289d69359baa0ba8e8e4068c8e0c78eee0b882ee4179cc232d9c4e86491a22f98c623f28f1e3f1a1aa18ba1c60ce88ce175971d730ccb65669eee7308be63f281f279188ce7935cc307c9b7d6eadfa23a3a9a64068c2632380ae08d9baa27589e62c492ca3bb831e0b882ee41781d605291a27119c367138f3656687a66185bab02b9cc20c74dc3291a75d2a8c5227fd49cf6c2a9626a7463333d89cd18bcfea18c8dc29e942eb4608cb63a38aa20ba9f123a48e963f1862e73c8eee7c59dce090a011566e8da68b8ee2682462f6ea9fa2309862e2f982e2931462f27580ba26542eb0ba9f164608eed0bacaa239c8e8e4068c2632382ea43f8ecaa45a14e5669f0239c9ef60b9862d7bdce727bd559b1e588ce66788ae7c242eb7c38ecaa4582b20aa8e8e406959a5f59a2e0ba99c1566c2b20aa8ecaa458e8e4068ee2682999a5eb82eb1e0835e7c0959a0ba8241816d42a3b894717c3caa23098c8e3a3901a18b5edb73c820e773462f32d88a6) (ReplayFast.packedGroup 6 0x729646a5299a6301a5e606d84d6660998e6658c722b78cc666e938a477428b31c8ade0a241cb2938a5654e8c9a072828630783225d091822ab41cb66e8b12665a85a5d08c9a22f8c7e66d8bf62c699a607299be8cb8f5a992826a078a5d646b877e450960e208a202920989a63f883a9554b1ba1697422959c692c4e85a5d08a5654e8c9a3fba43a2abc3626694aa784488fe8514a572958a4f293a85a5d04a4f29399812a6e51e0c34a4f29399a63a38fee06099b52a4cfee3a34a574e793a22a38a565d04a8f326a5420c74a579d099a6293d9b632f836665599ba9bd80f2289da526604a1b2ac8ea5276cc9aa3d49c79ac832526fe886256498f3ff9859261cd4294849773d988aa2024953083815d238cda238585ba9af48a70b0a3ee42b8ce61d3484b2f38bb62f78bc236a84aa2768df91c6c71a7f98436769471b0e8844e769466b0ffa79ea8146538a5a14616ea0ed18bcc7e3b5a38d18ad5c23fd95a5070c0c218283f904cda224029a25049cede1eea9c1041c1c2041905e5f2410730981ca0708e8e7e88c8e406812604181322c78b0a417a8f645f869e8c3a7263bb831e25b862e1eb862918bc8a63d98bc68bea56a17a881118acf66229864e09a8cb6843905e2b58c662868a262958a5a28a8326205862a18b84a61228d8a76ba56a2f98e7217a897620486aa1c6911a4648a8e5e8464f0e7839a204462f0c380fe4c6917918ac2820b982e26bda51d04cc1c204c905e5e443cf37981e1070c1ca0cc81060d7837d04cd1823a38fee32f818228d810607281267e88ad64068c26323862a2c4862e3208eee07086a238081323a58eda3818c420f387ae88c82ee76e820e7af43cf3b6863a1eb881a0f3a23220ea9261f441c33fb864e1a798963bb8a363fb8cb609a8282259866a194a42e0aa81c20d08fc2a5d94223b59ca224f93f1194d7421e5865119ac2b23c787ca0c384761dc87761f98325194cf0697697a9193ceee3208a3604c866a8c39742a1f87963c1864e09aa5da25b9776206a92d193c66a3998e96a5084a2954864e2388ad231888a63fa464f3a585fa261462f18a8e8e3fb8cbe0608c26323945e07097cd18ace8e3fb8cbe06081060728c8e7e8862e2b58fee417862918bd05e28d81067e88e8e2cc8fee32f8182049901a5d0905645f462b3c187960df97a25ea97ce2878c7a3b5a5da194826a62588c9041c1ca0499fa22b58e8e4068fee309823a08fa7429358b1a94c81060aca72618a824e5e497421e58f06093977e5ea91525f3462b3098e8e406a7263238fee7e88ad604981ca08fa7429358b1a08ea5320419abe0ac862a1e099b518ac31e0a082e62598eee69f9b0664c893e88a410718e81060c0830e09a877e18a9a7e6b89b326af97ca6c18a1e25e881a2d991ae47091924568a920ce88e518ac24e5f397925df97aa973a41a9a28f0618ba8a65d041cb0499fa23a3901a3fb8cbe072823a9d0a53218a41cb32f8e8e40681ca91b864d194e8fe056918e29341cb3a3901a32f81ca193c98e68841cb3a3901a6888e8e3fb901a7e88b0a0498ad6323a14e072955267f99da25e864e65589c6194464f193a30e45f464fa3d869d072cbf63029182674412707281267e88e8e4068fee32fa46e18a82aa0d1a3a226f826a5669a2267b9a26655a8ea6818c82a7141cb19381267e88ad63a3901a3fb8c260728b0a4179a22853955267f99da689976225e8c0a27199560ac8a9a465919a37991f2254981e1f2a4060c1884a6814a9b554897a30289c6655817e2a68e7243f49c73288f060a8873248f91924718c3aa5441cb0498e8e4069a223a381264068cbe26341c332da42e0aa83420708fca072a8d28bd498f3fb99ee06086534179761193c1263a3901a3fb8c263239fa232fa7424f0865218a4127193898e34183920e68d22049a74239685764d3498f2718127193905e23281260df864aa37898d28bd4624c7801651649c71938e8e3098c8e7e88652a3d88cb63b98ea0059711194ccb690ba39a3f0a10d193c1267e88c2618f8652193a42e22d937a4dfa39a547464f049864e194863e13e8e8e4068fee3238cb6232898e0df89c60c7827a3d9a10e0678242043862e30d49c70a0831d263d9425ca801665148cb4c6945609392b518bd86200596f918ad9ee5d884bb0609a210dfd5b253482eb00595b504cc8b690b41273a38c26323813293182e204989322d389364684127049813293191823bb810e3239fa232d8a2e0ba9c4ea6042eb7e88e8e9318132049810e28b82ee0b891824068c8e5669eee0ba834626342eb32d82ea8bea9810baccb60ba8fc23199c361b59c310bae42a2634133323a89e18b81267e88e8e4068fee3098c8e32f84ba04c82ea2c6a8a60df959a232896e18a9ac6210cee26a8462b18a99c26bb9a8a6c487822108a1e25e980e46591a6379915a2d98712239462b2068ee26b59a666668a1e25e8782210980e27188e50dfc1ea3bb840e3fb82ca7969d5e0178aa6)) (q (ReplayFast.packedGroup 6 0x4f58ed63e99366228a66a90b92a53e5c1ae54e93de50c945a3e599820ef4f9731b947a68d8f564c3945a300941a5d0a90d06bd53a3268f96516941a3c0934a06b93d607292d64e141af4c3941a5168c024d2a90e476960e06b8bbe92ba4bd4d2cd265168d023b98cbe54e9026326930e50393ae4ff8ed63e9936e4b5c8a299aa42e6074fa75068d1e344858639d8eae8b741af54e8c9a06b8f974f794164c3941a5168c02a4391e247c98fea8691364e941af3268c6a314953a4c3945a300941a3c081ae4eb93b64f58adea438f5a47691de49c8fa645b883a4d98f9684c41af5168f0231a8c524c38c0250681ae50b93fe3d68adea4381ca49c91de4dd883a45ba5ea928934906bd45a44d8cba3c982aa0dc93024b592e61e581ad54eccbe2f8dd622f8903293c547754e98a14c3cfee4c39476661e4f254ecbe2758530f5168ffe402947a3fba50149dd9864c351e731f8ba320695392e7cade31c8b9e2e88cc64799275661c3724b159833478d027b989da39759773d98cb624d8b4e9635957477a90d4cdd3f6373933563fd4323b59479638c36e4c558d7512940e0a29479263c98e61a581f0dc981d626e6da9fa93fd621caea4ae581f0dd9291547d51e4bb580f306a6c55d0d1de45ba2ed5a8e09a7b3851285a56470dc93014c1c3724c152df06ca5314a9d2de4a95603306a8392e1cb86427a8514b7c36e4b7471f2fb871d508d4227e486d61ba9f5d558e7fa9be554b1b2954a809a029552c6ca1bea02954ecee246d551f0da92b1542cf66541ccae323a10d515c7be3c091d106bced631d900a30081ad508df92a0986d21b9a045504c49e8e053f322189194facad6a0193e905fd5ba5f4817e6ba53c37819e2e1459e754e8c5620ed539f79e8f3a7af537317c83c901ecd3e26d80794dacd828dd5343125a8f1467ce663868e5e33d8d766218ea145dcbf67cf4fc301c816d2d9cbf23f08b653f2dd4e38dc20a73d4bab9f1a8b52b9cff298849c3328897a2d1893e4718baa45d919e27049233fc8b11241d36a2b99371222cbee49c4627189a49e620479b38d84f634686c5189e85a5f9872616183d221d8fca1e186261f6a0c5189d7e621d872618985863f287869a483d2216879a22298ee4d7819a008882e9238e36638a39e3b8a0d1222e6921c9834a06d8bd26288f669f988123b186c51e6e85a1c987d9189c87618993425f9a85a4b3879a0e683960e78812248926a3d989069c59359189c39a0e581b2222867e18949235f9a85a4b3879a01183960e7a49e94088762f4934238d935a9c589020e597e62c6a49e93c88769a693424d68922205885a766538b105a1894d3d8ea06098c14adcede3c1a41d4a0c7c69585257024a349268c2763b789a1492c6021a751c30aaa89146bc8b699a4fb718085fe0d24f8f0da950d2c6cf8e63c98ea3fc98ed270c9c20358b193eccf0e2168fb53e3cf8e3ec98a5469d1c646b8a953e3cf8e1afcc8e1af51a32ee8fd9465e6ce3d240f72fc893e2b6897a03d518f96b950a2bb9505437cc7e437487f21f9c5945fccb22f9514f04e8951261c06a2615143832844282c511b09482422ac81e5437cbf22da50bba2a9d2942dc61e9e750b3020829142bc092259506f0bd82e62f94fcb9e683493f1c2767cd4fc343782dd3ecd8ee40398e93e3d8ea639900a63b4f633238cd53d7c5b602a90ae061909a4384eab17da78539acd9237692060b085ba0e14dc3720a9bd2e0cc1e2e0426310d8d9e26d8d4e580838501ec07a0984dab0298d9e10d83e511ec47a7454da345c907603b4ce703b90764758dd931ec4a20bb87e1310c086a074c3b022a58130dcd1a35c8ef6325a425302cdde99e80ed301c3ba39a4bdb28f95610efdace0ef9aba931826a1eb8c050efcc0a2f69aaa005979e0aa834205d8c7e4039416504837656290c606d9a466a5928225e8ae647691de464916e0ef4c0b5a887be0dc9aba323a4b2301cbda6aa80165e78c7e3b5900ea708f0644d99852f6c8be2f6aa1e6ae4bdb0dca7265a84bcf937831d2ccc7c63c787752c6c97a7544b133b58f029264aaf4a08e764769192583a4e6a114a5775888aa3d9a031292e66e2f649ab3228b0a29c432314e9d8d072d0062138fb105ed9ba072953a05e99560c883766694323072953a05e99560da8a4e59141cb05e9956295964607283565d041cb0c899a6323817a26a998292c81c926adcfa9958bbe7589021072c17a6558a5659193a24e7832266987aa932989a92798fe18fa4b6663881e93599760728c8226a8a1e2b68a4a665a48e066883a22a88e666f8f8e4534a5705e8a4e0c899a5293ce8e04190210c8c1ca05e99564e793a231d83660dc83765d0964654e90c62a3a72665d99826658bfe94f41cb05e995640399b505ec1ca591817a5d083220d699a5289c77e246432366e8c8e0c886be66f432366d8cbe05e97420c8818228943233fc99b505ee94a669817a66e900a66d417b0729646a5299a605e882e21d834a) (ReplayFast.packedGroup 4 0x3c9883a1e58bea307941e2c49449241d05e4c741af4c781aea169d022efa83a21d834a2f49136241804a00f81da00b812232f945a5068d123408eae19d85f219b8dfe3e593362ce98860f09da53e5ccbe4a74eaf9189d3d2f4c8762f4930e32f945a9d18f9673fa45e3e9a7465068d1e344a4f23ab9d068b74fa73478d124078ea295a4f97a7b9d01241d45a24196029174f572ba8ade4ab4907580945a506882e24193024ba99824b98ade2abe92a90c4907220930e516941a241939250b8f061e88c764168ade3e94907516882e220930e5068c6e300a92a2da8de649091de8c0a90e660938d06bd31e4c3945a506953a06b89064f78f024f58c76a0e8bbe30693aa2aba8924d94ba344d8f25241c1ae24b92ca24188a299a981d241c1aea0e8c1a2ef953a325892e4b2930668d8f564c3945a300941a3c0964631d8ba2241a4ae49c4ba32ab81ca4f9a8f68ac41af54e930e32f941a3478d263448d0206b9a364098f563e5934a2e892d64e0884e66098d52e8d45a3c08d263408ee65068ba24a492d64dd52930728fa766093fd2e8cc764c3945a3b58fa60dd837244d92922e893614a4c8a299a91c24a4534b5168f963498d023b98cbe54e90264c393b6))))) (q (q (ReplayFast.packedGroup 3 0xcdc33606bc90606b931e5168ba24bb944a2e48882740939a2ef8f061e8a83a5078bd209aa5da3fb8ff294094512f4d31e2e4882e21d8d269928c524874b932e881ae4c7944a51689064bb8c1250693be53287be2f4939a3c18dfe2e4941e09da5d52e4d44a24b8c962e49a363b28f66a869db25144dff4bb939a0a78f064ef87be532944a3048ca224b8d26340826a3baa5da507980e1f58eda4fb9d6e71fa6512f4d1364c74ba3241a84e00b8052323a3452c4d00e4009479241d31e32e82aa2418b123098ba12c4c9064c7a85a0aa81ae32e945a4ef9452400913690b939a) (ReplayFast.packedGroup 2 0x3208dce03d4aaf866945a0cd81ae4ca920e95ea442917877e69493ea8a7989a47891f24cd8f4106bda52866833620b81ae516941aa0392be4ac95963d58aad2c4c18250049074f1890606b945a2c480165124b1306b945a5418f662c4824e0d780164af4907516a82e06b824e0d9a7f5)) (q (ReplayFast.packedGroup 1 0x24143372fd8b46328897a46940f703d882e00b805206bc7fe0c640f70cd945a506a19a69481ae4ca920e95ea45e2ab944a50794024cc93ee) (ReplayFast.packedGroup 0 0x2e4cd529d64aaf423907925eccfe925490721d933903dc0f6))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9293627408785417),(2,14317711826952),(4,25818386487),(5,16808968735),(6,276136600307031751799606276),(30,11407790846519817),(38,2152817778670259212421),(52,6977933679333511),(60,15410374416960),(61,105667),(64,27026076295),(65,66962073),(66,14317317857925),(73,2310108439505023508),(74,13766483585673),(75,13766483845257),(76,25803670080),(85,365434437400631317535345871876),(94,93238),(95,8951007966985231),(96,8812358572575),(102,6838846670840452),(103,3500961728144154244),(104,3735817411837107844),(105,1118157804029904973844),(107,25272853636),(111,3500961729889246852),(112,12529940123279),(113,3970641080187719812),(114,2291987043023356463),(117,55674485),(119,14179607584911),(120,23381431069204),(146,7297276175522952),(147,13213634720287),(149,32139233448),(150,12528190827145),(152,3842321375841801),(153,23932512403),(162,1182883748497923013679),(163,7507624615810182),(169,13838564274833),(176,199463),(177,12942928594989),(186,9911862050320),(191,24736245896),(196,4006951485453719178),(200,2180107296821870860808),(203,55933061),(205,1118157802722487996950),(207,310076423753196707108646967),(208,41757838),(209,66940575),(210,49888910),(211,25543126158),(222,208749),(223,21244183056),(224,20075359784997),(225,20217631100425),(234,45666839065),(235,30646816933),(237,32928518309),(238,125675),(239,8950866227009601),(240,15691170269828),(241,31316855428),(242,15828877659791),(243,28672830777876),(246,10347922430381574),(247,1966246203561613828),(248,10351220965264902),(249,10351222039006726),(250,10351222040579590),(251,13238136807403575),(253,51728549),(254,12530342776454),(255,15829952975015),(256,15828877659782),(257,15829951401606),(258,15829952974470),(286,16042292241063),(302,6764208439197727),(303,4042272598806004255),(305,15146792620229),(308,20484992292367),(309,109244),(310,10492233332577802),(311,20493045356042),(312,10492584982748682),(317,16103756617354),(354,10492233734966797),(355,32945591468),(374,13238136807408183),(388,6732951972814991),(393,3482842190580051500),(394,4583548433707888656),(395,2292234983697579068),(396,62246572),(403,65633443),(404,2365477294646656792623),(405,7892857121956369),(410,4602480794114019495),(429,15696548432516),(431,66962113),(433,32528492178),(434,8597930794109044),(438,16792832002196),(447,9019867568078885),(450,25281507977),(454,2143575159334315774473),(455,2309931074535594569),(456,16317309628629),(459,22279762250253),(460,13238136269221943),(461,5588619149530911263),(464,32808217236),(467,10492233063878159),(471,31870775975),(474,13081444705446),(475,195449),(486,1755833809458229486730),(496,25952080529),(508,31871060013),(511,12939701855364),(521,16455825725612),(528,7473122464819788),(530,16042291978889),(537,31870799016),(538,193305),(543,4150115391020027529),(544,50687647),(546,605636479971047366762558),(549,22967089928777),(550,48053913),(553,13689750181400079),(558,4582425770742852750),(560,12675254495530024),(561,13081981837377),(562,23126901292),(564,8422282870476967),(565,30645766788),(567,9020143258632257),(568,5378642594998538279),(570,49361541),(577,27833745041),(581,109229),(584,2292234984105475128),(592,11405519212284420),(593,11406618723912196),(594,11406619797654020),(595,11406619798702596),(596,9432437124239876),(597,16248586211985),(598,34426711233),(599,16798347274957),(600,15696548434117),(601,14595962014340),(602,15695473642116),(603,28495637022),(604,31319215759),(605,34274890911),(606,63820456),(607,1996074709655453241476),(608,4169151857939541654),(609,22279223282185),(611,8952246255809064),(612,3697732239499279),(613,965136501286810178060304),(616,1118157028665491206678),(617,30108877352),(618,15489719178436),(623,17626462250642),(624,832476018731502141739542),(625,49903786),(626,16104159270543),(627,14595954629204),(628,12112894108175),(629,11561008933416),(630,105133),(634,32132126375),(640,16248049867459),(642,31853726340),(645,20493313791503),(646,17486880005263),(649,17618139969593),(651,51199041),(652,14183645927050),(658,9024754719489166),(659,59080857),(660,2093475991198667276),(661,8987300189542559),(663,8812409389685445),(666,30646815381),(667,6363595017655728188),(669,31730014916),(672,14937676148390),(675,7226149641728657),(676,59060865),(677,11971017158466121),(678,1995749638349062213764),(679,11759150042745870),(680,1626381703966952278029),(681,1783558179589742157866),(683,139021),(686,8424348892370575),(687,3681703153774919711),(688,16383207118022),(689,14321487285390),(690,16383207117966),(691,16383207115918),(692,16383071587470),(697,4477021453319224),(705,31998188233),(708,4042416295539687455),(709,27835835019),(710,45154860),(716,4600475285037068950),(728,23380216818244),(729,785376304128700459016),(730,11970670340647444),(731,10950323012409876),(732,31870771879),(734,22280833894933),(736,16797136160921),(737,15490522110117),(738,16797136956052),(739,16796599290004),(740,10281332988987913),(741,28494080651),(742,12393711870980176),(743,4511792034520653),(746,620072068347854157080721449),(748,17209454077130),(755,7754326193803910),(758,1885175847345810841613),(760,34284339359),(769,16868141275308),(770,290638987776135951605304324),(771,34150121601),(779,15418974089336),(780,970258182476773200905),(781,16868143119570),(782,16313948932745),(783,30254928529),(784,15691842407049),(798,13219016288905),(801,30254930577),(809,13449243308651070),(810,34426707119),(817,12393708111573072),(818,17622442811081),(819,30256771280),(820,67224265),(821,34418833616),(822,34418827417),(823,25028546304044),(825,496791068624949675822084),(826,24878067777),(827,31854778021),(828,7011619336587609122),(844,2162420405603339437218),(872,5857215542374697988),(874,20217633197577),(875,14591914732078),(877,67239607),(880,6697699686036104),(881,8142874722520726),(885,567737355584182770225186),(888,24755145314344),(889,213845),(890,4367733621030212258),(891,6777926182836940856),(896,61182120),(897,13766485398046),(898,7085346250894481),(907,3826243859171543568),(909,3391712454533980680),(910,13973452838538),(912,12530075127439),(914,7009925527627107332),(916,16448427742887),(920,16317982808109),(921,62232748),(922,1025689331325168799241),(923,59091664),(927,6597182546201040399),(928,4602202692574348450),(929,2365785021154449776290),(931,67224217),(937,34154060974),(938,16447755603590),(940,8213794830512817),(945,8988741414250158),(955,125652),(958,32002907853),(965,17486885510315),(968,2069860798902623832630),(969,8952115276639382),(975,16315023724741),(977,31325254321),(978,32928516740),(979,1118157381336402264632),(980,5840507096467247620),(983,941559976954068737546),(984,67224272),(987,17279518606498),(988,17344813673),(990,9023998540970557),(993,13378874294458428),(995,11839094413337),(1002,32125832847),(1003,16035440316038),(1004,2292126543291641391),(1005,32124526239),(1008,9434643672603146),(1009,23380887906841),(1010,3392909145705292296),(1014,17626477227246),(1015,17626477227198),(1016,17626477223102),(1017,17626476174526),(1018,17557085609150),(1037,17487424769198),(1038,4313690218268815022),(1039,1913118077396995599),(1040,5316783586016496644),(1041,193335),(1042,201485),(1043,34418833624),(1044,203625),(1045,27025822361),(1046,1182775522677467684920),(1047,66928281),(1050,203529),(1051,4439367421650088597),(1052,207625),(1055,32936921749),(1057,6849983777411744316),(1059,199439),(1062,207631),(1063,32928516757),(1064,6147102886848636936),(1065,13378805574973505),(1066,6904022703862214704),(1067,14595962014357),(1068,14588969297033),(1069,16449638322343),(1070,1736990112672211292710),(1072,201509),(1073,7085412153373329),(1076,17620553760818),(1078,203559),(1079,11971292036370964),(1082,4477021452532756),(1083,196477),(1087,66968759),(1088,8670639898832007),(1090,4477021450437182),(1092,9432784883685892),(1093,4602202692570930850),(1094,2207562583903878844550),(1095,1071571583011993445396),(1096,32927468181),(1097,211767),(1099,215863),(1100,28494080647),(1101,93855),(1102,8989222448751766),(1103,13238136257932841),(1104,2143143165740500405285),(1105,208751),(1107,9432437393461764),(1108,1182847685960446284344),(1109,2256065247200976952),(1110,222017),(1111,65632419),(1113,201541),(1114,8211177712999568),(1115,213885),(1116,208709),(1117,25855734884919),(1118,6836921314907270),(1119,8670227180915862),(1120,59091609),(1121,3391219125607231543),(1122,67224280),(1123,3681986009454912044),(1124,211791),(1125,8635318493599909),(1127,16455810242705),(1128,17626477223129),(1130,207697),(1131,34271477393),(1132,1876493624795238932),(1133,2292234641039718455),(1134,30255718093),(1135,219989),(1136,45956761),(1137,7444104811786046486),(1138,7588219999861902358),(1139,14321487286926),(1140,6777926045398510136),(1141,208745),(1145,8744173077047),(1146,220001),(1147,8174891275718697),(1148,215929),(1149,14595412521561),(1150,64349417),(1151,8952249627277496),(1152,32528492167),(1155,28504847017),(1157,8597930790430776),(1158,55933081),(1159,17212399777951),(1161,26267918565943),(1162,64346828),(1164,5588935808879710742),(1165,31333124776),(1166,1155123526658519496760),(1169,15147331818117),(1170,8422282870464655),(1172,4258024827678390317),(1173,16039743163029),(1174,6697699689193129),(1176,605636534121101682309176),(1177,15695473642133),(1178,49903779),(1180,605636479971047367548990),(1181,6874167943152158),(1184,14869359047304),(1193,6874167135748672),(1197,4511927725485588),(1202,55937177),(1207,23529861777),(1214,13420730565151),(1230,27832958609),(1231,8601229867436140),(1232,16861145404036),(1235,7189448861177887),(1236,14044990863981),(1242,32939009701),(1244,15829280312975),(1250,2143143161478819106341),(1255,4403688672367798284),(1256,16861685436581),(1264,4257883677039548940),(1276,9024748674707639),(1278,11440149518095364),(1282,34410426544),(1284,61164169),(1288,16792295131284),(1301,3470298205888061932057),(1309,66968735),(1312,7892865466310696),(1318,6147422235541944380),(1319,10878103859217),(1328,15418978271790),(1346,66962115),(1351,7894720084754497),(1362,8597930794108978),(1368,16243074091053),(1369,4277660736072029356),(1377,2310249451334432793),(1380,10877037232705),(1382,28504549952),(1383,10351839844781577),(1405,12529533252153),(1406,6766964745994297),(1411,211839),(1415,6486041937866797),(1420,6767926818668601),(1440,2310249451334432788),(1448,4620001234596714541),(1449,14664681468566),(1450,8316453904472613),(1454,16035036089990),(1473,4582072343223623208),(1474,16309915047562),(1479,14045660893772),(1497,15418974085240),(1517,17626462255288),(1528,21380014731),(1532,30783661714),(1538,4757210232670917124),(1539,32805065412),(1540,2364720687567690043964),(1543,13420736856641),(1554,55941785),(1559,7473339381654148),(1565,41755271),(1566,16455825723560),(1567,31871062700),(1570,14252096437905),(1573,57760404),(1578,14114516705928),(1579,23129574037),(1581,1206513303092462980529340),(1592,7894720860140049),(1598,2069716193338273583135),(1600,34276195990),(1601,30115987585),(1602,15693456433829),(1604,16040144767620),(1612,108661),(1615,8246431608559242),(1618,17484857541166),(1621,14645507924205133),(1623,13218599694873),(1629,66951875),(1632,105155),(1633,67239583),(1634,57760277),(1640,4042413340602171416),(1649,17479207285367),(1657,6849983638754591277),(1668,17557083483823),(1670,9020142450190464),(1671,7894514733742144),(1676,7894514733752344),(1684,105153),(1688,30115414092),(1702,16315023723140),(1721,14173290421807),(1753,6903987312525075478),(1806,4620286354939509296),(1808,16454879108267),(1812,12530342776457),(1814,15828877659785),(1824,33200091784),(1828,1038299168290270792119267413),(1838,28636689032),(1842,4620004871875349005),(1849,9023992086743168),(1854,30255717009),(1856,50675350),(1861,16042292236455),(1864,7191369915599373),(1867,1108916030425909963273),(1880,66928278),(1883,6777926045398511681),(1889,66945714),(1893,1792492652200057966724),(1895,16659698002580),(1898,34284602015),(1901,5606989867001098296),(1960,17626474054327),(1974,6202225919533582),(1977,61971139),(1979,28491966992),(1992,17209452240589),(1997,23380887906836),(2002,7895069050839616),(2003,4403830242407389756),(2004,4620001234596682276),(2005,4620283118937499665),(2006,16317833628297),(2021,49901215),(2024,59089049),(2026,1921853942472090087977),(2033,2254038814370380943892),(2037,4620283671651352692),(2051,2143143165754999853604),(2052,14587887098377),(2058,6627330270227004),(2072,17618139443359),(2111,2364359765720039447053),(2115,33612740803),(2131,13214706625088),(2150,55935641),(2155,34276195993),(2163,4402140566583802419),(2166,16243075663917),(2169,20080727443981),(2181,9293627406424585),(2184,8670293209736358),(2196,14252499100335),(2198,3753903960814033468),(2208,4620286973400348729),(2216,605581067608037754415112),(2217,6626779441744516),(2219,58820225),(2220,53839532),(2232,10280714513697284),(2233,32528492181),(2234,104124),(2235,6849983639571445825),(2236,31586339477),(2238,55405747),(2239,13218607067193),(2241,4186954117812408985),(2244,25543124622),(2245,942587290595264055817),(2246,34418825929),(2247,34426707134),(2248,16383207117454),(2249,4438204548649929878),(2250,31317904021),(2252,13837351070856),(2253,7084723748284552),(2255,51730597),(2256,30249664153),(2259,16935246204054),(2260,6795584262119384086),(2261,30256763537),(2262,31871062732),(2264,17209454042763),(2265,4511425704490522795),(2266,14592597373077),(2267,109204),(2268,28505354389),(2271,13449243309403679),(2273,16796194261652),(2274,33736451730),(2276,7155734524663464994),(2277,207685),(2280,7085277397200020),(2281,203557),(2282,6626779844923524),(2283,3500503712831706249),(2284,26486067365),(2285,23129574020),(2286,14596888930948),(2287,16860746438821),(2288,8811376984816277),(2289,13837351070865),(2290,203589),(2292,8423450695245967),(2293,34290130095),(2294,207629),(2295,187149),(2296,29712021682),(2297,4511927725498388),(2298,23801450149),(2299,199467),(2300,31317905573),(2301,28506688165),(2302,27432946341),(2303,30646815364),(2304,153383),(2305,28636704409),(2306,4439367835583327367),(2307,16866922817172),(2308,2365785021154450566818),(2309,48053902),(2310,2310108438563426872),(2312,1097289300864635915751974),(2313,16318115461330),(2314,49888918),(2315,49888921),(2317,12736898866825),(2318,34418833561),(2321,28368253588),(2322,7613041099483272),(2323,2364142396675182580260),(2324,23380216818196),(2325,50682516),(2326,14664681468548),(2328,28502748312),(2329,6795940444041689148),(2330,6777925769841634857),(2331,59087561),(2332,16042560671909),(2333,195413),(2334,11979107934351),(2335,1996074744839839223940),(2337,8670227180917398),(2339,109189),(2340,2292234987866716216),(2343,45956753),(2345,105108),(2346,104981),(2348,112661),(2350,10351428197436934),(2351,26267918594622),(2352,6836922120737924),(2354,115373),(2355,34426707137),(2356,13238136269226551),(2357,59085457),(2358,14595962014345),(2360,13449243309437550),(2362,4367592540483716258),(2363,34426711230),(2364,34426711199),(2365,7047339143139972),(2366,17280321821380),(2367,57772677),(2369,14592593963652),(2370,115388),(2371,13081981310101),(2372,31854512772),(2373,6777926045398511641),(2374,16455824414892),(2378,11407241090701833),(2379,55408788),(2380,41759374),(2381,28507736741),(2382,13449243309407287),(2384,6836922121267857),(2385,6623473640450640),(2386,10915477798539807),(2387,64342227),(2388,33191962760),(2390,27824827537),(2391,24467505721),(2392,14868151087752),(2394,34290130110),(2395,17626462255280),(2396,16247378249867),(2399,969825588630150713860),(2400,16313948932740),(2401,10315903189158404),(2402,4830535838628321796),(2404,9471478259026436),(2405,16455819415183),(2406,34275424434),(2407,4367909821669803170),(2408,33201667726),(2409,5263905602373962253),(2412,16447085301386),(2413,8424486196027535),(2414,3500820990655270020),(2415,7047339142091398),(2416,15828877659787),(2418,56982687),(2420,14588961942040),(2422,2310249386641485844),(2423,4367592538999445154),(2424,8316799950344868),(2425,105148),(2427,4617890167421950501),(2428,10878110986337),(2429,15414409109624),(2430,112833),(2431,15410510231673),(2432,16103756617349),(2433,17484845742713),(2434,32931145365),(2435,33199580821),(2436,4312244014325517969),(2437,8952248132759136),(2438,8949356814462480),(2439,15414409109600),(2441,7754814358917828),(2442,4511355059797308040),(2443,2292093904227692564),(2444,6062590109205036),(2445,4295322396969738382),(2446,32946890917),(2447,4582071654166348342),(2448,150285),(2449,2310249382204698132),(2450,57770644),(2451,4403829692112599091),(2453,34418825873),(2454,4042487289214214798),(2455,17474108322320),(2456,23801711241),(2457,34418826897),(2458,25547325073),(2460,14538717854997006),(2461,8424486197076111),(2463,496791068624948602080260),(2464,15419115135149),(2465,98964),(2467,13288409751681),(2468,49888915),(2469,15969947823752),(2471,53835924),(2472,185125),(2473,2003297547340237325),(2474,34410429616),(2475,2365785303046307806370),(2476,29712021674),(2477,32537422484),(2478,64346803),(2480,23660400721),(2481,32805857988),(2482,16454885153966),(2484,4600510672747176580),(2485,125603),(2487,67224277),(2488,31854776485),(2489,11564231193104),(2490,16447756654218),(2491,4620001646913542692),(2492,4620281192892877332),(2495,16448427479207),(2496,4618313341031708684),(2497,11565311006345),(2498,2208609392785905769614),(2499,32528492171),(2500,4617889755105091629),(2502,31863166629),(2503,31326309001),(2504,4406377430949944),(2505,109209),(2506,7895689151454857),(2507,32140282060),(2508,14183645102673),(2509,6803665794981521),(2510,15487834337940),(2511,7472301448931359),(2512,30252806801),(2514,3898195765886259332),(2515,32140284584),(2516,10280714513697293),(2517,31856088719),(2518,10280714513697289),(2519,1804118820294498826),(2520,16103487917711),(2521,128700),(2522,16792828277269),(2523,16447352950415),(2524,10351839440555529),(2525,12674015933009960),(2526,10492576929961482),(2527,665327331016819347974),(2528,10351222039006729),(2530,14252696503849988),(2531,10312046829900804),(2532,15421268400201),(2533,12814753958238252),(2534,12530342776463),(2535,16448428265639),(2536,10492439491008010),(2538,31320526473),(2539,16036516155014),(2540,4511930544069145),(2541,1885176834432374691853),(2542,16317580155052),(2544,5280754788997532676),(2545,31317904009),(2546,16036111405223),(2547,8211108992733351),(2548,9022546548644389),(2549,3104046132817582110),(2550,15897598187146),(2551,34150089336),(2552,8952243034583568),(2553,32123213455),(2554,24206461151824),(2555,4406374607908919),(2556,16317171196587),(2559,15419375165471),(2560,4257884090161715724),(2562,25413634697),(2565,2365585663472347163192),(2566,4006951487467509931),(2568,17482581367950),(2570,4402140558233986581),(2572,109249),(2573,15969947570841),(2574,56732355),(2575,53838509),(2576,4620672903342812822),(2578,1071859707493717662225),(2579,59091651),(2580,32808217284),(2581,605618015212231013468216),(2582,50675353),(2583,41756302),(2584,34426684087),(2585,1182384384254850135297156),(2586,17209721464010),(2587,8947705533481502),(2588,5569595510391320),(2589,15421648726624),(2590,16656067552917),(2592,22582444584),(2593,34290362002),(2594,14252096430734),(2595,25949450885),(2597,31319218341),(2598,2364576152508449184298),(2600,25952345773),(2602,3392558803611570697),(2603,2069716404444506119199),(2604,8989227815886503),(2606,26198929615380),(2608,16317849376940),(2609,16317842282664),(2610,13215383715865),(2611,13215385854016),(2612,16934844335766),(2613,2254760660663847146026),(2615,66936493),(2616,2180108711771348426797),(2617,6795940444041697372),(2618,13218598912057),(2620,32927468164),(2621,112813),(2624,10464713260568),(2625,17205419924107),(2626,31854774916),(2627,12393708110519885),(2629,64072345),(2630,7046783062809104),(2634,96277),(2636,15419100426829),(2637,63822540),(2638,17626474052791),(2639,31863169701),(2641,5921439236297348),(2645,57770669),(2646,59081389),(2647,8948667204819533),(2649,14590714915474),(2651,31869474987),(2654,34275424426),(2655,26486065813),(2657,7894587488169648),(2658,15419116187824),(2659,25279158947),(2660,34544640660),(2661,4006810749039628455),(2662,30115459248),(2664,31854774933),(2666,30645766805),(2667,61723304),(2668,14595962014396),(2669,9022547631876224),(2670,31863169707),(2675,61165731),(2678,3736100264967216262),(2684,17553581764271),(2685,34284339383),(2690,3507191623460580272700),(2691,7893279647498801),(2692,969752721797568008708),(2693,31870799048),(2694,6777925769841639991),(2696,2364575727395786742315),(2698,16313948932757),(2699,30254931601),(2700,13378874294458433)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31091,get4 s31091 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31091 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e88f4d0f8db4e1c39bfe0f88a9e7068d7e2c04d9701d84fa0e89b7a15da5969a99c2135fc0760e88a6215d4b031c39b4e0199bfe10f8f7243290728f6807613e9b7a0848aff03a800e0574a9f6ff8a9e2bf9c226ff822616b4aff10f80663dc90ca41c958e6e986f27018afe6fb80a608980e92bfc4821884a9f2669bfe0899bfe16b9c22369aa16287c0760e88575258c6f2701848238045af019843e3dc90c244190be0b0807613e86f270185a26fb848236c866216185ae0f29ba5168c5a256743e3019843e3dc90ce47590ca46a90728f690be0b08cbe01d84fa6cf8c5a2d08b4a3129c1608b829a7068a1e26689b27048d6a2588a3629e9b7aa8581663638db2369800e6fb9c2216883e1287c6f2701822e019843e3dc90c244190ca41c807613e958e03a9ba60299bee1208db20f28586198429b08b843e0198d4626e958e3768de22bf80ea0008b023648d9a3658c12287829a472919a2a7470f6d386f27018f9e1c3840e12984727069bee0298d9e0198f7243391d643290723518b4a2d58dda26d9c126de820e03882ca0b3929e6ed4a632d2899a26d9c122988f3d230dc2a2d48b4a37688c226d9c267048d7e3bc4f9f3128bae243904d1c3db4e2f2870e1a88f9e113841a7069bee25c85ee6e992370d09c0e07f833a5344f9f0198bca3dc90be43282c241c88d26e9834202881fe52d94ca5394f7301d84fa54ea2e1234c58618085f2708a7726fb48bb0839b790d3cda6587417f3178c5a2f08bc62f2844e1069c1a6fb8972a2c85f617b9ba67088ad2703834e3e7817d1c3db7a07a9b4e1c3823a2ca8b266e9813a22e844e3809c1922ec06601d84fa2d2a78a432a2e20e08d362589c111c3cc4a2eb8ccd174db4e2f08bae113841a7069bee3808db222e40772f08bae591870e602807610385d26d3844e1069c1a6fb8e0236c86a62ca88bb48d8a05174c076103980a1c396461a98c4a2eb823e33340771bc9c06174806601d9b4e42c9bb5174c70e5d096461bc9c062d285d21a984a26d3a0126de45d362681ea1bc9c06591870e3dc980a6219c1a23497423568bca62997e68b884a211c867a4329b4e6fb988241c80a68c580ea1c9883e26e9c0e705823a22e9ba61749c21626d80a6de8bae1519c1e73e8e65621cc4a1298e028d586a52d3cb4e2d5839602d8056316811e08c815142ccb4a2d582ee42c48d33678d926fb9c2211c88d1602c70e40c8f731c39c2a6028c0e5d086f27018c5e2f18fde3f6964617f9c2a1c398861a584a67068f724679c1d621cc5e2f18fda3f785fe1a7580b3128bae413470f5d096461bc9c06240870e70257437098b4a3bb56472d296463bb9c25591dbfe591852a6de564763b8b4a3b88eda637561f2d48b4e358a59d580ce1a3a855fb312831d563c0a208080e91bcc6f21c086ce7029c2670087e670394167079b7a151883220b88ce6294d67359a54d22ec5fe23f8fce22e554b3128325259cc5a2d28c4a071896554ecd36356a54e7094bb32eb8bb1541d04a05854cb0d580e151ec5027a45453514947a78a851e792547b15285228445453795a116146a19d512d61ea00850684b5433587a18d507d41e14a853a141a005507d41e78584fe78e541f142852e77f53ab4ea99f9506ca46725541735ca54d503ccf633e8e9d500ca427274afb2be9a3d4ffcb4aa1a53ef842a2d610d9dc54fac03e01281d14f9db364f7cffa6cc53d71ea87ae5b353b74ed9eae8aa8a428ad4ab732c8bc22ad8c654edd3b68b18a3e7b353b728e8a467ad53ab0ef9ac94e9c146074539b56f8ffa5705217485939a9da9f621c09fbd1b2d3a680a86c94e9e1ce552539b485a76a1bc86fa7da539303b80e22be8af32bc9aad4e3ce1616ea77290084d94e2c05e08580e93aac4763aa464b568864a64d4a973b58a954e1c9b6252530301aa57d4accc7e4c0407f01f92b14e0c05e602537721da6a94dbc8920d24b330ac8b314d9c82e8184f533538f514d8c67e984534b14aa5a51c7cc721c75293142929133bc55e33b5343386987d4cdc56a39953333fca4e14cac4829f3530fa0880f52aecc5a2ae5307021934128cc14e28c4e3b0538e39280ca0203d460b18283ca342a76144ecbee72444af3d99139026c4ae02653032fda8554bbcc1294552eb4039d6d4b9d00e8bb50873fd908521fc7ae57e448736c848621fa7a94b5c2d203b52bf3268c961ad52b3357a5860e04eab02d8ea94abe2d2826844e770529f0248291188c6229db529316481429e851a7450a642879514301b8a4207e81653e9e04a80f8f2e8114f970e99d0e80f84367f74f571b986ee82844231088f5690884561149d313d5c422749a0b2116a0c9108c4223d5842610a9d713d5c42275284368624423108843210b9d5510ec43a3d5a00e1088432805443b3e5914210e844a82d4f977f79fda1159fe93d5c41210793893d0ccba3198bca90a4eaf2b7958d37fc1460d248433b688412f4ddea77c86d67794ba38269fd21b9a1f5) (ReplayFast.packedGroup 6 0x709a3f20fda9aa0169b7a13e856e7049bb60849c1e2918b7a0f8d17242281710f6c0766f5954a6d380626ff9c1a1169b7a08483a213e856e7078d3a0f69c1226da52a291a39648892123378dd90f6c0766f58c5a2d28b56312a5368fd809629e82922c89bb6529827656543a370680766f59b4e2f08bae8cf9c1228389b60f69416a689c260e89bb50f6dc126de80626ff8c5a3129c1e29f853a9ed43a36d380766f5822e701a33e70489b60189bfe1168b4a2d7807a60b98b2458920e11982c26749bee18f838508bdb7a0e89b4e01d9bd61df822e6ed82d22eb8bca0c280626ff8b4a2f082120f6a5368fd8a122c894a50f6c0626ff9b4e08483a270680766f5877e08b9bb60b4845270493022919c1e1c1941670943a36d380766f5877e08b9bb60b48bae2f2830a0189bfe11483a211b9b7a55280766f58c5a312a3f20fd856e7048a7e7078a4657f43a31df954a0b386d270042cf2d48b562f18bca8c986c50a6c49a0f1422f2d28b562f28bae02382070c38291018c2066d380766f5822e1189bee029849270680621039b7a017856670785623178b522d28b56203820e1b1872692e90d6438916641ca52a03a9c12266a3f508bc0766f580621588c5e2d48b5608b829a1b1873a202429b01d9bd601885627029c0201d9bd61b786e26ed9122709422f01d9bd6018856670785627029b7a0819b4e701822e7098f7e0a6820e53e868a23698250a6c0766f59c060819b4e10b845e6fb9c1a36c8d6e37d422f01d9bd6018856231291220ca406301d9bd608b83b60819b4e01d9bd608b909e6ed8062103846212284926fb9c0670680a6367829a70489b64b590620b083e61c9872a8ef9c010a6c0768cf9bd508bc20601d9bd6709822e0a6840e118848a1249bee7019c1a34f8f36a5f9c1a3679b4e0299c1201a89b6377920648482c241c83e61e280ed0a6c07662b9bd508bc0766f58c4a08b9c060a69c1a35b990a0ca429b6ed80766f5822e701848a8ec9c122d782062f28bae0c08bc22eb82063728a0e6d39c1226d8b4a0b3967908bc2066d39bb601880766f58b4a2f28bae1df82d20c2822e10384621249bee70680a63678d3e3cd9d2e704a3f62668c0908bc2066d382d201d9bd62d2a3b27048b5e5ab420701d9bd699880766f5848e08b9122709820670185621be9c0908bc0766f58c4a08b9bb60819c0601d9bd6021848e2d28c429f1a3b23609c1a7049c262d78f3661484326fba4462d3420701d9bd699880766f58206312822f1588329081c0862d28b560bb8291080c08a6a6417f351841e038cd9e37640771bc9c0601d90b257e407705f9c166d380766e982060288066038899a080a7c23dc420308b817e0809bfe1bc9c0612985d1038c2026ff86f27018f4608b407705f9c1608b82026ff9b4e01989726fb841a0298f72432907201d81ea03880ea0b3899a26c9bb6704809225940776d3822e0809bfe25c9bee10680760198f7242f82c223486f245a9c0501dc17e70582026ff86f2701822e1299b4e01d868a08a94f105fc22e0809bfe1bc9c061299b4e019807613e829a6e9817e07a86726de813a0e89bee106a78e3dc43a3317a7ca4ca873e204417f6e982026ff9b4e1bc9c062f283a205f88f648d417f6d3841a6fb82026ff86f2701822e12983e23178bc61a8817ea2c902e70a43a36e982026ff86f2701822e1299b4e07f94f10a6c22e0809bfe1bc9c061299b4e0198c5e3168c4a08e89721849bee703841a3dc90be0b088d25fd85ce3d0a3d2708422f706822e22e9b4d08bdb4e019844e3dc90ce47590ca41ca3da35182026ff83e201d84fa1bc9c0608b9c160a69c220e880ea02880a66e99bee11c8dbe4dc43a32669b7a0e88a36059813a6e9823a96d43a36d389b6704899a2d290ae57e429b1bc9c066d380660809bfe351844e3dc90ca41c90ce475822e70583e201d83a2364a776298857e2409032230422f26e80ea02880a66e99bee11c93723638dd9080db4e019807613e86f2701843e3dc90be43390c20b091d64418202705822e0a69c2216886626fb858616a9c0e4ca9c1a35189ba9dd429b6d38202705822e019843e3dc90c244190ce47590ca46a907201d84fa6cf8b420f69c1a26e829a199837200043db6d38202705822e019843e3dc90ca41c8b4a36983da587839600a9bee02980ea26689b26449c110f6c63a28742036d3806610f8f724309106432907242f82c218e865e2668d7e70684826e980a208080e20f689626fb43db0b2807613e86f2701859e0f6865a1c98ce9120db4e1978482266806610f8f72432a3da0f8807613e8ab22ce8b2e07a8a3605c9b79120db4e18e865e35f9c1a70885ae08084826e9465f6d3806610f8f72432907218e80761bc9c060e8958e6e99b7a15d821203a80a66fb8d961d79c19120dc1a2b59b4e019843e3dc90c244190be0b083e201d84fa1bc9c063178b4a70885a26fb848236c80c29eb8402613874a1619a12616986a6188c6e703865e)) (q (ReplayFast.packedGroup 6 0x8478512797475f284875e1518aa11d7de021459e291bfc6fe1d79f6d382de1a80885068024dfb14e9c35372dfd637287021c19f6d372dfba1c5a049366c46e8fc4d97021a3b5363c50677d452f18ea6ee14b852a7b34d0b21e8df60958f1a95a470f36c9c5a1c34b332218b31337d1a2a65470f0aca33238041db02b81de076a42e9c1412f1a2868253c86821a28d0a23f8d8e337812e1c38362616470f1a08d8e5be412f3658e8e5728cd26188e0638096ee04b87ba1c34d970d48e8e581498f2639861363c8763424d673439035342cd8e342890a3fb868a1a089da36594ea53e8d6652094ee8668d7e3729595365d83e3668fee35994828668d960d88d7e5bc8dcb3b8a545365cfee36596f5359cfee32f8d666184d9b3fb98465c08362365c1826184d8f342890a1a2868290b832632394f2616836e5814d83200a38a2024d7f53c8af660f4d6706096f9342ccde20d8919337c6821a2890e23d8d0a1f18cdd342c8f6342a42e23d890e1a286823374d0b1a096fa24386821f68d0a3a389a5342c6821f698622438e8e342836206089da60e4d0b1a0868a53c4ceb0b287d916bd70616b97e9337d60653c83520db96fa616a5ca4624cd733d8d0a9ab4b7b4088cd5066e48e0664b4f37999552d0c2764ad4b3b2c28c8a3354a7b3d98811284d41e806a1161449e551efcc7e3d68ffa1ef8f023b5a46647449671b386d682845cf68c85ce259836e0d4975d259da320da85cd230c54646947434f085221519ff9186e8524998741173da3217383720d594cd173d54e0d694bd16ec8aa966456b18680ae2ac82360c043b33538072251430305181d9000cbe63168b4a312a8d208e82320ec80020c09b7294d8b3a29e43030c0856a02495f915acc4a2d0831d0c0c2326d0823a6e48c4a3338c5a2d583020c3809225985ba2848a7a25c84a69d59b76016841a15a8b4e5f99b9e1438cc26e2932e240819e1a5456b3128569000c3b22f98c4a08e82323168b4aa3488c228d8a7a9d5805a2ce95fa02489662668a122d082ca0c3800215ac56a0c9400325c823207a8b562d380026d29b6a1448b19000c13e01780025419065000c05e00080e617380a62c685126f44b4f129890e1a5a9ce0674b432d2a3b92cec5668fda3b21248a112a7cd46113a2e1230c3b22f98c4a08e823293f85bb2d2a47e25943df029841a03a43b308c823a07a8be63168c4a2818a722d08b3a7259b620f788c21a3868a2a79caa26d85ba0ec9a3d16ee7560168a620f29bf610d85ba5f99cb2144a51a35e9be1298ccf69ee45bb10d85ba2984a9f08e8232281868e38043df08c823a2f98b3a6d89c96a348b423168c4a29c8a063338b4e2a789b672a823208e9b6225c9bf672580723168c4a29c8a0607a8b7a72c8cde72b8e0210384920f79be1337c9726fda7560168c0a6f88566a308a1d302c13e10685124e34b7b07a8da62879be210683de72b8d62946868637e4b4f08e8be62d08c5a3128a720ec8c4a4cd83252cecbe62d0823a3168c4a29c82322818cce2d38b3a3029b5e26e9c9a2de83b22bb8ada6b694360d38ac12dec23a3168c4a29c8b79302c23a3168c4a29c8a3e2ded9ee6ab83669cc81b65e44b4f1a2868e2f98b4208e8c5a3128a7208c8a063338b4e3028b7a7294c0b2c68cc26ab83b29d5805a144a6e26f74b4f08c8a3e2d38c0a6da8cc26ab4c0b3128b7b24283252d3c9b268f4b4308e8c5a3128a7208c8a063339b926d09b8e26c8b3a1a28e666e58a3a68f4b3b69ba73206d99da2c0c3665df4a9f6729a3a4f883720d996765dba5420c04a63017aa11287cd6e1248df9258cd6e1248df5254caf664848d303d8ea23a18e9915bcd7a15b8a69230c67e09448bb993a1e11d7e04a1b4a035184c61274a470f0379d711bec7ba09d8ede7ed46f33008bee6c446e30ac8e091b7c5720b18b19184c61283946678eb8301197cc1e767465b5598e65184c44e7f845d342aa5390ecc3b25069cad173dbfa6f9841a6da45af5ff885e5b945ab68a9a263fc9a21168d0024f744b76f29cbe2d79c9d120ce0e2918e4d0f9cdbe1839c590f6c4b610e97e50ecca3e50043a3385806236490fa4518e790b3e3da254422f01880779e290f5018c5969de405b01d9bd6016941201d9bd601680860189bfe3168b522d28b563129c1a08b9c126de83a270982ce42c84966ed8a0a2d79c1e29f8a4660d842a1bb9bee700873e1b142cf0b380766f583a27099c1a7018f360189bfe1159b7a08b9c123168c4a35e9c1e29f853a29198420ec98c50b3c0766f5954a01683a27099c0602188d611a82ce1b59c010e8cb522d2a63908bcb4a01d9bd68fd805a279a5365528c5a3128a7a15ba33d016d54a0189bfe01d9bd63168b522d28c4a6d383da0b2805a70683a2116856e6de9c1e084822e704a5368fd8a7a2c8a63a56c95963b79c2508bca464c0405b01d9bd6552822e7019b4e018805a6ff43db01d9bd6552822e7019b4e0189bfe0f6805b35b8d66126829a) (ReplayFast.packedGroup 6 0x9bde9a12980e68a19d9226e8a3e5a5826e89a447b04f813a60ea145039dd92017806632f8d629fc847a851a0ee04f80a6039a2762cf8b2e08e81ea2a19f3a16d818e424904a45384fa1448a62287a065039cd629fca146764806608580e62bb8a3e55aa26a8fea066137851260c868662e40e77648216358847a83b80a69fca14604f838a0178162420907a8f2906a039a26a0cbcf3e09bc32e96040e7764892a26c8942392894603a80e609b8d561379fc28a6856642744a77649e9a0198cbe8a48aae07a84a689d8b2e08e8a860c69f3a2fc8c3a291a26a135a9b130ee28604e9d92028805e0198162420907a8f2906a4238986062a26a0d6a3fa44193812fcc0667648aae08e9f3a32f8b2e2a18bf2291925689a4bf304e9d9202881ea0178066058908241e906a423818a0d693821038e01129e29229084a68a189bb26e9a3d129e29229084a668f89b2630a26a151a3fa81944a78a48a420198aae07a805e13e84a605c854e420a0668e9a3ca354a7523d4841a89aa0ee35a84792abccbe2cfa2760858a4255f476f2908a3e8a48c3a89a46572908a4689d89e689a464b8a58c0a83b44df764a066441841a358847a83b44a7851a29213e813e15f84de8fe90f689aa3da2918fc111ccf6662d43d71eb93dd019e50a01940ef1db92e5019d6e644d96aa13e96e60cc806607a9876661a8f69279e9a39d8c4e3258a8606d988aa6c9f3aa76a26a04ea0ee60b8f2201c83d62ab40675aa97fe01988a207384e68c48d81019d2525aa84fa1959376192a1a62fc82ca019a21a1e087ae66a406710384a212284a611c9d92819a28683b80a60198a9e432907203b93922668ebd2fccbf25d053774949a15195c6a2195a1a5494d6aa22093664dd8682a1687d92fcc7aa49449c32fc89c15a5ca4228f9695611d8ae0c6584310da28560ee7567ce4f2365f8f2265c58371579709195d5a21959a155b9d6e65ee582f647991624f9925602df3a07c9e991a9c4fa1a94aaf0578aae06257ff2cda2766ab95a22b89ad939ddada6c88ea68a58e7664d57f7a4c9b195fac35255557e76ae81826ca57e363e98615d7c88e247557b060957912ec4ba67b549752a818252557431f5a2195c1c5127a656ef3aaa0ed5b9daae0609b195aace6658da2913afcb3e89d437f3af837e0da95e53afc3560d78ebe52a56978a48f3e89a563758d9b1d08bce6613ea71a35ea1469cb813e08ba29558dd636639564768b824e5da55d309395d158ede6e80e854688356373919aad587cf5a2fe560b365a3b602382fd465d0ee94e4c0779e8c0679d4c1f307a33e4658b81581c85a94e55ff5b48e465a54a9791d8a95572cee297496d9567da2639199ed561d9da24f99ed34cce462944b8b3078d322e2495f257a4e9526cf6e526512f49f912e48c556723e88fe860553b151a1c14c3c0f606d930d541cdce69b54f34039b1d53bd63624f9639532cd7a9cb549b977880942bc8be42b547b34ea7954e1cd424e148c304e88c1450c546450534b08ea675248cbf624848133d988112a7c0662a743b329183b13d4c06a3d44c5735193492aecc562ae5457180823a8f44157017815544ecc6e44e4e6b10d8e69514c832a06514304e9141512cff25154f5f0508f5d301cd723014e7f1718e7d1c6c0d61c64bfb2fe9585049c2760494ebf52b801651f4d333af865d2e1ca2a34c46678cf8b85099c2660aa97e219947935b68792670543324c893646a541f884a12a1719f192e7dae665141cb39d8b9e072541b5588b19500cac603d53e39098e5d4f7c7aa57a53c389ba052107a0e14e3d49a2da5337028a77d4cbcee26c95303369a6ca09552d7140a1a54a7e4f222aa5a1204c8aa20452531e09641445ce9603d91153a0ce8207752371f58e7930add622ef9cf925fcc2a044897d48ac3d283c520721ca735472db0e6b48e7664a471398d8b351bdc6f61c48ded46acad203d51a74689865466d19a469a0561529e11469c5421519e8d468ce465c7519b7aea08614fa27945ac1825f44a3328c8c651c8cc1648a872218651473229f21448c39e0e486d9441dd92819844e8a150fb7a6a292148a145438c52275d50c375e843683450b37e0a1921bba17542bc87e1ea87a658247431d0a12e4f08512810506721fa2fd32cc0f632ca10d259c966877a0361c0a1fd259c96681286ea8924f4f9e69c520904e873a18f4d418c0a6367a67d140c5028518532790450314185027a6504fa26904ea88a1a5413e5ee140a02140dc93224d8ac203d502f494902e40d850214da00540de01a1479ff540bd2525aa8542a384fa33e8902e791853679d502f15285328634fa38609e6e14ea20d149cfa29c4852614c9e193e8de9a819852a8694f9f5148f9e3e8850651e4fa33e7a14214c9e393e7c53614e850a78c4f739b995b11d7d41e1d74f4f7dd9f7214e9ddd3d1e11a78f853a8594e9b1429ec93a1ce8614185227e14e87778850a77b4e7b51294312a8c4fe14a9e41284e022))) (q (q (ReplayFast.packedGroup 6 0x51831107dc06289a8d860259e9a01780a2266914e420906a885840e235416f018a26a7a680a201d8d860259d92017899a0858a4205c908241a88d610384624e280a683b4077764805e266a0661518076869821210f8b9201fd0ca8f690722bf40778198546764805e266806632f807689d89e28a191062a790ca8f6914e7ce934a9a9a29501de0661518d52764805e0858a4204a81728a590828e9a2e2103910635a8255018c0a27a6807e01d80860e0a1a607da29206380a201f899a01d83827a6a1a607da29205b89fe8a18d422b5807224a806632fa71a851838a04f83ca31c822e7ce823699da2961658e1636480620e890f2414a3ca8e4a776374894a3c284563b3905908bc072444907a8fb84d105be1a67a6a27608b8a3e088807205b81723388d4241ea2868fb9f5a0b3a14507dc99a1958d4e0ec853a09fa39605b83ca07d922289d813e7ce832e851438301d807e0e0a2920f8cd7a1598c410e0c07601f80a22669e9a195838289d89fe8a183e20f9c4fa99843e30eca3964888d4e0198cbe0f2947a04ea2964d29f390e0c3e213e8522310a7c68518cfa8a189ca7ce813a0e043e30eca3964888d4e0f2a79604f813a8a5a1467ce854e9f9407701f9e9a01c80a2266806632fa0663578076869852605ba27627fa286315844243290ce8f691d6444a7767cea29608da67505bc0720888a3e964817101dde9a028807e05ba2928198076144a9ba851438307e848501dde9a028807e05ba29211ea0663578072266806632f83ca28fa27627f89fa8a1a9ba85183e28a583827ce980a01d8a150e0dc8a72380ae0e0840e112841e886a0ee4dc85f20fe875637143833859c8a723838242f82c28fb88e2136a0ee16185c211d93729e6a2561d98dc50f8d34a3aa9f3a83b841e22990be0e043cb01c93fa251416f819807226686560ec85468e59172488908a05c816e04f813a8519f3a0cb821e89d432f27f856a8a1947a8a5422f9c692d5039c45a414906a9dd80ea563a2960299f3a965a0ed01fde9a028807e869899a76480e6084827e8a4807208b42cf04f858a136a0ee161859236c846e0f29f3909fc07214e8a460f883b1039de9a869821201ca066149843e0e0a77e432800e9e2407f01fa93e01f9d927a68072028899a8a48d4e29183b28e59172484908a03984fa148a1468faa0ee09fa286038c436038427f35b84920f0819f0238319039c20e05c407f7649e9a01c80a2266a066357807e8a4847a039a276250818b11e818a8a18a9e0b390c9062c47a0198cbe358a7f2851818a05790828e9a75a1068b7283b418b07a81ee2cd9f3a2ac897219240e70858a3e9d7407f8199d9201c8a460ec854601f9172441841a422a0ee45389727ce40a37a680e686980a2062a26a8fea4da022a71e8198526916a28601b8c56432a3da444827e7cea27608da4f5063c4faa42418b0639e9a01c80a2039a1a60198cbe067a71a8518502062a2762cf81ea08b418b04f8072088827e121907a8a1a3ee06280628a5419f7a68072869806632fa066149819e432a3da4449f3a09fa72a89d427f088876e05c419f0e08c5610384128a1a0ee3589d15063c18e89d9e9a8a48a4635380e6869853a01c80a20198cbe2cf81ea08d81727ce831a420907a422813a09aa3ca8fb837a9d7872e4a484822ff8c6e9faa1468a591de3798b6a067818a8a1899283b846a0f9418b3698189067de9a869a29214e85823b898ed063de9a8a48a4635380e6869853a01c80a2088812a05ca296420a3ca0ec89ae8a18da66308582062c49e91c40a3028a26a0cb9d92039a1a6028a26a8fea06610f852624b84a67a6805e0849c8a723a2921608b92432a3da444815e7ce813604fa1460c6a9b20e68092325827e0678311028de9a039a1a6764894e062a29289d805e084806632f8b2e2a184529c6a146140813e057907a8fb908e018a2962ac9f3a0288592063445324e9e9a764805e8698212819852610f8d5e8b890ca8f69072057800e04f80ea8519812389a35a8a1418b89d805e084806632f853a3538a4605c908241e908a8f2906a423837a26184828a1a2962cb8a862ac9f3a028813a062818e161859e169a0ee895932a88684520d69381253c4a6039a6c1137c00e4e244a70399d920198cbe1298ebe8699e9a08484de89aa3fa3cf8d761498c964999896463484ba46957d137c9b22f644a77a69d920198aae8a4448726b84a504ac1728f7a795039c0e67a6806632f816289da7321db812a2bea29255f847a08c831aa4f8082819a58289a8d5e9d789ae8a184aa358987a2128acd058c23e2cf412b0399e9a0c6812a8a19d2289a84d6936412b0198a422be957e08c9f3a04e84aa9c7a26a01c8d4e04a834205890828f2983e5e4894e0d9833a561a2561a288f61218ba9129ca3e350a75d09bcd3a2918c31039dd927a6806632f84a6039a28609ba2762cf823a07a831a7ce80a2137aa2a89a44dfa4f9d9226d9d9281984de9df894313e8e65) (ReplayFast.packedGroup 6 0x167809611a815e1a2868e611415f1678096018846a0578682124848a2c681fa077a5e605a41df0569e927a3a7023919b31057e5e60188096084876e11689a611a859e05a84a6085831a11a815e0fd846a077822e2cf8b364d289fa16f936e16c8fd62218259129ce9619b83032cda3b20774257223866e3f8a3b293e41d38f88325025c1d2276846a0188132074a5e21a2821226981fa05a80960c6825690d82ee4db85a9095c06204c81d2978876e269816a15a8256380897a47e8d6a60399327d3409712984de025a71e0c08661074c06204c846a127876e17a8b1a9f981d2084821621e8592165476f018876704c875b93382111d5d49e52945ab16a86db5b496be40296cd16ac2ca0dba61d062cd2624d911606244d31a38131032cdbe10080ca00fa79e11a8eaa0e580621348dbe10080ca00da79e359940e2638df616a87c61cf875a4408ef20a486d9188dea233744d33c7a412a10910227789f613440cf36f86229e784022218f1e0338fde3188e2a9c2472f08489a67a884da9f288f616a46637eaa205096c25a921462b36e8ac5172c8f6129812d167c13201844df13790ba83044df137841aa2aa039137dd121059d69129c4a6137a20a105a0550c0c302898830216745b316c8629164c5ca16446577cb841e7b7464b782841e7a345bf0169bae16d9bf116cc5be7bc85b27be45bf17285be829462b7caa0da16da139184dffe7f885b67b744df13784a516ac5aa181e056744845e80e45ab16a84461129d89170c87e42b87b259a45ab882844e75a45a389fa13e1719f2d137c432107a03911ec1f20839cf508bc4de08b847a83a41df0c0a2720779e91167ca3e7a4422f137822e10da27a2919e8d15ac56a18445977cc9dd21519edd164e04e89385467a044070fe83fe00ca7d9074c1d283a43130c485ee335840515ac56a1078436744458b95487d515ae056762841a83944df8979d8210da0dd136c3a232da93a3f98bbaa6544d33bb8d89129e0e67f8844a83041df28fa261074de1e1519fe102fce3a05181d202f80c62b09d02077449f15f94190f7e27281485467a243038968a4228e9e85074c3020748ac22f79d0109bc3de07bd39a4039002571413b04e81ee09b43cb29183c9121e56e084448379281f27c1447b2919e1d11bcdb61f5446b018846a95b813111ac0629428211116cd6e09544579308341114c03213d444336d8e510f7d55e5568ff255541734ff8eed04cc1320f79b1a4049b3105adabe6ab900a6b0400705a800605c43df40594f10e8cbc63178fd90e0cffe5f7411f44c811d0cbc4d648340eb01780e90c4c8aea4e42cf16a85a24f9900e6ce428f55495b240395b509fe9aa0c6422f7389d8e2919d81088e7e218a95bd085c216651413304c9a15085d9364029941084e7de981a5fe6ce42030898e3507ed5a256d900a56c41f7181891d076c47e249418b24c91a905fce1a15585ea8d98f665038e5d058ce12148903d057c54e17a869904ac23e1808ab25158a1a1a8889207641171519e99018e5e601840e713ea3b5028c61e234409727f816101fc84a01dcaf62be40673ab957d018c06289a807601984d60804077018a26a0198076025807e869a5121409e9a0288066018a26a35d8076025a512851813e764807e86982124af805e266811689d89e28a1815e42080e634fa29a41f8329045c0667648076018a26a025807e869818a7a682120288d764af805e266811605f910e484a28604a9082378832a41a907e4e2a28228280a6886846683b418b1038a0905fdd927a6807e8698212018a26a01d80960178066028899a045910e04a908241a938a0298a0a11ba0ed04ac15e04d813e198a146161983501fc06289a807601985668cf40777a69d92017806289a806635d80a2266a06601da1a6149821210f807e819a2e2356a29a41fa40e6864117017a3da41c84de05740778199e9a764805e35d899a0458076085a27606289e2351a285045e066144a7f285140777a6847a819805e057908241ea3a641aa3ee2a7a28601d9f3a25c83de83b40779fca1467a6a216285840e095a295019c06289a80a22669e9a8a4806627b89e6022a71e195a27601d812a869822255f81160fd412b12383f501de2868a4a2767a6a066151812a83b807616098c101ddc8a72380767ce823211d85f24dca79aa5182b2371412b107817e9a8a1e501dc54601b8d3a07e88c204a841e5bba295019e292018a26a24b80a22669e9a764805e01d83920258d8694d92be019a1a6084853a07d9f3a08ba276278a2861168d3a418a0ee030832a0a3814615ea33d08bdd927a680a2018a26a8a48076019a1a614e81f67ce821236180964afa5360e4805e24b899a2908172420906a235a33e103857a4e28146027828e0ca4067028806289a9e9a01d806605bc4fa8cf4067018a26a7a680a201d8d8602592be764899a0198cbe7229c8e05ba276278a28634e81f67ce934a8a5822e8518e6a83b84620fd422f15385e6)) (q (ReplayFast.packedGroup 6 0x134966516fc78e59345ab58ca2fd168cc26958459f1ee9555134c7ba68844b3a2e8f85089c24a3fb8c8e20b83da04182266899a22599824e5d8834605e8f0612c9a0632184810add5d259a42270f6810620b82b608944b331f8125089c3da041882e092a8cd086c35212c420b08289d27b6420b089820a0869cd5121d55e1219559116c45a086822673744873d6848512cc99655544875658bfa52443db20b90210cfd47622a88120aee7e60d242b70d187d632388323d9848251d9d6222a8cb21938f4291b84d20ae82b60d28a2a3ea924a015831e02384b238083d90b6c7f628c424b22f8a4e16782da092833e1688c2a12145a30b685a220c9621168c8323e3448720c98f10cfc33e092c2da09288be3fb93d6121837e9358b2632185b223282523bb99321a184da1f88e020938e0688c44873fb82da32f88324d397110b6c8be16f82da0cf8c2a408433f32388be12090210b6c5be22f8c8e0b69cfa2c98c8692985aa2ee82462de825244c8b9612142db172817a1e088be09284fa3fb881639985a23208e461f585b275d83560b697ca3b6833d172c5be22f8c8e1728b26321a4a616a82520918b7a44c8b96079860243f45cb16fa4d622f824a3fb85a240885b243f8e720d5977e5f28eda679925e49b919246f88960ea97a2a8b97a916fc8be13e859e32385be05e87820df85de13485c9177c482172d5ba0da96d516fd1360df45b357980165b345ab3238a222c291ba3be8b7a3ef8bb1168d7920059abd167c8be3e6902115acee2a12424b09288be29344db0d597c9092db3222f90220928fee11f44833d988aa51d8f422ae834911fd6d23238cae32f9ac211f834605e8f069ec9b0a2d28a5511fd7ce0609ac1092c47e22f87ae20c98ee134848209244d33d98c8a30a88aa0d182160d28f4251d87d6296a7e64928e79092cf66322824a73e8b26091a4a62eb8bba8d8825244c9146121c1e6180a3d5120cc1673e824911fc8be408427f217878e2b941ff09396465d4975a5d58f5a07f41f707d827d03bcf5a3c080ee4ba447718b910a6a7445b752820e79144535a296b6906969d07fca9607f43a33209a9d092c24a08043132fd8ed631f938d0c2c8622b941f73c081f692f427f59c966e5978f5a92f90ee07f425773790e274e424b0daa871085cc8e90a8bbe3334203536835652b41ff31faa0907dd27e47c92ed077c1de0da835e57a41df52a835653541db0d594de1ef94d905ad49651f412b20e862d02dcc7e3b58bf649840a33898556177820239740630188097025812a04c8212114a4cd025c12a02580a207d81fe02d81da11d8eaa0f89c525ae81de1a4855626994c2303816a16884da112874a50741df07f812a07d81da11d81de08441db07f81f604a81da714821636d8c0d085c12a07f81f60769c5a36f9c520289ea2652898e088864612041f704c812a07d85f650c839619d81fe02d831208441ff028825607e41f71678131076c13204a81da02881fe07e40cf01995a1028c0a2085812a02580ce08481320e88cb61a2867e7a886220ff8c5233d93e105ae05e7b785c67ff40cf04c80a2085812a03382127a88f4d033c12a07d8216025827e1b740a304a809608580a204c8dbe38685f63a796021a280ce2c38e65028c12a085816a0258e1a1b78d7a0c2845a09280a2303424b36f8ea27168249116c16a53286dd05acdbe18381690c2c12a0858096386891e36f90b61879039085c4d2085422f01a9385085c12a0858309028cdbe0e58e96028421711f824104ac12a04c417f9cc9a6e6ab8ada6b6412b16a84861168766025817e1a6855615989a69d3821607e822e15a85ca04a417f02584861a08e661d9845a3868e5e33d960228882122c68d7a08585aa07e817e0c0cc9a196417f32d8ab2299830205f8bc625645ab11680961d984861a2919d164cd7a396445b0848096167866e1d99342180867e19d888e3a58e9216489a611681f9167d75e0844593386839235e88d10c0c302184851207c9ef90c0de1e6e29dd205f830104ac5b204a821e4f0445b11681f208b44df02188d5129c93224d9401127c022944447b326a64911ac03296f430b249813109fcd7a09f404f2f2830900ac02a0138291047c082047445b1959ef1114cdb63ea416b05a8f15110cdbe970a5b1080ccf633e845210041ff3f2820207f9f050c0c5b678c425b021a8f103ac0a603a425711e9dd207f9ce108bc64a787415f38e8ea63c5a7e618a40cb0eba3b633ea601025c06211a8096032846212781321a08212110a4cd032c46a01880ca05781321a29845057c0ca025806211a815e127416b36da6fd057c5de04c936208b8211032c0ca025806211a8132084815e326825a17d8255057c0ca018821204c809605a815e096c22ea18a79d08bccb60e8a766188415f11a85f617b85f219b8a4a0c040cb11a8096018849e177869a1a8815e32d81de1cb89ea36f80ce1008aaa00789da0328b3d077ceaa7a89c51057c2120184097) (ReplayFast.packedGroup 6 0x3d68ff23b5a8e6474459f0a8885e6d9a37d15ac2a244ba37d0c2cc020c24547245920d136cf060fb88568d444d349aa8650c8c32275341bb15c858213b8e59062c0f606e8d020624383a1b900a0e043db0f6a219131e67247644bb2ba99fd12cdcee79f845e7b044af13a8d81121c79a360447f22a82b911dc90e83d446f79f8f367b542bb51d82ba25d446b1ee84ad114c40e170444395785a902dcff202d43133fc83110f6c8f255943a300e90310dfc60e110433700ea5e5011c0462e142df10d90610b6c70e9f241cf5058c3506fc1ce03d81bd0b3c68a1a38625025c096869429f2e79b390a5cfee025428f14ba6ee54e9e5d09bca122a88e09089de42151a009086c3624a842170e7839a204420322ca42d07fd7fa44f991907dc37257b41db79fa19614ea24104ac2a227040d722d8e960738a4900ec82e0359a2207d80d600e8e8e13640d707d803a08582023d88ad6999a4d63a3812a035959a5d8824e67b966667681da68199fe0a591b23ca8335035c1f600e82163bb8e8e03581fe403801625b87ae11ba24907fc1f600e8e8e5b481fe00e8e8e035812a11f420307d803a3a3a8ce00e8e8e0df41ff0d5829d07dcc8e035812a12040df79780de87041df2ca8cd9076da0609d966505adca67318a466e740df291a1b5035c0de00e881604a80d608088369b78b1a6cd8e8e6af9b323d68c823919b0664c96ce3e4a4760ea40df00e881604a80d69b79b36037816a6c140df3a380dd05ad61e6cc40d720b82ce00ea6de07d812a32f80d645a93a9035c1f600e8e8e035812a32f881605aa4d607f91f607780b203b416b05a9596076848507dcc8e00e918a2ef8342086831e09a81b29998c2204a8c1613188163bb81f64ea82ce6ce8ea63b6a2be8b79ed64728a4612c41f70b3803a4628bbe90a883a3058e8e205822607d9a25089c03a4628bbe086a42a20e8c1604a881611d803a3d8918a2ef834208ea42a3a3812a1eb883244d87ea63b8e6648d421b00e918a2efa42a20e8c2204a8c8e30584c63a380d620595963bb826e1219eee8af82de38b893e18b93a9080d3e668841df0b3824e5f340d720b803a3a380d5037d69a323918a3058c221318eee5ac968624f95ca8af40d704a803a077a6de03599f220c8f623349a2e6298ad66778e460568201035c03a9b781de04a88323d88cd2629959a2b580d6596966e59796560568d31035c03a3238f622b581de9b7959a3bb8832629812a33484c607a88160d480de086815a39180d644d96321f58c05086d3aa3fc8601037c1ea67d9a0e678976a037893e11a9da1080d59a2949a09077c1ea00e836a9b7820207796de5ac91365b691e659242030b6803a9b7812a20c8cd23bb91f608080b23998eda03ba2daa5783bd080c7ae5b88f02114412b00e8c8a90e803a995882e04a955204a94a6086812a08081de00594d1086c12a0a3803a4628c16086834604a8eee7bb8225086c12a08642df55c956e18b9575086c03a4628c16565881656e95b21ef95b504ac21a599812a086803a661835e57942db0b696de40396e10b6d0023fe96d904ac21a0d7881600e95e64628bbe305a42a5b496d65ab812a5b3429f5f3900e5f242271f5a55e892421b086836aa32421b00ea31a3d8918a2c28c16086834605e829e0da9a2267699fe68184d23c18ca2268421b00e918a2efa42a20e8bea0da9a2268a84d22b99a25085c03a9b740d75d594be5d4975a15a976900ec03a085882e0f68106599403b085882e3fb8cbe00e84ba0e8803b00e8c860b7821620b82260358fee0b6403b085882e3fb8cbe00e859e0cc8219167c03a0e8c21620b83da32384825d842db0b29a2268185ca12b40b331f83a100ec2ca0858c8e20b82260358fee32b90220b6859e3059246a0ea46e048803a02c8efe3ee8f1e3c68f1216aa6b65fa826a8a893fe3b2895d167c2de0b2821620b82260358fee1689556565859e12b45a30d482db08982ca0b6821620b976112bcc1231f85a10b7c21620b9a250b6cc8e91b8469085c2da16f882e0898a4e408821616c42db32385be0b78c86089a4d639b823e1c8aa2e184835632388320b697110b7c2ca18483560f5861e16fa4d608980d63fb82de12b826a5f2977e5ea97929768ba62d944af08985be93582de93686120d5896e3bb977e5ea979209d9fc50b7c6120d582ca20b85be93582260359cfa9298bbe09a8082941985e25b82ca0f590223fb97ca0b784ae05e421722a82150b7c29e30482dd187c35618497cd0b7c2de21a8731184c5be089821620b88aa40845bf16f83da041837d16cc5b25b445bf0f68106323822611aa46e12045a309d83aa4288125136c4da5b342db32b8b4a19982da1d740bb391979102cc0b202ea34d11ac46a00f8bcd11acbce11a801e00e80ae1154237489863e42a41e392a81e1085c34a08d8215092c7ba16f422720b82261df824a688a8ea16885c9180d9fa5879a9d167c59e52445f3657966d17bd672177c78a65845cb)))) (q (q (q (ReplayFast.packedGroup 6 0x57a95da57c947e3c08ffe2bd8c72416446b31c8c6e6a743cf03c9791088c222569438303c957d088c22255e94cd0c2d7c20609ab50b9c35a18042a70d89eed07fcac62b2898a3c541bb3c08ff297640dba5680d9069d4ae0c294a9068c04212b412b1709545036c1fe151882a0e0812a151882a036868a979a456a3d81a221b87c68f8a6b2247825e1cf84ee3fb87fe172808202385828d691ed068c54604a80da20aa5e606e8622a3d8c9631a8c4a311a45609a868aa63877e1f682ca23a82a609e82e60bb82f68ea82423c984ea01581a20318be63bfa60e8f8883a0fb864a0f3846a6c99afe69da87637381a511ac3523d68ff266a9ab269c8fb26b741bb915882a979868a1519d868b987da33f88ea23581b9036c0da23d88fa21b887aa558c9a04a854620a861e0c643ef5ef97c65f089225e943535f9856a19140db15183ee1f1948204aa95632683ee1f184e6325846a36d83525ef97c65f08ff203643530fb846a36d812aa558c9a1f18352139d6c25b18612139446b0fb87c6a558c9a325812a3fb84e619380db5ef94ce5f097a60368469139d6c257881825a443efa558c9a04a854620a83ee172812e9a343ef151812aa55882a8f886aa1df83ee139891e084859e1f685565f044e7325877e3fb890e167972653397c613997c1167cc9a325864a5f98862176859e191d9aa24899910fbe956326812a15186460fb87d9191cfee5b9461f1888cea187462326385c9187c62257897265ef94ce5f197c25cfa19a3fc861d188c26a1df864a0f3864a09a877e1f6a19a0bd8eee018862266b9ab66c99afe0a89232a1d8bf62db462319286223dd82223fc864666a9c3a71383d2a65a0b9188c56a18899a90f3db2e5b299b26caa19a3c187366c083ce44a435327682120d4464f04a8fee27683530b2a5f60d49579192d93a652a8ad18ac3fe0fe8d0e480462398581829769a9d184cfee3fc8db65b2460f5f085db6ad81826c945cb5f896f5139c61e5cf412b20a854604a8383139866e21ca6b20e0989511de69e0e0e3aa023857104ac1fe04a430b52394b25229596216892107fc882a1681fd04ac30a20a812a21b85da11d838217287c697d89da0db88be03c94c511dc5da0c2812a1f1886e20a8f667618db643fa9061ae890e11d86030db94d1176c35a0c245ab03c983d0c2c12a1f196d204a830a1f195e50c2c82a04a886e1f1877e16a83620c285cb1a2901e247430b52c94aa0c2948916ac82a04a886e1f18f667618db643fa9061ae890ea40847791587fe0078082446412b04a82ca07fc5461f6412b05e812a1df847616aa456a3d826a32581fe5f797b225ba62e5f541ff084a8f6325a45609a854607f986e4ad985507fc5461f6a8f632586f231a8c4a311868a20aa98e91585461df88ea0a982e60bb82f68ea82520908f2613a8ad645e8cc603191da4788be644991f23bf873607f994d16ac12a11d85aa0e0812a16a847618345ab11d877e16a94da57b97de8668f0e5f589da5ec896e5e68c6e16bcaf641645ab15185aa1df87da86686f216b836216fd5be7bb99c676da54911dc54620a9d8611d868a979a4568b98cfea6a81b911ddd8621e84763fba4ee3c4a2e6915447721e8f66151866a11d94da5cc95ee5c083d2866896e16f8eee243a10911dc54611d85ab0d894f911dc87a3d9866a1f6a19a16b88560f4847616a45af0d8952516aceee16f9eee215922904ac12a05e455704b890e23d854620aa19a9158eee94382ee0bd827a155854e0188f7a0c98c4a8f8a9961b1897a4ab8f7e4fb412b04a85461f6812e276868a24388f6151882a1dfa19a3bb83ee0848602915a50e0bb82f609e85560188f7a0c98c4a8f8a9961aa86c6167897a25b93ed0fbc82a76189be09e831904ac5460fb87daa3d8c963128c46915882aa63a5e6151877e23a82a60b982ee0bd827a8ea825209084ea2b585aa3c9917a06880c62f98efe05e812a9c8986104ae7ee04a8ff616b896e5eb97961c7978116bcff63d68c76217856a49c8bee64b412b6a397da6c59aca04a9af116add86a218b2ea3481a10fbc3ee3e685461df87da86689da16a85ae17685ca60145db3fda53a49f91f217696fe0d894f516ac77e16a85ca5d1836254f45cb3fd8c763008f023b68dee416923e583a4be1728af60d89739172d51621894b916acff61df85aa18485ca187ceee1df856a216864625ba1aa23ea1c9184d52215a94d516acf0e3fd8c7630085a216a8dae37b905a48f8af6583a37e5c845ab2168ae5168cf0e3fd8c765659eee24892b2168905a217885a28e97210fbc5461df87da86689da16a8c766188c024028d7e33191e247c83ee5ba836253845ab27685aa98f86020e0860f0d88221180c5c218083625f646033b68f064558af60d8979d170d4de570952a565a54a411917516ac9da20a887a3d9866a2478fee05e85aa17085be172c3625cb45c33c185be36b895245545bf3bb83d2191836225ba0b916ad59646195b1168cf02) (ReplayFast.packedGroup 6 0xa8c50283f9e5d092c10a347804a047a1da09284f506fcf9e15e810906ec0f624b893626a419b00b805234b81be94c41770ce8f5d047c57e558810b11181266298376042811e06e95124178545049c11e04281ba1118126544836ea169629049c126047c10a11197120d8950d042c10a9c9962204784460d69711047c10a325811e97e98a5047c10a06e84460dc962a4b492ce22a8199042c44663b8c766368bee3b8810a62983720d9881a04782a2573834658482ce09aa4a658584462c688aa51d834a39c817606d961a131a90d0b3c78211183660dc95ce2fb911e1aa833d0a8d8ee04298a663684460d98ee25c484460dc8366417811f06e84462c6935e4d6962a5c68a8e43198ca1c798bd042d8ee6368ee2042811e06e84466368bee2c6882e69498ca1c798be0c6847a09a98d22d3a451047c10a0478b32221882ea5e90fe1f0837d047c10a63b98da04781ea63a817a0a88ee21118bee2d18c9e2c6878e9348f0648f924e9c892b247191ea26784d1047e1ae5c4410b63681ba1118b1a042962a63d835a09d971a4ad8429042ceee63698ee0b3a4620c4810a0e7802a047431363692d28dc86fa4d542cf22084e658884462fb835a3f18de669491de12b410b636844604296120d6970e049c82e11f410b1118c762c6810a9b484e63c18126588410b2c684460c4a7ea2b5810a13992b609aa685042c6260b381090c4cb1a47791e237991f20ea8311139e632111442b220989d0a2c7ba3b6923906ec28a62981baa0c98d90a2c1ba63684460dc8366139828a10a44e7139913657344e706ea726636442b9c996110a2c44663b8c763d6922649e916e0a292e6589428b1118c7606e98daa458eca42941bb11181ba629828a13991360dc842a58444e70a284e606e98a69f584450a2d8ee0a284e65c581ba629844616bcbee31b80ed168c62e23689210a2d8ee0a2913606e98a611191e60dd95010a2e42e20e91c244d81ba62998ee3d691e63e6930e94c81b61118b1a4d198726248a8e0a2988d151d8a611183720dd9485139c1ba629836611144db3d68ede2fb8c6e49e927e379916e47c9f361bd8f8912bc4462c69712630890612b44d320b84462fb8b5a2c698ba5439a5211e98c212be90e633447b23a897d0c4d17658941bb63a98ee3e6844632f901e11e826a43a831206e883a2058a2511ec44632f88be2c680f211e98c111ae69206f8349111c412639442b47998ed109cb324074413323803a0c943fb00e847d0fbdcee786844e7b043d39f49be90e0dcca6e843530d49dca1529ee10d4c54214f9dd50c2ddfe78b844a78d42f3152a1c10b9c522847424b17a85e650c422b834a192104842610aa04675e941288c41a73b789d5036d9a25b3400b20d800901fcc922e0400b002868a036a4caa62407701d807e56841a30e095b101dc076069418391e93ea3a0412b3048129002c83694281a2060800a22097c9069caf269b41a306881826c641a3060836256c418306082120608836036800a3fb93f1060e83e002888222f838203c9aae0d8979104be61e0b9875504ac7ba2b9411f0e4a6d6508400ba56800902ce0d674d84467fc400b0028c96a55400b02c8836036800a04a866e40782122469366047412b0028836036901e249411f20e89da04784e6060a5f5047c11e97c824a04a836225b84ae5d28b425ec412b069835a536411f0688129002c83603697b615188fe1a0866e02c88360c691320fe811e8dc8b9604b8eee03689da7618f6649aa97a8b9825e015854e25e8ec23b180923fa82f20d29d622aca696002807e176993208a42f33bba5f657d822aa1d82a70a9896d08ad0c288c4223223901d060c1820c2421fa1d932e6be40b320d80da02c8682a62418392f927e47c821e060973e45d97a5087d97e45d9a9d068c46a0d8896e0688f5a08797465e597ae3c38af6222421f3d68c0292f8f0249f927247c8af637b878e5ce41a35f6974e5e78f061e385ad04ad5967bb846a3bb812a52e94d6537878e168412b2fb812a3d685c249e9286379916e47a8b623e08cc628e958209f953104acbee55195c254a82a24ad878ea0a84d902cc0daa28a85a86689da20d854604b81a2084901e246883a02c812a0d88352183412b3bb896e89287b61e1974502cc21208880b204a41a304b80daa28a85a276a88e20d8cb67618f6621e839e8be862a202a456153827a8b9a88633f8d0e349897a95a81a213481020bc8b3e002807e17683d2087822a737400b1c6800904ad4fa56f95aa5369542549879e30085bd02cc0b27bb959604a8bee3d685c249e927e4a18de645b91f247a8b623e0a7ea28e94ea560a46a54c435318885da0fb835219245db1ed878666a45c394ea4be54f412b04a94fd068c1a23db805620186c252644d3202880649a949a71086c213482ae90243d353383d2569459f1059d1d15ae08e88d844676f455799795b1151c0da9a043d354d951a1e783d2215a0c513bcbb62f7830d139d7e65f144af)) (q (ReplayFast.packedGroup 6 0x103800a582882e0028126876882e103800a18c8e669d08222102843aa6183fd102c63221942230028e669d0882e244822224942e323aa3b50abe1da04941a71e187b66564123150854a781404748586ca09787fe48586ca8b9825e048802e00a82ae0158d1a3438cfe2f5a93600b8c9a0114123a45802e00a92161b2a2e63da825e0ab805610a933e0b882aa3438cfe09a8c8e326811e1fe84ea01484f2042840a876963605e80ba0d98362567891a3fb81a21a382462b589ce9fa91de379a4524078d0a04881a5068cfee068442b2f58bca319814e047441b21f90ae60843db303902a259421f00e821d0f3e69244d86c620441f307c9f150f0c05a71585066e743ab82885127b5439f7b0a08e144a16102cc0b20e7842e167439f75f841a812439b23f88ee00281260e683970e5850e5c14397819851a7864117045a066786854a82641170e581168a4439715083950e6c8fe23b863a0028126790a00a14f8aa50e5c53e7b3437f81e853e7ac42df26d82dd0c4c3120dfa1d61bba23d0dfc3121c186d287c43137f39f9e1b59fb105dcd9e05d424b8db8eed02ec0ba5f340cf0f397c9019c0660338ae22ba9aad019dada0198af66a4421b84da2421489e7d066c51281240f715d810900ac0f6066802a4f24217465908500ac19a03d802a09280f6066821a4b687ba00a8cbe0e4839e4f4a6d63b6835a4c2821640993da7398816924421b03d819a00a8d2a341821a0c48eea90b883aa4593b24f4837e08593d90dfc4da92f431303d819a0928029086c19a03d802a086824b40293d1086c0f6066930a00a824e08640ef31d8c0203b4237a45959506ec9da042419b00a836603d802a06e945e092881a32f8d220e68396345839e4c6937a204819a40a8e9e0c4884e194883244d810a08d8179092c02a0d9931a228a42e99a8372092431306e8d2a0e48d060e7877e1ea87ae25986fe3bd8b7e4b292f50b3c2b21de424b0dd928d075c2aa0a1984a8e896a506ec02a404901651b419b0e6839e204946500ac39a0e7819a075802a06e88124c441bb511801650f402b066803a04181d603d83920e7a6d600a86ca1f58106092835606e424b0418d060d192c20da929630f8c8618641d703d84124ee402b34a8d063bd802a44841bb4bd80164bf419b10480f64ee944e075944e06e863a03d93ba06694462068ffa3d688e6452960e329943d075c852211931244d939506ec1ba50d41c73d5a6f27db41bb00e8189066c7ae50f418b0e68392a6382c604241231e18f9503dc82e0e6839e20080f604841830b1812503dc182002812634a8392341839e23f88f603d86ca2088ef6511a19a4d992fe0d69325060cd2a0e48d060e7812223d86ca3bd88fe9b741230028126348839a0e48d06397902d03dc00a049839a0e4839e0a5a06687aa14641386ce13f88f60f640d7a378109014c02e0e6a5b9012e6e206f403f20c810900bc03e012802e24b92caa13805254793bd014c02e24b92ca00f981e00b892e4b2803e01292a500fd982012803e00b80f624b92caa0ea84e2efa55a111404ba0c802d00fcfee8aba6de00bc04a00b9462403945900bc1d603d8052035a6663a3802e00f8c8e33281223408d1237c804a3498ee624ba2d6771a2be26d84ae4aa40d7014804a22f950a408404b51881d601280d6501805203d8d1e3408c8a2808b0a397800a2de40d701481ba035804a0148d263408ee634793ae396800a40693528b640d70128fee501842a014404b28d805200e8d263408ee600b8d1e396804a4f1800a04993528a39eca09285320f0867686f404b28d93c63408d1e396805200e8d263b9804a00281264d484f68a3a1661469ec9014c0524f19462071937e062943a06080526418d263408ee603d892e3478e5a40c945a50981d65018c02005a2be8b68a3a331931e47880d606691f251a944a4bc41c751885863478d120718e9e0149032340818a396945a6418d263b980f624b801607594064c7a2be8b68a3a8b28ab24a741c750c80f607181b628b41c750e83764ae418b3478d027b98e5e38f943a014990600b8936326837e0718ad6075818a50a94724f3913a49baa31062c052641943a0608c0233191de379946250993f666290dd060cc6e31d942d014c00a51880528ac9351014c0520028d1e3408e5e8ab802e34b804a11e901e06284f60b3868e24283a9014c00a3478d0239794628ab8052407a2b24d48479014d9760028d1e3408e5e518a2ae3498d2e4d4847a01484a640d9116060a7e63f382ce24282b9014c00a0128d1e3408e5e34980f601483120b384f63a59d8643f86c50c4cb3e8ab800a3478d02397802e518935211e892e34488fe242824a0f08962310a696a0da42a0c4447b3498d023b981d68b6444711e844512bc36a4b8447b11e824e49d447b4be93210a8c2a24b544475108b124c5442b2ce80f50eac3c2092437f03d892e24d8c9a989433f21da6b10c4e7fe4a698e24b142cf002812600b8d028ff875d) (ReplayFast.packedGroup 6 0x79642df35082dd0a5de6a77d86ee7b541bb7e3a17e1bba1c9036c03a1108c0e08640d706e8c52036847e579835e5b580d622a803e16e8296487834a06d8ec50a5c0da06e8c8e0f380cd06ec1ba0a543cf00285c106ec0da06e429711f95e60d784825b540db036829620b96650a5c35e5b580da00e80ce11f95e60a591ae13e42970d796d611f95e622a829651d834a13f81b629e8ec60f34297036803a17640db10480da0ae903201840db0ae847e579835e5b588be76a829697980d90aec47e579835e5b5881614396d2207966621d82b9176d4a616cc376033450f5b4800a206966511fc47e599833216c447f22f835e5b59a521af86da036435f11f9666143835e57945d30d980cd143c12611f966640185d244d817a927884658b96d2581928a4568782479881a5ab88e6325863e14345d311f85c359984fb0dd94a511fd6d269481263fd8cbe22f80d90d7d6ce22f90020d7824e52940f367b80f2688404b13e804911dc4fa11f43fb13e83f9042c47604245bf13e9609002c00a042448713e84850aec4fa0ae415f13e815d101c4fa10140bf13e80bd16ac4fa209459f13e9635163c4fa307458713e93e1160c4fa5c2457f13e8d9515ec4fa8ca457713e8d9915cc4fa61f456b13e98ad159c4fa8fc456313ea8950edc4fa0ed455f13e993d156c4fa38e455313e8f49153c4fa16345476258109150e4ca042451713ea9a1143e8f6042450313ea6e913fc4fa9f944f713ea6e113ac4fa42744e713e8e41136c4fa29a44d313e89c9131c4fa8ef44af3958109129c4fa8bc447b159810911cc4fa8ff44571588109113c55e0424447156810910ec54e042442f15481090ebc4fa0eb442b13e8695109c4fa1a6440b13e869d0ffc67204243ef13e84f50f8c58204243df15c81090e6c686042436b13a81090d1c2be260412710480cf6c780ce00281260da83450e5c296886436b20b80cd0d1c8220339a620a597f6033c34605e839a04c9b1e685881a0da9b22033810a6c6903200597ba20c88aa89543476c79a160e5836a0d19b210e6c36a6c880ce0429a1620fa8de64d436b3e6902a685836a6c7881a018436b00f80cf685839a5ee836a228a42e99a80cd0e6da166c680166c7436b6859b1e0da91360e5436b6859b1e0da83975ee80166c6436b6859b1e207993605e883e13eaa0e1e08be20da40cf03396bd0dadb226859b1e30385d1033c36a56840b702d80ce2939031033c2aa640a34240740b70e58fee5d8800a04980ce5ee810646097d25ea97ca5f38f5a2fd80b69ce826a208968102dc00a049817a208878e02d40cf32f83965d88fee69480cd0e5c39622f810640c439722f8a4e40a430b0d5977d099dd92751851a73b41af01081ad032c2968a4404b032804900bc02e099430700b84550b8c02e2a6428b00ba4c109fc02e765422700b8de9088c02e95041ff00b9179015c02e01541df00281261d7890a060d6a27d48516089417f3c08f5a2088289028c0a21f3817d028c1820289861060c18205f87c605e4183028a726060985a61381068d08bf6619986a09f96f9060c0a232fa88222f9a5216a417f20b831a20ba19a694827a104a99a0c98c520028e661a3960a02881263bb817e246811621e898d05fc00a1a3960a05f8e6648180a204988fe4078806a21a56a9ba936210986c625e8ec64668b16469933d05fc00a399811d028c1820288fee05f8212a18895a761a60e95441832a480a305f882e060867e10380a207f87c624380627649c8a7238c26077a996380984283b41ff028817e20b818219f840e002812658282220c183a618140a30c281fe05f882e060800a0498396028890e23f9c820e9a7262719a520c98412399901e3bb8c523fa933e4d8812215282e10e5c40e0dfc00a61140a310383ee0e5811614f9d1e80284360289ff10c2c82e060840e0028126a25a9ae0c1987e04543071038e021b8a4d6a6b897a060800aa25817e20b867e049890e23f82fe8f1a2e62f28bd60c195622728e3a091a88a8f88b2211c901d0c1c00a61f41ff05f882e060840e00281260c1890e582919a07f851a14fa002746a03e028842e7fa430700281267b0854a14fa2d29b8a08d05fc82e1c2800a05f9a5239942e310c9df907fc40e7a39e1279c850e105830a0289e2105fc18208f9fa220ba5e6002812620b818208f837e0ab867e5588e3a0b888fe08c8112103817e07f8aca2b193623ef8bb62f78426380830646688065c7a60a4cf800a04996364688aee6a042af0ab83dd0dfc1820c0c00a99842e3060811208f882e002812633682e2998840e380811646682960ab8cc25419b190b8c18208f8cda20b891a00283e20b682e20c08e260e6887a08442e320ba2e90b6c00a39942af0df85421529e0d088c40e02c82da15a8222112844e75f4223913a049060c82e103800a0608e02044822262aa8c5088c40e060800a8fc82ad060c40e00282e20608222103800a1c291ee1828241060c40e002804a0604223))) (q (q (ReplayFast.packedGroup 6 0x31784ca203404f317804e118a3ea016880e115856a4e8852204d404f040804e023810a2d28b562f28bae0814103013848e15aa80a317843a203404f31281023168c4a2d280468fd8a7e048810a0138bc62f287722d280468fd85620579c726e19b5a6ef9c7629189b609d9675057c15e1e282260879b81089c6d21ca9bb1087cb4a011a3f67179b567188a4626d9675057cb4a011a3f6057821e09d86d253b9c5d087cb4a011a3f66f09bc66d18a4626d9965057cb4a011a3f66e39b6e09d94ed042d54a122845631283cd02fc16e115409b6e6854a72f4047011809a05b803d026c0462d2a5e694d4047042804602680860578552063845215f82260879b6e1c19b99026cbae2f08a0e35b8a06011810a02f8bc62f28c4a0ca815e11c856615d809a8cd882e096857e1818441096c82e00e83923178bc60d3a71a0e88fda30383c1089c57e6f2870672f421f38f853a15f9bba1c19c4d057cc4a011854504ddb6e6e686ee6e040473178c5a2d28b562f08c4a2eb808e0a48046283829a98a40472d58b4a02382922668392312811a0bb811215a825a28288d60c980460028d3604d815e7289b9a0f29cbd057cb4a087412f1949599042cc4a042a80a0c9410b042808e2f08bae28384929d2410b2f08bae0428a0e1588123115a52d042cc4a040e80a0ca40bf04080be2c78c5a2f08c4a2eb8a7e06385160218a0e158a52e20b8cee04c90320f041030e48c5a3128a7e00f844e12b847a9a7808e9a78b522d28b562f08bae0428292089a30502fcc5a3128a7102ec20e0b740776f99bea31940673e980668288f3a82240673cd8f32823404301088fe243890a17c404301084121a380a213e834a23f890e242800a019855a11d80bea6b8e021348572a228d0a0d4930225580ba01d869a0ce85d65ca40bf02f800a4669a5225040bf3d9800a11d855a32d868e0289a5296689424ff80ba04081223bb80bd040c68e0029362101876295a40bb02e95fe0d6859d02fc6963cd844a618406713e890a002869e0474043242a5e6010404704081fd010c2da002834a13e890e242811e15680660108412979901e11d804604b407781a9e9e14fa24d011cb3e1c481024e94043242800a13e811e0d283263258066104a5e62cf831a1408042008890e1ff800a0088426046a3324158eee0114067002834a24284fa047855a0ab80be13f815e406a5e601d91ce01940bf13e890a0d2800a0ab811e104a5e602f86a919fc9b6261806a36844fba64867e118848e23f890e00284ea02384fa1da8a82097928205ba6c60a444fb13e88fe242800a127880113ec8fe24286ba02884f91aee3ea0d288fe243890a0028426123831a1ae84fa09e84da5fc81d113ec31a13e81d11aec76a2a0928213ec08e09787fd0bcc55a0bc84f90a2e42a37f82891aacad6019a32201d434b1aa834919dce261fc434b0d2867619fc90a0df434b10486ba179890e242800a048867619f88fe033834a02d83623dc444b10c844a7fb46bb242811d0d2c34a04b46ab24286a3002869f9798941048c12258e469b7b1a28a14fa0911a5e0967b2853e8a3446f11b9ebe79c8f327b0446f11b8f2e4e745971529cd9160ce2635e8e61048c12279d853e81043530d48595009c0e60eb80265fc449f1368cfe8b941f307c9e590bcc49e160409702582f2797448700285160c6433f220800a97e88760cf8dfe12141cb40181c9186c82e1864693122837d157e2a60b142df01a82dd077c1de04740f71d780f5153c54e00f43df15780090b1c2c60f7468b1d1a60d00bc2220aaa42a00b87e60c640bf02f800917cc41247f43e387683e1138cc52203430700aa5322e5830502bc0ae0144143385814213845ef71986d26f243ef13a82490eec3ba0fb45df20585de00e86921e085f217b965e1a296611a4c03a205963e5949642593868b31b8a6e9fa45df1e287aa65785de5879951142de421429ecd1a1cbba888457f6e18dfa71e404f2eb804d114c49615f441b11484191a0c89a535434732e834519ccb763bb465719594b519bcaee2b7977119ae00a7de871685c46671f9a69244d86c5193c64e4344663808a1ca1baa17d197c65e19886ea8499e6a7598c0a82f466385c9ed68428c0a771465f87e86ea8b7465b0dc80cd195c50e539421f566821e194c3767bb464f6f986ea733464b71b9bea1ba9cd1191c03a30341c7071a036191a1fd18fc63e81fa02e1bb9f6518fc63e87b86e67f246471c59fa518fc6ea1c59f9912ec63e12e9f4918fc0ce2bd955112ec0ce12e8b0667b44bb12e955118ec0ee56c463300e978e14399e918bc03a533850e553462b17985e20d24627033835a03546232af99e9187d5de0dc97a5186d59e14380b9184d53e0dd99a9182cecaa45821d181e3261dc46030a1865d176e42635d8e61170c03a04c450f0d9850d09fc10e09f450f00e80cd13ec16e29f42a73b2a9160a944833b2a91625b40e334e80e111fce320fb43cf15a831d0d7cf4686f8522) (ReplayFast.packedGroup 6 0xbb83160bda0a2091865e3f48cb600041af23b87e21f4873a0a4803a303803e10a85fa178807a07182ee09141a30a4803a18f81c633080cd065c03e0a49bea6f9945206041633678161064c29200e861a3038ba1053c14e8f0404f01395c501ec29213d856a01e411b40980a30288292010834e0df83e1003c1920038195028c1a20a4834e01080a212583e1028c292010891221c800a0688322028808615440a30288352068832202182920108912002847233e81ae0f740a30688322021800a0a4804224483520d3811aa4580fe8fda5e60c6827a0cf8052028835a2088e46210a1a214e9e95028c00a0288292104a9160108fee18382a60c38e2e07c836219097310c8c292010834e0f841a30a4834e01083e2068800a15a82920c641a30a4832e0a48042002834e3e881a235b83220d5835e03543570b583860d5853273a438714d85950c8c1a20a48042002834e3e88d6e0d780d60b58322738435f13682fd068c1a20a4804224484c221c8042002829201241a30a4a5e610480420d48292244835e082824222f81a10d7c00a21b84e50d6c00a13a847233f8822a1e88b90d5dd5a0b5a18d0d4c0420a481be0d3c2921a8430f86c9eaa14ca265006c3ee05f87ee0fb8e7a0068e85098c7ba098425709581f700e9a1e14381f50a6c03a0c3850e0a68ee207dc1f65f0430f6878ee20c382990d2e9f21f5432b3268941052c03a052430f9cf9a01095ceda30b41e72b58a761aa40273508025052c25618c850e0dc95d9000c0022f080c6319814a079430329785d90b7cecaa458275006c70600642cf1228569079c1e62ad917d0adc50e093990d098c2620ad42af01a89b6029904236a429b18797590a4c82e0e8401b3d1835e0068e9909dc4821439599098c50e0f5422f1a2a551073e22a7eb86ee874417f0c4816a14e81ce42c416b05f8bd1039c52e02e850a7b3822e14d9ed27a684fe1fa83ee7769ea605b9ed60a482761699eae11c8d6e1fb9ec279a86d679f84521199cee0989e2502ec53a14c85068a4a16a0fba2da02e808e1fb816902ec53a14ca29205ba2b60fba2da141a16a11c80e635b87ee8b4a1f61b5a242114846677080ba841422f14b850a7b38e0e14d9e9a0fb816e7b59eae352892a0a4840e09d847235b87ee7b09e6a364838e1b58eb679f8dd633c84963b7916208b9ced09dc08e09d429315a82771fb8295073c1ce1c186d285e41cf7e286d67df417f05f9e661b49e7905fc7061bb9e61006c50614e8019057c1ce153407b05f8155009c9b6367815e377401b85980267dd84da33f816e8548d5600e856a15ea15e01e801aa3586d6848a2e61f9a14a44d88ce20b8c2e901959901ec16e854845209d9d41009c16e8548d561c186ee84ba1221149d4209d8566009a15e1c9873e01ea0aa4588d9e10d82c29e04277103849a119a15e82a89b6367815e37642731439551096c0d603386260dc9761095c6225d542370eaa171089c2863bb421f4fb9dc68af867e8b54217890854a79f42070dd8639069c1a61e987ae1e09805069c1a6608878e600417f0a585228b6816b87d86ee7f441578499f7a1bba171050c1422eea44a1f841431f482ce1f840e3827a16e1449ed1017d0e647589b6038401b39e874284b9e760e2851a04fa20ea0280be095a22626d805e24a8d42050a23e4e884ea10384627eca0ce029801a4358156459827208b401b0298d9e0e28daa0e1872613384c687586ae1ac8019050c51a88380be8898d423b2816a15a83ae0399fb20c48cf6007807a00991621c982c28fb8daa83384024dc85f67c7814288e416b26d892a0e2840e118a0ce367815e3778ede3b4822e45882c233c84ce0e1415f26d920a484916641c898605680e904dc1368b68f368b441373ce8f328b341230d580d5042c91a0108911040c10203b94a9040c102226836603b94d5040c04e486959632f80ee4798611026c796248404f20b809a0138102524803e556817e5554103026804e0dc8101013d5b6013810a02680ee1a0809a20581220138c7646d80ee54f404f042882e026881601394be556889a90b812254b883a085410b20b809a205850e55681220429085048ceca3b88235042d26e47a925e583809a20b850e556803a013955630093322e68e7212e410352b809a52a80ee524409b026959600e95aa20b954e18b91e644d9535026c03a56aa726528882e553862e44d9536211812a569404f3e68555011cbca2eb810a011830e312831e2d28b56a5940470c08412026804e2d28c5a31280468fd8a7e6a790320118b4a8fd813205a409b02695f9013d5fa013809b1458479013cb4a2d5809a94b8102013810a2d280468fd8b522d58bc62f284561fb87e61b1805a1dd85221189b8e6db83b62d79b99040c04e2d280468fd81024da84b5040cb4a2d5809b0238292552810a2f28baea02830d013c10a0139c7a719809a11585ee1b584ea72f409b0139c663129c86040805a0ca810a71e843a13a86d60264103)) (q (ReplayFast.packedGroup 6 0x15a82ce33f821a103846201f805e004820e008405f000829273b9ec27ab9ed678986d60178daa79a87268b9407f770a2b68b49ece8418136009400f00f800e01f856e025407f01b803e00682927de8d8e7e3406f01f8eee01b826a00f832a0c7406f01f826a01b803e20b8292022a4a607d829a021408b00f826a01b882e006829266191361f580d9021e2da391814901fcc9692c406f00f801a0a4806e3bb8b4a32592ca180858e2e28ebaa6d8302060406f006829220b806e0b7a17200f80020bf80067b58506148a1ca8b68d7a642406f00f882e000829290b889a1f981d60bf8eee1f481c6122806d01cc01a0a4821a79fa136145819901bc01a0a4807d019c45e8b4402302f801a0a48456148a156158a16294a917241d89b6103846203aa0ad004c0020068292751852277040030218002004829279f801a78687021b39ed679aa6ba060803d004c06e0008292004806601c809e4c183f633f9ed60a587e20be86662e3802101cc00201b829277d9e1a1c5824a7b5400f006829200340670068292019406f00682920bb80121f880670028902114826d004c01a0a484a2125800f09b803d000c00200f4007006829208d40030a48086006818209b83d2003800200a803a00184a220b840a057806e3728966144808201997661f98469003c002021801a0a4803e09b84aa001c82e1a9400300f8006021801a00a82920f4826e060823208f882e12a8d62057842a0008b7218d8e1a16a8da661ea2522344007001813e07a8086006829200f83d209b8512060839e08c823e20b9eea820815e00480e21718e7e2a2922e426800e143824e68840130a482327ba823e07a8eaa7fc8d9e16d80aa01c840e10c8002812a06e0ce818642590da004407316d8d9e0a481ea3d7817681b85fe0ad40070018086006829285a9c2e00f826e20b815e01bc01a0a4a00a85c866a1c08c7a84d4007021801a0a48e3e03d818208c823e01b80068029efe8568d522308a42450908a0dea79685b8eaa82b841e105a16284d8d6a27c8da63ac400701b808a021801a38f80f60a481820ff823e08c839a077803a0018a36290a71e820a2c272d9f4601ca1027149c5a33d896a1ad8c1a044834609640731078161001ce12021801a38f80f60a4818208c800641e908a8fb837a01c8d5239340737ba8a161d3a09e3aa9ff1001c0860068e3e0a4818207a800501bc0860068e3e03d823e08c829206081ea4ed806e01c80ba962816604f9efd02ec01a38f80f60a481820e690828f283b226680ba85689ae380a16102ed08a0de8d4e3848e4d01bc292021801a38f818203da15681c9f42384806e962907a8fb8a161d3a2ba3aaa0f9021e80a021803e0638095027c49613740970068292039a1c20b99e5d01fc1560a5850606e401b006803d008d59a143896d006c82e0088e261538019008c07e025802220b803a18a809e0898259027c096008882e18a82921fa85ea8c7809e1fba4a6064409f0a487ea025802217aa31e179882e3b287ee00e816e4e884ea123856219e848a49681e6303a36e0bf85de04e4023027855200883b9027c7f6156882e027829200e8c0e3bb8c964ff8382065409f32d8171025c82e170807e0fb8292025828d01fc82e006c7ea00a829200e81ae111816e0068a3602e857a15a856e023828a32682f295c80d20b2807e09d81fe02780fe0fc813208740d306b844602e801a0a4856e32682f200a87ea023828a129856a15e87ee00e80d2496814e110813207640d305b829200e84660d287d61228c0e1a181429b1829902ee4a6006c1ae11187ee16080ba034801a16f82fe123817d006c1ae11185821fb80ba03483128e1816e1fa829200e801a8fa816a1da84420738a460529a9e6618c0ea05401b06b844616080ba00680d302e81ae11185821fa802a00e857a129808e0a280d20538256037414f111816e1fb87ea0a4803aa02a3ea134876a110813204ee23688ba2427c99e7e04e9d7d034c02a1fa81ae023828a11184a602e87f60a4803a0b780de011a80a8fa84d272084ee93b80d230381fe734814d037c1ae11185820a4803a07c40bb06b8446160816e1fa802a0a4803a02e808e0b3828a03782de07cc132050c0e687240df0a4803a1f58db630380e6037814902ec1ae111845216087ee1fa829200e81f2303829606b844611487ee1fa829207c864602e81ba8fa848a05041f30a48db6162a4ed06bc5c200f829206b87ee071896644d81f21f282ee0b79dc67b5a0a208383a6195986209396f907cc1ae1fb829207191360c5864a259803a1f881f630b85ce3b69ed68289cce14a945219e866106bc7ea1fb829225987d6071a42e0bb87d2193864a00a83160a0827a0b7945209f9ed6771820e09c94d1068c03a30b8262173401300483e9025cd7219d407b0398095000c03e00088ee10a85fe178829200e87e632a813201e83d9000c8ee1f4874a1ce87521f882b20a4803aa4581ae08088ae10a842e11581a204c8276) (ReplayFast.packedGroup 6 0x1981aa030803200780be03d800672e82e219c816a834a19208aa21e1668131019c2420828015012c7520114017028815201295b6005806603680d5019c1020d994dd005d5b20058151017c05ea5b8065036d5b2012817653382ea05440a305f8151012c15201280a256d81ee036837208180d604a803e562412b9c995960aa872656c8796986a646454826a058804d036c0a256d80da21181569c980d604a95b1055d1e656540db10495ad028d5b644d8156028837208180d64179545028d136060404b56c801701280d60dc841256a801603694cd012e72605d81fa4179eee3bb80a2206802e0124183104953505fc412196412305d8121002c00a06941770028a4d05cc00a10640f300280f105bc00a0f6416b0029599059c00a0934163002a3a1057c00a606415b0028429055c00a54b41530029551053c00a689414b0029815050c00a608413f002982504ec00a60a413700287e104cc00a5fb412f0029761041c00a1f740ef0029a21039c00a681409b0029a29025c00a1f5408b11b854a04d4057015836a05440270029032039809633b8025021c00a67b40730228592019406f250881e01b404f01c9a86021809a013977d026c0ee04b80ee01c9a8604180d602183fa0c2408703b80861508131021c00a021813a03b8b02026413b01c813a22a9a8504ee42e03580ee104813102ed1ae3d988aa037933a3b180b9047c00a40a806101cc41203b807269f40ef00299d901cc09a0dd8072081957101cc09a0d9813a04792de00f82aa956807203b991a0729a4104ec09a0dc802a59e85ae5a241330dc809904bc366026411f04b9785026c00a675811e5de809a12f411f036811e44d9971047c00a69e99d62119a7669e809a04c9a71026c00a69c99d669d811e5de889a9c9a42e65c905e697883a026411f0029a72675801669d40ef403841203b977a31d8c0204797763b5813a5cd87963c1aa1a416924219b8de6078976d04ec00a03b84125de812ea7d9789047c0ee104811e5de412f16b9776047c3729c995d503bc41201c811e04b80ee69e813220e88467e5997104cc12a59f40ef0478072104812e03b83725a3412f226a42e20ea72604b9972697809b0269a7904be42e20ea72604b813203b9a6904ccf061e5a42e20e900e3b5a646248915609a8ade92983bd04bd97a168996d047c4120364117002903201840db0028be101bce4601b407301c841269340730029a5a67390120369772695802a44d9a4a65a879601ca645036c00a0d999cd028d59256a407b0388012019407700483c501ac00a419404700287d1010c00a04c401b314807d002c0a2011800a104801a010887213ca6aa1408759010c01a1048046002821221ea4ee8c78db67618f129c3847d006c01a002804200e4047010801a029404300f82d9006c41200640030858001006c046010800a0f98062158816e01e80da132806a7618212006406b01180760458069036c10a0368117002886e1278005042c10a01f40030008395044c0021c2410b00084e103fc00207440f7000818903ac0028ba40e700082a1038c00215740df00085b9036c00227140d3000915d032c00223740bf00088c502ec00248740ab00087fd029c002047407f000832501ac002042404b000a299011c046000806a3fb891e000800a21c832e012406b000800a01a807b000848501ac0a201e400f000800e43e406700082c5018c00201840270008525006c02600280668fa8019019c0021a4800a085806a12c854a0199dc101ac00a02a806a15283b601f4027002840e1248462122802608580aa01a854a770a2b68b4a10601f80a613a867e7f4815a1b482ae87d8726131406b7ab9ece7b09cee7898d4e26d806a0298d9e33940ab00280aa15282d673b40ab770807e0b484ea7f4402700282da35e8a3619d80020999e42855a13682b80aa26180a6009916219f82c21e88da902ae1621469ec1027c0020c68326312906d025c00201e406f104800203280a201b408b00081bd021ca4e0354077000869101bc00201b4073000a92901bd032032405f00083e1016c3660dc80b6035404f0008475011c0a2502403f000a5e500ec002045402f028903100ac002135402300086c9003c00e006e16a1529e41004c002067400f146851e7b340070c6800320b803a04c801a00a829220b803e000800e060804635c80060168022013998644d87d600482f600b40230168292006800e000803e060804635c800620b802a00891361f582f60a1860a00b812d008c03a008405b00f800e000829200681820118d720018cfe20b8072259a2e644d82de0684047011803e0a4801a00087f2060404f3b682de07d40470008292006803e00383d206083163878e22909807601685126e740230b78c2d004ceda1f5804e1828376853400f000806e00f801a0a49f7a7db851277d4003003806e00f801a0a480027de9df66f380461489fd235e832a1614003003803e158816e000801a0a484da13a856e))))) (q (q (q (ReplayFast.packedGroup 4 0x88811e041806a891881a0a7401f01f8c961048042001801a03a987600f81ea007804e046802208f823a0d0a85e905a532034802600a80560e68092041804e9a58fae02c806a7c99d7e812933688b402b2508039009c08e94d80569a584920564023001841203d822204780ce0dc82b9007c41200fa791004c0460438095002c07a0078012001800a020841203d80ea00b8026032802209e828602b8eee05a9f5600580fa01540230078012032817200a8eee05aa249007c4120104013002811204d400b0028012019800609e828201e8052031807e311809e08b804a03f401304d800b01e800a01f87fa3258eee0048076008401301f8c9a325800a01e87fa0198412001826a03d801200780de22781c210889a6172817a61883664ad96f1007c11a08480c9004ceee051826a05a801210880c207081fe22781720468212892401320e89a604f815e05281424ad90ea05e889e04e400b004806600780c20028dc205c401f019807a051801203d800607f8171004c01e02f806603d800600a801200c81fe05180e1004c45a00582522b58412001826a004816a3bb9d7a864a04610f815e05289a68f9814100cc00602a825e03f401f001801e00d80aa1168016) (ReplayFast.packedGroup 3 0xc0ba00f8412000804203c400301f8c96104804203a803e000a55a06d933a2f782be0aa8ad2046800e5038d669cb800a001802a029839a1fe8ef6041816d001c00206d807e32580060238305002c412010803e00280660328496017400f1858e8a3ed8071000c00299a81b2104804200f811a00483fe17889420034013104803e9968009000c002007825244d8412010811a00480c9000c412010800600f811a0068392a4f8222008843a13a815a44d84921228116000881e0228791008c00601f8c960e482228da8109006c03e1048042046802a0e68ea6001801a44d80d2)) (q (ReplayFast.packedGroup 2 0x104809a0018042033836e035a42e9c9883a039814e31f8bee3d692722bd803e021400b001833202d80d60db8125001c41201080ce0028005000c002005400b0028122174800b003800a033400f5f3812e0cd979201b8541002c12e0168cbe01897ce206812d001c12e03b83620598015) (ReplayFast.packedGroup 1 0x2001841216c4007000800644d8009000c002001400b05e800600299860268f0e))) (ReplayFast.packedGroup 0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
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
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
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
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z583:=zu 11 0 [15,3,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z730:=zu 14 0 [15,10,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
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
  have Z1046:=zu 20 0 [21,22,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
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
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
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
  have Z1171:=zl 22 0 [23,20,18,6,54] (by decide)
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
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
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
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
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
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1753:=zl 33 0 [32,35,37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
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
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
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
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3147:=zu 60 1 [62,44,28] (by decide)
  have Z3150:=zu 60 1 [56,44,28] (by decide)
  have Z3151:=zu 60 1 [52,44,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3229:=zu 62 0 [58,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  intro h16 h26 h56 h70 h78 h90 h93 h120 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u77 := (R u109 (R u93 (R u78 (zu 12 1 [13,28,44] (by decide)) 78) 93) 109)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31091 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zu 63 0 [62,59,31] (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z985,(zp true [37,47] [32] 0 1 (by decide)),Z985,Z985⟩,⟨(R u93 (R Z1513 u77 77) 93),(zp true [19,26,31] [] 0 0 (by decide)),(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨bk43.2.1.2.2.2.2,(zp false [20,24] [40] 1 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩⟩,⟨⟨Z176,(zb 23 0 (by decide)),(zp false [18,39,63] [] 0 0 (by decide)),Z176⟩,⟨Z1097,(zp true [7,21,26] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1662,(zp true [22,31,37] [] 0 0 (by decide)),Z1662,Z1662⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z359,(zb 48 5 (by decide)),(zp false [27,29,30] [] 0 0 (by decide)),Z359⟩,⟨Z1184,(zp true [11,19,47] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z1884,(zp true [31,41,47] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R (R Z2679 u120 120) u124 124),(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u26 Z1322 26),(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R Z2075 u56 56),(zp true [41,47,62] [] 0 0 (by decide)),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨bk43.2.2.2.2.1.2,(zp false [6,23,27] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 1 (by decide)),(zp false [17,27,53] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1002,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z1002,Z1002⟩,⟨Z1578,(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),Z1578,Z1578⟩,⟨bk45.2.1.1.2.2.2,(zp false [23,33] [46] 0 1 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 30 1 (by decide)),(zp false [20,29,53] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1113,(R (zp true [7,26,61] [] 0 0 (by decide)) u126 126),Z1113,Z1113⟩,⟨Z1753,(R (R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1753,Z1753⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,20,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(zb 59 1 (by decide)),(zp false [27,53,63] [] 0 0 (by decide)),(R (R Z400 u70 70) u80 80)⟩,⟨Z1204,(zp true [11,26,47] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨Z1959,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),Z1959,Z1959⟩,⟨Z2744,(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),Z2744,Z2744⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(zp true [21,22] [16] 1 0 (by decide)),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1389,(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1389,Z1389⟩,⟨Z2102,(R (zp false [3,5] [40] 1 0 (by decide)) u70 70),Z2102,Z2102⟩,⟨Z3074,(zp false [6,33,63] [] 0 0 (by decide)),Z3074,Z3074⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 5 2 (by decide)),(zp false [17,39,63] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1024,(zp true [7,11,19] [] 0 0 (by decide)),Z1024,Z1024⟩,⟨Z1604,(R (R (zp true [21,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1604,Z1604⟩,⟨bk45.2.1.2.1.2.1,(zp false [27,57] [40] 1 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩⟩,⟨⟨Z320,(zb 35 3 (by decide)),(zp false [23,27,29] [] 0 0 (by decide)),Z320⟩,⟨(R Z1147 u70 70),(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,29,33] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R u78 Z496 78),(zb 62 3 (by decide)),(zp false [29,51,57] [] 0 0 (by decide)),(R u78 Z496 78)⟩,⟨Z1238,(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1238,Z1238⟩,⟨(R Z1995 u70 70),(R (R (R (zp true [35,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2827,(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),Z2827,Z2827⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [22,61] [16] 1 0 (by decide)) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u26 Z1414 26),(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2202,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),Z2202,Z2202⟩,⟨Z3179,(zp false [9,23,27] [] 0 0 (by decide)),Z3179,Z3179⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 17 1 (by decide)),(zp false [18,27,29] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1040,(zp true [7,14,35] [] 0 0 (by decide)),Z1040,Z1040⟩,⟨Z1627,(R (R (zp true [21,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1627,Z1627⟩,⟨(R u16 Z2455 16),(zp false [53,57] [46] 0 1 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z341,(zb 41 5 (by decide)),(zp false [23,53,63] [] 0 0 (by decide)),Z341⟩,⟨Z1163,(R (zp true [7,59,62] [] 0 0 (by decide)) u124 124),Z1163,Z1163⟩,⟨Z1859,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1859,Z1859⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,53,63] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [11,14] [16] 1 0 (by decide)),(zp false [39,51,63] [] 0 0 (by decide)),bk107.1.1.1.2.2.2⟩,⟨(R u93 Z1299 93),(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2043,(R (R (R (zp true [37,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z2043,Z2043⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [5,51,63] [] 0 0 (by decide)) u70 70),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z932,(R (R (zp true [31,55] [16] 1 0 (by decide)) u56 56) u120 120),Z932,Z932⟩,⟨Z1444,(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),Z1444,Z1444⟩,⟨bk107.1.2.2.1.2.1,(zp false [9,33] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3241,(zp false [9,29,63] [] 0 0 (by decide)),Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zu 63 0 [61,47,31] (by decide)),(zp false [17,23,29] [] 0 0 (by decide)),bk1.1.1.2.1.1⟩,⟨Z990,(zp true [37,62] [16] 1 0 (by decide)),Z990,Z990⟩,⟨(R u93 (R Z1518 u77 77) 93),(zp true [19,31,38] [] 0 0 (by decide)),(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨bk43.2.2.1.1.1,(zp false [20,33] [40] 1 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩⟩,⟨⟨Z185,(zb 24 1 (by decide)),(zp false [20,23,29] [] 0 0 (by decide)),Z185⟩,⟨Z1101,(zp true [7,21,62] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨(R Z1672 u80 80),(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,17,29] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z365,(zb 51 4 (by decide)),(zp false [27,29,54] [] 0 0 (by decide)),Z365⟩,⟨Z1188,(zp true [11,21,26] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z1888,(zp true [31,41,62] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z617 u80 80),(zp true [14,47] [16] 1 0 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u26 Z1326 26),(R (R (zp true [14,21,55] [] 0 0 (by decide)) u56 56) u120 120),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2080,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z2080,Z2080⟩,⟨bk107.2.2.2.1.1,(zp false [6,23,54] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 4 (by decide)),(zp false [17,29,39] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1006,(zp true [47,62] [32] 0 1 (by decide)),Z1006,Z1006⟩,⟨Z1582,(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),Z1582,Z1582⟩,⟨bk109.2.1.1.1.1,(zp false [23,57] [46] 0 1 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),(zb 31 2 (by decide)),(zp false [20,33,53] [] 0 0 (by decide)),(R (R Z244 u70 70) u77 77)⟩,⟨Z1123,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1123,Z1123⟩,⟨Z1768,(zp true [26,31,41] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk49.1.2.2.1.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(zb 59 5 (by decide)),(zp false [29,30,57] [] 0 0 (by decide)),(R (R Z405 u70 70) u80 80)⟩,⟨Z1215,(zp true [11,26,62] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z1969,(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1969,Z1969⟩,⟨Z2759,(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),Z2759,Z2759⟩⟩,⟨⟨(R u16 Z782 16),(R (R (zp true [21,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1393,(zp true [14,31,35] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,23] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3078,(zp false [6,54,57] [] 0 0 (by decide)),Z3078,Z3078⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 6 1 (by decide)),(zp false [17,53,54] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1028,(zp true [7,11,31] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1608,(zp true [21,26,38] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk109.2.1.2.2.1,(zp false [30,57] [40] 1 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z324,(zb 38 0 (by decide)),(zp false [23,27,57] [] 0 0 (by decide)),Z324⟩,⟨Z1151,(zp true [7,41,47] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨bk107.1.2.1.1.1,(zp true [26,41,47] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,29,63] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R Z509 u90 90),(zp true [7,11] [32] 0 1 (by decide)),(zp false [29,53,63] [] 0 0 (by decide)),(R Z509 u90 90)⟩,⟨Z1248,(zp true [11,37,47] [] 0 0 (by decide)),Z1248,Z1248⟩,⟨Z2018,(R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z2018,Z2018⟩,⟨Z2831,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),Z2831,Z2831⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [26,41] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1419,(R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1419,Z1419⟩,⟨Z2206,(R (zp false [5,39] [40] 1 0 (by decide)) u70 70),Z2206,Z2206⟩,⟨Z3183,(zp false [9,24,27] [] 0 0 (by decide)),Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z139,(zb 18 0 (by decide)),(zp false [18,27,57] [] 0 0 (by decide)),Z139⟩,⟨(R Z1063 u29 29),(R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨(R u16 Z1633 16),(zp true [21,38,62] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R Z2484 u80 80),(zp false [57,63] [46] 0 1 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z347,(zb 42 4 (by decide)),(zp false [24,27,33] [] 0 0 (by decide)),Z347⟩,⟨Z1167,(zp true [11,14,31] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1869,(zp true [31,35,41] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R Z2649 u56 56),(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z579,(zp true [11,21] [32] 0 1 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),Z579⟩,⟨(R u26 Z1310 26),(R (R (R (zp true [11,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2048,(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z2048,Z2048⟩,⟨(R u26 Z2950 26),(R (zp false [5,54,63] [] 0 0 (by decide)) u70 70),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z941,(R (zp true [31,61] [16] 1 0 (by decide)) u126 126),Z941,Z941⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk107.2.1.1.2.1.1,(zp false [17,18] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3252,(zp false [9,53,63] [] 0 0 (by decide)),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (R (R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120) u124 124) u126 126),(zp false [17,23,63] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z994,(R (R (zp true [41,55] [16] 1 0 (by decide)) u56 56) u120 120),Z994,Z994⟩,⟨(R u26 Z1537 26),(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨bk107.2.1.2.2.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩⟩,⟨⟨Z189,(zb 25 5 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),Z189⟩,⟨Z1105,(R (zp true [7,22,59] [] 0 0 (by decide)) u124 124),Z1105,Z1105⟩,⟨(R Z1676 u80 80),(R (R (zp true [22,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z369,(zb 53 4 (by decide)),(zp false [27,30,63] [] 0 0 (by decide)),Z369⟩,⟨Z1193,(R (R (zp true [11,21,55] [] 0 0 (by decide)) u56 56) u120 120),Z1193,Z1193⟩,⟨bk109.1.1.2.1.1,(R (R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u26 Z1333 26),(zp true [14,22,37] [] 0 0 (by decide)),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2088,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2088,Z2088⟩,⟨bk107.2.2.1.2.2.1,(zp false [6,27,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 3 0 (by decide)),(zp false [17,29,57] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z1016,(R (R (R (zp true [55,61] [32] 0 1 (by decide)) u56 56) u120 120) u126 126),Z1016,Z1016⟩,⟨Z1592,(R (R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1592,Z1592⟩,⟨bk109.1.2.1.2.1,(zp false [24,51] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨(R Z269 u14 14),(zb 33 0 (by decide)),(zp false [20,51,63] [] 0 0 (by decide)),(R Z269 u14 14)⟩,⟨Z1132,(zp true [7,35,37] [] 0 0 (by decide)),Z1132,Z1132⟩,⟨Z1778,(zp true [26,31,62] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.1.2.2.1.1,(zp false [3,24,39] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 61 1 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),bk65.2.2.2.1.2.1⟩,⟨(R Z1224 u56 56),(zp true [11,31,47] [] 0 0 (by decide)),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1981,(R (R (zp true [35,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1981,Z1981⟩,⟨(R Z2783 u120 120),(R (zp false [5,24,27] [] 0 0 (by decide)) u70 70),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u16 Z786 16),(zp true [22,26] [32] 0 1 (by decide)),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1401,(R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1401,Z1401⟩,⟨Z2176,(zp false [3,39] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨bk109.2.2.2.2.2.1,(zp false [9,17,29] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 11 1 (by decide)),(zp false [17,57,63] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1032,(zp true [7,11,47] [] 0 0 (by decide)),Z1032,Z1032⟩,⟨(R u93 Z1612 93),(zp true [21,31,37] [] 0 0 (by decide)),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [33,57] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z330,(zb 38 4 (by decide)),(zp false [23,29,57] [] 0 0 (by decide)),Z330⟩,⟨Z1155,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1155,Z1155⟩,⟨Z1840,(zp true [26,41,62] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,33,57] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,31] [16] 1 0 (by decide)),(zp false [30,51,57] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨(R Z1252 u120 120),(zp true [11,37,62] [] 0 0 (by decide)),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2025,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),Z2025,Z2025⟩,⟨(R Z2836 u120 120),(R (zp false [5,30,57] [] 0 0 (by decide)) u70 70),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z883,(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),Z883,Z883⟩,⟨Z1423,(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1423,Z1423⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [5,63] [46] 0 1 (by decide)) u70 70),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3229,(zp false [9,24,57] [] 0 0 (by decide)),Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z162,(zb 18 4 (by decide)),(zp false [18,29,39] [] 0 0 (by decide)),Z162⟩,⟨(R Z1068 u29 29),(zp true [7,19,26] [] 0 0 (by decide)),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨(R u16 Z1642 16),(zp true [21,41,62] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk49.1.1.1.2.1,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z351,(zb 47 2 (by decide)),(zp false [24,29,53] [] 0 0 (by decide)),Z351⟩,⟨Z1176,(zp true [11,14,47] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨Z1875,(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),Z1875,Z1875⟩,⟨(R Z2653 u56 56),(R (zp false [5,9,23] [] 0 0 (by decide)) u70 70),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z593,(zp true [11,35] [32] 0 1 (by decide)),Z593,Z593⟩,⟨(R u26 Z1314 26),(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2053,(R (R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z2053,Z2053⟩,⟨(R u26 Z2965 26),(zp false [6,17,53] [] 0 0 (by decide)),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z959,(zp true [35,37] [16] 1 0 (by decide)),Z959,Z959⟩,⟨(R (R Z1465 u90 90) u124 124),(zp true [19,21,31] [] 0 0 (by decide)),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨bk107.2.1.1.2.1.2,(zp false [17,39] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3261,(zp false [17,18,29] [] 0 0 (by decide)),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (R (R (zl 63 1 [61,59,55,47,31] (by decide)) u120 120) u124 124) u126 126),(zp false [17,24,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z998,(zp true [41,62] [32] 0 1 (by decide)),Z998,Z998⟩,⟨(R u93 (R u78 Z1553 78) 93),(R (R (zp true [19,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,⟨bk45.1.2.2.2.1,(zp false [23,24] [40] 1 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨Z193,(zb 26 5 (by decide)),(zp false [20,27,57] [] 0 0 (by decide)),Z193⟩,⟨Z1109,(zp true [7,26,37] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [22,41,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u113 Z2521 113),(zp false [3,18,51] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z385,(zb 54 5 (by decide)),(zp false [27,51,57] [] 0 0 (by decide)),Z385⟩,⟨Z1199,(zp true [11,26,31] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨Z1939,(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),Z1939,Z1939⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z724,(zp true [19,47] [32] 0 1 (by decide)),Z724,Z724⟩,⟨Z1383,(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),Z1383,Z1383⟩,⟨(R Z2098 u120 120),(R (R (R (R (zp true [55,59,61] [] 0 0 (by decide)) u56 56) u120 120) u124 124) u126 126),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z3065,(zp false [6,29,53] [] 0 0 (by decide)),Z3065,Z3065⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 3 4 (by decide)),(zp false [17,33,63] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z1020,(R (R (zp true [59,61] [32] 0 1 (by decide)) u124 124) u126 126),Z1020,Z1020⟩,⟨(R u93 Z1600 93),(zp true [21,22,26] [] 0 0 (by decide)),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨bk45.2.2.1.1.1,(zp false [27,33] [40] 1 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨(R Z273 u14 14),(zb 33 5 (by decide)),(zp false [20,57,63] [] 0 0 (by decide)),(R Z273 u14 14)⟩,⟨(R Z1142 u70 70),(R (zp true [7,35,61] [] 0 0 (by decide)) u126 126),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1782,(zp true [26,35,47] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,27,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R u26 Z469 26),(zb 62 0 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),(R u26 Z469 26)⟩,⟨Z1230,(zp true [11,31,62] [] 0 0 (by decide)),Z1230,Z1230⟩,⟨(R Z1991 u70 70),(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2787,(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z796 16),(zp true [22,38] [32] 0 1 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1410,(zp true [14,35,38] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨Z2196,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),Z2196,Z2196⟩,⟨Z3169,(zp false [9,20,23] [] 0 0 (by decide)),Z3169,Z3169⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 15 1 (by decide)),(zp false [18,23,27] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1036,(zp true [7,11,62] [] 0 0 (by decide)),Z1036,Z1036⟩,⟨Z1617,(zp true [21,35,41] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [39,54] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z334,(zb 41 1 (by decide)),(zp false [23,33,57] [] 0 0 (by decide)),Z334⟩,⟨Z1159,(R (R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1159,Z1159⟩,⟨Z1850,(zp true [26,47,62] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.2.1.1,(zp false [3,39,57] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,47] [32] 0 1 (by decide)),(zp false [33,53,57] [] 0 0 (by decide)),bk107.1.1.1.1.2.2⟩,⟨(R u26 Z1258 26),(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2032,(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),Z2032,Z2032⟩,⟨Z2893,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),Z2893,Z2893⟩⟩,⟨⟨Z922,(zp true [31,41] [16] 1 0 (by decide)),Z922,Z922⟩,⟨(R u26 Z1427 26),(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk107.1.2.2.2.2.2,(zp false [9,18] [40] 1 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3236,(zp false [9,27,53] [] 0 0 (by decide)),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z166,(zb 20 2 (by decide)),(zp false [18,30,57] [] 0 0 (by decide)),Z166⟩,⟨(R u93 Z1082 93),(R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1655,(R (R (zp true [21,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1655,Z1655⟩,⟨(R u49 Z2505 49),(zp false [3,6,23] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u16 Z355 16),(zb 48 0 (by decide)),(zp false [24,53,57] [] 0 0 (by decide)),(R u16 Z355 16)⟩,⟨Z1180,(zp true [11,14,62] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z1879,(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),Z1879,Z1879⟩,⟨(R (R Z2675 u120 120) u124 124),(R (zp false [5,9,57] [] 0 0 (by decide)) u70 70),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z606,(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),Z606,Z606⟩,⟨(R u26 Z1318 26),(zp true [14,19,41] [] 0 0 (by decide)),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2062,(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),Z2062,Z2062⟩,⟨(R (R Z2996 u90 90) u124 124),(zp false [6,18,29] [] 0 0 (by decide)),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z968,(R (R (zp true [35,55] [16] 1 0 (by decide)) u56 56) u120 120),Z968,Z968⟩,⟨(R u93 Z1499 93),(zp true [19,22,37] [] 0 0 (by decide)),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨bk43.2.1.2.1.2.1,(zp false [18,29] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3265,(zp false [17,18,63] [] 0 0 (by decide)),Z3265,Z3265⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zu 63 0 [62,47,31] (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z986,(R (R (zp true [37,55] [32] 0 1 (by decide)) u56 56) u120 120),Z986,Z986⟩,⟨(R u93 (R Z1515 u77 77) 93),(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨bk43.2.1.2.2.1.2,(zp false [20,27] [40] 1 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩⟩,⟨⟨Z178,(zb 23 1 (by decide)),(zp false [18,53,63] [] 0 0 (by decide)),Z178⟩,⟨Z1098,(zp true [7,21,35] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1664,(zp true [22,31,47] [] 0 0 (by decide)),Z1664,Z1664⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z360,(zb 51 0 (by decide)),(zp false [27,29,39] [] 0 0 (by decide)),Z360⟩,⟨Z1185,(R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z1185,Z1185⟩,⟨Z1885,(R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1885,Z1885⟩,⟨(R (R Z2680 u120 120) u124 124),(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z614 u80 80),(zp true [11,62] [32] 0 1 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u26 Z1323 26),(zp true [14,19,62] [] 0 0 (by decide)),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2076,(R (R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z2076,Z2076⟩,⟨bk43.2.2.2.1.2.1,(zp false [6,23,29] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(m.conC 2 (by decide)),(zp false [17,27,57] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z1003,(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),Z1003,Z1003⟩,⟨Z1579,(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),Z1579,Z1579⟩,⟨bk109.1.2.2.2.2.2,(zp false [23,51] [40] 1 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(m.conC 5 (by decide)),(zp false [20,29,63] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1114,(zp true [7,26,62] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1754,(R (R (R (zp true [22,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1754,Z1754⟩,⟨bk49.1.2.1.2.1,(zp false [3,20,63] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(zb 59 2 (by decide)),(zp false [27,54,63] [] 0 0 (by decide)),(R (R Z401 u70 70) u80 80)⟩,⟨Z1207,(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1207,Z1207⟩,⟨Z1962,(zp true [35,37,62] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨Z2754,(R (zp false [5,23,27] [] 0 0 (by decide)) u70 70),Z2754,Z2754⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(zp true [21,26] [16] 1 0 (by decide)),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1390,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1390,Z1390⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,9] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3075,(zp false [6,39,63] [] 0 0 (by decide)),Z3075,Z3075⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 5 4 (by decide)),(zp false [17,51,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1025,(zp true [7,11,21] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1605,(R (zp true [21,22,61] [] 0 0 (by decide)) u126 126),Z1605,Z1605⟩,⟨bk109.2.2.1.1.1,(zp false [29,53] [40] 1 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨Z321,(zb 37 1 (by decide)),(zp false [23,27,30] [] 0 0 (by decide)),Z321⟩,⟨Z1148,(R (zp true [7,37,61] [] 0 0 (by decide)) u126 126),Z1148,Z1148⟩,⟨bk107.1.1.2.2.1.1,(zp true [26,37,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.1.2.1,(zp false [3,29,39] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u78 Z498 78),(zb 62 4 (by decide)),(zp false [29,51,63] [] 0 0 (by decide)),(R u78 Z498 78)⟩,⟨Z1239,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),Z1239,Z1239⟩,⟨Z1996,(R (R (zp true [35,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1996,Z1996⟩,⟨Z2828,(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),Z2828,Z2828⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u26 Z1415 26),(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2203,(R (zp false [5,27] [40] 1 0 (by decide)) u70 70),Z2203,Z2203⟩,⟨Z3180,(zp false [9,23,53] [] 0 0 (by decide)),Z3180,Z3180⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 17 2 (by decide)),(zp false [18,27,30] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1041,(zp true [7,14,37] [] 0 0 (by decide)),Z1041,Z1041⟩,⟨(R u16 Z1628 16),(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2456,(zp false [53,63] [40] 1 0 (by decide)),Z2456,Z2456⟩⟩,⟨⟨Z343,(zb 42 0 (by decide)),(zp false [23,54,57] [] 0 0 (by decide)),Z343⟩,⟨Z1164,(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),Z1164,Z1164⟩,⟨Z1863,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z1863,Z1863⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,57,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z559,(zp true [11,14] [32] 0 1 (by decide)),(zp false [39,53,63] [] 0 0 (by decide)),Z559⟩,⟨(R Z1304 u90 90),(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2044,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z2044,Z2044⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R Z933 u90 90),(R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1445,(zp true [14,47,62] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk107.1.2.2.1.2.2,(zp false [9,51] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3242,(zp false [9,33,57] [] 0 0 (by decide)),Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zu 63 0 [59,47,31] (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),bk1.1.1.2.2.1.2⟩,⟨Z991,(zp true [37,62] [32] 0 1 (by decide)),Z991,Z991⟩,⟨Z1519,(zp true [19,31,41] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk107.2.1.2.1.2.2,(zp false [20,39] [40] 1 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩⟩,⟨⟨Z186,(zb 24 3 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),Z186⟩,⟨Z1102,(zp true [7,22,26] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1673,(zp true [22,35,47] [] 0 0 (by decide)),Z1673,Z1673⟩,⟨bk113.1.1.2.1.1,(zp false [3,17,39] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z366,(zb 51 5 (by decide)),(zp false [27,29,57] [] 0 0 (by decide)),Z366⟩,⟨Z1189,(zp true [11,21,37] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z1889,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1889,Z1889⟩,⟨bk49.2.2.1.2.1,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z716 78),(zp true [14,47] [32] 0 1 (by decide)),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u26 Z1327 26),(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2082,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),Z2082,Z2082⟩,⟨bk107.2.2.1.2.2.2,(zp false [6,23,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(m.conC 5 (by decide)),(zp false [17,29,51] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z1007,(R (R (R (zp true [55,59] [16] 1 0 (by decide)) u56 56) u120 120) u124 124),Z1007,Z1007⟩,⟨Z1589,(R (zp true [19,41,61] [] 0 0 (by decide)) u126 126),Z1589,Z1589⟩,⟨bk109.2.1.1.2.1,(zp false [23,63] [40] 1 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩⟩,⟨⟨Z251,(zb 31 4 (by decide)),(zp false [20,33,63] [] 0 0 (by decide)),Z251⟩,⟨Z1125,(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),Z1125,Z1125⟩,⟨Z1769,(R (R (zp true [26,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1769,Z1769⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,23,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(m.conC 0 (by decide)),(zp false [29,30,63] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨Z1218,(zp true [11,31,35] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z1970,(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),Z1970,Z1970⟩,⟨Z2770,(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),Z2770,Z2770⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1394,(zp true [14,31,37] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,24] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3105,(zp false [6,57,63] [] 0 0 (by decide)),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 6 2 (by decide)),(zp false [17,53,57] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1029,(zp true [7,11,37] [] 0 0 (by decide)),Z1029,Z1029⟩,⟨(R u93 Z1609 93),(zp true [21,26,47] [] 0 0 (by decide)),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [33,39] [40] 1 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z325,(zb 38 1 (by decide)),(zp false [23,27,63] [] 0 0 (by decide)),Z325⟩,⟨Z1152,(R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1152,Z1152⟩,⟨Z1833,(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1833,Z1833⟩,⟨bk49.2.1.2.1.2.2,(zp false [3,30,39] [] 0 0 (by decide)),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [7,14] [16] 1 0 (by decide)),(zp false [29,54,63] [] 0 0 (by decide)),bk43.1.1.1.1.1⟩,⟨(R Z1249 u120 120),(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2020,(zp true [37,38,62] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2833,(R (zp false [5,29,57] [] 0 0 (by decide)) u70 70),Z2833,Z2833⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [26,47] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1420,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1420,Z1420⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3184,(zp false [9,24,29] [] 0 0 (by decide)),Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z141,(zb 18 1 (by decide)),(zp false [18,27,63] [] 0 0 (by decide)),Z141⟩,⟨(R Z1064 u29 29),(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1636,(zp true [21,41,47] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨(R Z2485 u80 80),(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z348,(m.conC 4 (by decide)),(zp false [24,27,53] [] 0 0 (by decide)),Z348⟩,⟨Z1168,(zp true [11,14,35] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z1870,(zp true [31,35,47] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨(R Z2650 u56 56),(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u16 Z582 16),(zp true [11,26] [32] 0 1 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),(R u16 Z582 16)⟩,⟨(R u26 Z1311 26),(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2049,(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),Z2049,Z2049⟩,⟨Z2958,(R (zp false [5,57,63] [] 0 0 (by decide)) u70 70),Z2958,Z2958⟩⟩,⟨⟨Z953,(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),Z953,Z953⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R (zp true [14,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨bk107.2.1.1.1.2.1,(zp false [17,20] [40] 1 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3255,(zp false [9,57,63] [] 0 0 (by decide)),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (R (zl 63 1 [62,61,59,47,31] (by decide)) u124 124) u126 126),(zp false [17,24,27] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z995,(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),Z995,Z995⟩,⟨(R (R Z1543 u14 14) u29 29),(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),(R (R Z1543 u14 14) u29 29),(R (R Z1543 u14 14) u29 29)⟩,⟨bk107.2.1.2.2.1.2,(zp false [20,57] [40] 1 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩⟩,⟨⟨Z190,(zb 26 0 (by decide)),(zp false [20,24,63] [] 0 0 (by decide)),Z190⟩,⟨Z1106,(R (zp true [7,22,61] [] 0 0 (by decide)) u126 126),Z1106,Z1106⟩,⟨(R Z1677 u80 80),(zp true [22,41,47] [] 0 0 (by decide)),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,18,27] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R u16 Z370 16),(zb 53 5 (by decide)),(zp false [27,33,53] [] 0 0 (by decide)),(R u16 Z370 16)⟩,⟨Z1195,(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),Z1195,Z1195⟩,⟨bk109.1.1.2.2.1,(R (R (R (zp true [31,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.2.1.1.1,(R (zp false [5,18,63] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80)⟩,⟨Z1360,(zp true [14,22,47] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2090,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z2090,Z2090⟩,⟨(R Z3047 u124 124),(zp false [6,27,63] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 3 1 (by decide)),(zp false [17,29,63] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1017,(R (R (zp true [55,62] [16] 1 0 (by decide)) u56 56) u120 120),Z1017,Z1017⟩,⟨(R Z1593 u29 29),(R (R (R (zp true [19,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R Z1593 u29 29),(R Z1593 u29 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),(zp false [24,53] [40] 1 0 (by decide)),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩⟩,⟨⟨Z270,(zb 33 1 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),Z270⟩,⟨Z1134,(zp true [7,35,47] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨Z1779,(zp true [26,35,37] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,24,63] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R Z455 u77 77),(m.conC 7 (by decide)),(zp false [29,33,57] [] 0 0 (by decide)),(R Z455 u77 77)⟩,⟨(R Z1227 u56 56),(R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1983,(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),Z1983,Z1983⟩,⟨(R (R Z2784 u120 120) u126 126),(R (zp false [5,24,57] [] 0 0 (by decide)) u70 70),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z787 16),(zp true [22,31] [32] 0 1 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1403,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1403,Z1403⟩,⟨Z2177,(zp false [3,39] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨(R u109 (R u93 Z3147 93) 109),(zp false [9,17,39] [] 0 0 (by decide)),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 11 4 (by decide)),(zp false [18,20,29] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1033,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),Z1033,Z1033⟩,⟨(R u93 Z1613 93),(R (R (zp true [21,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [33,63] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z331,(zb 38 5 (by decide)),(zp false [23,29,63] [] 0 0 (by decide)),Z331⟩,⟨Z1156,(R (zp true [7,47,59] [] 0 0 (by decide)) u124 124),Z1156,Z1156⟩,⟨Z1841,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1841,Z1841⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,31] [32] 0 1 (by decide)),(zp false [30,51,63] [] 0 0 (by decide)),bk107.1.1.1.2.1.1⟩,⟨(R Z1253 u120 120),(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2026,(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),Z2026,Z2026⟩,⟨(R Z2837 u120 120),(R (zp false [5,30,63] [] 0 0 (by decide)) u70 70),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u26 Z894 26),(zp true [26,62] [32] 0 1 (by decide)),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u26 Z1424 26),(zp true [14,41,47] [] 0 0 (by decide)),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk43.2.1.1.2.1.2,(zp false [6,20] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3232,(zp false [9,24,63] [] 0 0 (by decide)),Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z163,(zb 18 5 (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),Z163⟩,⟨(R u93 Z1070 93),(zp true [7,19,31] [] 0 0 (by decide)),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1647,(R (R (zp true [21,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1647,Z1647⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z352,(zb 47 3 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),Z352⟩,⟨Z1177,(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),Z1177,Z1177⟩,⟨Z1876,(zp true [31,35,62] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R Z2654 u56 56),(R (zp false [5,9,24] [] 0 0 (by decide)) u70 70),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z594,(zp true [11,37] [32] 0 1 (by decide)),Z594,Z594⟩,⟨(R u26 Z1315 26),(zp true [14,19,22] [] 0 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2054,(R (R (R (zp true [38,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z2054,Z2054⟩,⟨(R (R Z2993 u124 124) u126 126),(zp false [6,17,57] [] 0 0 (by decide)),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z960,(zp true [35,37] [32] 0 1 (by decide)),Z960,Z960⟩,⟨(R u93 Z1493 93),(R (R (zp true [19,21,55] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2241 107),(zp false [17,63] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3262,(zp false [17,18,39] [] 0 0 (by decide)),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 0 0 (by decide)),(zp false [17,24,63] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z999,(R (R (zp true [47,55] [16] 1 0 (by decide)) u56 56) u120 120),Z999,Z999⟩,⟨(R u78 Z1559 78),(zp true [19,37,41] [] 0 0 (by decide)),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨bk45.2.1.1.1.1,(zp false [23,27] [40] 1 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨Z194,(zb 29 0 (by decide)),(zp false [20,27,63] [] 0 0 (by decide)),Z194⟩,⟨Z1110,(zp true [7,26,47] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [22,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2522,(zp false [3,18,63] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z386,(m.conC 9 (by decide)),(zp false [27,51,63] [] 0 0 (by decide)),Z386⟩,⟨Z1200,(zp true [11,26,35] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨Z1943,(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),Z1943,Z1943⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u16 Z730 16),(R (R (zp true [19,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1385,(zp true [14,26,35] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨(R Z2099 u120 120),(R (R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120) u124 124),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z3067,(zp false [6,29,57] [] 0 0 (by decide)),Z3067,Z3067⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 3 5 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1021,(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),Z1021,Z1021⟩,⟨(R u93 Z1601 93),(zp true [21,22,31] [] 0 0 (by decide)),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨bk45.2.2.1.1.2.2,(zp false [27,51] [40] 1 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩⟩,⟨⟨Z300,(zb 35 0 (by decide)),(zp false [23,24,27] [] 0 0 (by decide)),Z300⟩,⟨(R Z1144 u70 70),(zp true [7,35,62] [] 0 0 (by decide)),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1784,(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1784,Z1784⟩,⟨bk113.1.2.2.2.1,(zp false [3,27,53] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R u26 Z475 26),(m.conC 6 (by decide)),(zp false [29,39,63] [] 0 0 (by decide)),(R u26 Z475 26)⟩,⟨Z1232,(zp true [11,35,37] [] 0 0 (by decide)),Z1232,Z1232⟩,⟨(R Z1992 u70 70),(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2807,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),Z2807,Z2807⟩⟩,⟨⟨(R u16 Z797 16),(zp true [22,41] [32] 0 1 (by decide)),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1411,(zp true [14,35,41] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨Z2197,(R (zp false [5,18] [40] 1 0 (by decide)) u70 70),Z2197,Z2197⟩,⟨Z3171,(zp false [9,20,53] [] 0 0 (by decide)),Z3171,Z3171⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 15 2 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1037,(zp true [7,14,19] [] 0 0 (by decide)),Z1037,Z1037⟩,⟨Z1618,(zp true [21,35,47] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [39,63] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z335,(zb 41 2 (by decide)),(zp false [23,33,63] [] 0 0 (by decide)),Z335⟩,⟨Z1160,(R (R (R (zp true [7,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1160,Z1160⟩,⟨Z1853,(R (R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1853,Z1853⟩,⟨bk113.2.1.1.2.2.1,(zp false [3,39,63] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [7,55] [16] 1 0 (by decide)) u56 56) u120 120),(zp false [33,53,63] [] 0 0 (by decide)),bk107.1.1.2.1.1⟩,⟨(R Z1280 u29 29),(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨Z2035,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),Z2035,Z2035⟩,⟨bk49.2.2.2.1.1,(R (zp false [5,39,63] [] 0 0 (by decide)) u70 70),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z925,(zp true [31,41] [32] 0 1 (by decide)),Z925,Z925⟩,⟨(R u26 Z1428 26),(zp true [14,41,62] [] 0 0 (by decide)),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk107.1.2.2.2.1.2,(zp false [9,20] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3237,(zp false [9,27,57] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z167,(zb 20 4 (by decide)),(zp false [18,30,63] [] 0 0 (by decide)),Z167⟩,⟨Z1091,(R (zp true [7,19,59] [] 0 0 (by decide)) u124 124),Z1091,Z1091⟩,⟨Z1656,(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),Z1656,Z1656⟩,⟨bk113.1.1.1.2.1,(zp false [3,6,29] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z356,(zb 48 1 (by decide)),(zp false [24,53,63] [] 0 0 (by decide)),Z356⟩,⟨Z1181,(zp true [11,19,26] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z1880,(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),Z1880,Z1880⟩,⟨(R (R Z2676 u120 120) u124 124),(R (zp false [5,9,63] [] 0 0 (by decide)) u70 70),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z607,(R (zp true [11,59] [16] 1 0 (by decide)) u124 124),Z607,Z607⟩,⟨(R u26 Z1319 26),(zp true [14,19,47] [] 0 0 (by decide)),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2064,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z2064,Z2064⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [6,20,23] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z982,(R (R (zp true [35,55] [32] 0 1 (by decide)) u56 56) u120 120),Z982,Z982⟩,⟨(R u93 Z1501 93),(R (R (zp true [19,22,55] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨bk43.2.1.2.2.1.1,(zp false [18,39] [40] 1 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3267,(zp false [17,20,23] [] 0 0 (by decide)),Z3267,Z3267⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zu 63 0 [61,59,47] (by decide)),(zp false [17,20,63] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z988,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),Z988,Z988⟩,⟨(R u93 (R Z1516 u77 77) 93),(zp true [19,26,62] [] 0 0 (by decide)),(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨bk43.2.1.1.2.2.2,(zp false [20,29] [40] 1 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩⟩,⟨⟨Z179,(zb 23 3 (by decide)),(zp false [18,57,63] [] 0 0 (by decide)),Z179⟩,⟨Z1099,(zp true [7,21,37] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1666,(R (R (zp true [22,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1666,Z1666⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,17,23] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨(R u16 Z361 16),(zb 51 1 (by decide)),(zp false [27,29,51] [] 0 0 (by decide)),(R u16 Z361 16)⟩,⟨Z1186,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z1186,Z1186⟩,⟨Z1886,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),Z1886,Z1886⟩,⟨Z2681,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),Z2681,Z2681⟩⟩,⟨⟨Z615,(zp true [14,31] [16] 1 0 (by decide)),Z615,Z615⟩,⟨(R u26 Z1324 26),(zp true [14,21,22] [] 0 0 (by decide)),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2077,(R (R (R (zp true [41,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z2077,Z2077⟩,⟨bk43.2.2.2.1.1,(zp false [6,23,30] [] 0 0 (by decide)),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(m.conC 3 (by decide)),(zp false [17,27,63] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z1004,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),Z1004,Z1004⟩,⟨Z1580,(R (R (zp true [19,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1580,Z1580⟩,⟨bk109.1.2.2.2.2.1,(zp false [23,53] [40] 1 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 31 0 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨Z1115,(zp true [7,31,37] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1755,(R (R (zp true [22,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1755,Z1755⟩,⟨bk49.1.2.2.2.1,(zp false [3,23,27] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R Z402 u70 70),(m.conC 8 (by decide)),(zp false [27,57,63] [] 0 0 (by decide)),(R Z402 u70 70)⟩,⟨Z1209,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z1209,Z1209⟩,⟨Z1964,(zp true [35,38,41] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R Z2756 u56 56),(R (zp false [5,23,29] [] 0 0 (by decide)) u70 70),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(zp true [21,41] [32] 0 1 (by decide)),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1391,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1391,Z1391⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,17] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3076,(zp false [6,51,57] [] 0 0 (by decide)),Z3076,Z3076⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 5 5 (by decide)),(zp false [17,51,57] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1026,(zp true [7,11,22] [] 0 0 (by decide)),Z1026,Z1026⟩,⟨Z1606,(zp true [21,22,62] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨bk109.2.1.2.2.2.2,(zp false [29,63] [40] 1 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨Z322,(zb 37 3 (by decide)),(zp false [23,27,51] [] 0 0 (by decide)),Z322⟩,⟨Z1149,(zp true [7,37,62] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨bk107.1.1.2.2.2.2,(zp true [26,38,47] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2574,(zp false [3,29,51] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨Z500,(zb 62 5 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),Z500⟩,⟨Z1241,(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),Z1241,Z1241⟩,⟨Z2006,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z2006,Z2006⟩,⟨Z2829,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),Z2829,Z2829⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [26,31] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u26 Z1416 26),(zp true [14,35,62] [] 0 0 (by decide)),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2204,(R (zp false [5,29] [40] 1 0 (by decide)) u70 70),Z2204,Z2204⟩,⟨Z3181,(zp false [9,23,57] [] 0 0 (by decide)),Z3181,Z3181⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 17 4 (by decide)),(zp false [18,27,51] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1042,(zp true [7,14,41] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1630,(zp true [21,37,62] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨Z2482,(zp false [53,63] [46] 0 1 (by decide)),Z2482,Z2482⟩⟩,⟨⟨Z344,(zb 42 2 (by decide)),(zp false [23,57,63] [] 0 0 (by decide)),Z344⟩,⟨Z1165,(zp true [11,14,19] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z1866,(zp true [31,35,37] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨Z2628,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),Z2628,Z2628⟩⟩,⟨⟨Z565,(zp true [11,19] [32] 0 1 (by decide)),(zp false [39,57,63] [] 0 0 (by decide)),Z565⟩,⟨(R u26 Z1308 26),(zp true [11,47,62] [] 0 0 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2046,(R (zp true [37,59,62] [] 0 0 (by decide)) u124 124),Z2046,Z2046⟩,⟨Z2946,(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),Z2946,Z2946⟩⟩,⟨⟨(R Z934 u90 90),(R (zp true [31,59] [16] 1 0 (by decide)) u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1447,(R (R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1447,Z1447⟩,⟨bk107.1.2.2.1.1,(zp false [9,53] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3244,(zp false [9,39,57] [] 0 0 (by decide)),Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zu 63 1 [62,47,31] (by decide)),(zp false [17,23,53] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z992,(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),Z992,Z992⟩,⟨(R u26 Z1532 26),(zp true [19,31,47] [] 0 0 (by decide)),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨bk107.2.1.2.1.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨Z187,(zb 25 0 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),Z187⟩,⟨Z1103,(zp true [7,22,47] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨(R Z1674 u80 80),(R (zp true [22,35,61] [] 0 0 (by decide)) u126 126),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨bk113.1.2.1.1.1,(zp false [3,17,51] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨(R u16 Z367 16),(zb 53 0 (by decide)),(zp false [27,29,63] [] 0 0 (by decide)),(R u16 Z367 16)⟩,⟨Z1190,(zp true [11,21,38] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z1890,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),Z1890,Z1890⟩,⟨bk113.2.2.1.2.1,(R (zp false [5,17,63] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(R (R (zp true [14,55] [16] 1 0 (by decide)) u56 56) u120 120),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80)⟩,⟨(R u26 Z1330 26),(zp true [14,21,62] [] 0 0 (by decide)),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2084,(R (R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z2084,Z2084⟩,⟨bk107.2.2.2.2.2.2,(zp false [6,27,29] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨Z35,(m.conC 10 (by decide)),(zp false [17,29,53] [] 0 0 (by decide)),Z35⟩,⟨Z1008,(R (R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120) u124 124),Z1008,Z1008⟩,⟨Z1590,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1590,Z1590⟩,⟨bk109.1.2.1.2.2.2,(zp false [23,63] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z263,(zb 31 5 (by decide)),(zp false [20,39,63] [] 0 0 (by decide)),Z263⟩,⟨Z1126,(R (zp true [7,31,61] [] 0 0 (by decide)) u126 126),Z1126,Z1126⟩,⟨Z1772,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),Z1772,Z1772⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,23,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(m.conC 1 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),bk65.2.2.2.2.2.1⟩,⟨Z1222,(zp true [11,31,37] [] 0 0 (by decide)),Z1222,Z1222⟩,⟨Z1972,(R (zp true [35,38,61] [] 0 0 (by decide)) u126 126),Z1972,Z1972⟩,⟨(R (R Z2781 u120 120) u126 126),(R (zp false [5,23,57] [] 0 0 (by decide)) u70 70),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z784 16),(zp true [21,62] [16] 1 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1395,(zp true [14,31,41] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨Z2155,(zp false [3,27] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨bk45.2.2.2.2.1.1,(zp false [9,17,24] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 6 4 (by decide)),(zp false [17,53,63] [] 0 0 (by decide)),(R Z87 u70 70)⟩,⟨Z1030,(zp true [7,11,38] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨(R u93 Z1610 93),(R (R (zp true [21,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [33,51] [40] 1 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z328,(zb 38 2 (by decide)),(zp false [23,29,30] [] 0 0 (by decide)),Z328⟩,⟨Z1153,(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),Z1153,Z1153⟩,⟨Z1837,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),Z1837,Z1837⟩,⟨bk49.2.1.2.1.1,(zp false [3,30,63] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(zp true [7,14] [32] 0 1 (by decide)),(zp false [29,57,63] [] 0 0 (by decide)),bk43.1.1.1.1.2.1⟩,⟨(R Z1250 u120 120),(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2021,(zp true [37,41,47] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R Z2834 u120 120),(R (zp false [5,29,63] [] 0 0 (by decide)) u70 70),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [26,47] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1421,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z1421,Z1421⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3211,(zp false [9,24,39] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z158,(zb 18 2 (by decide)),(zp false [18,29,30] [] 0 0 (by decide)),Z158⟩,⟨Z1065,(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),Z1065,Z1065⟩,⟨(R u16 Z1637 16),(R (R (zp true [21,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R Z2486 u80 80),(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z349,(zb 47 0 (by decide)),(zp false [24,27,57] [] 0 0 (by decide)),Z349⟩,⟨Z1171,(zp true [11,14,37] [] 0 0 (by decide)),Z1171,Z1171⟩,⟨Z1873,(R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1873,Z1873⟩,⟨(R Z2651 u56 56),(R (zp false [5,6,63] [] 0 0 (by decide)) u70 70),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u16 Z583 16),(zp true [11,31] [16] 1 0 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),(R u16 Z583 16)⟩,⟨(R u26 Z1312 26),(R (R (zp true [11,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2050,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z2050,Z2050⟩,⟨(R u26 Z2959 26),(zp false [6,17,23] [] 0 0 (by decide)),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨Z957,(zp true [31,62] [16] 1 0 (by decide)),Z957,Z957⟩,⟨(R (R Z1463 u90 90) u124 124),(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨bk107.1.2.1.2.2.2,(zp false [17,23] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3258,(zp false [17,18,23] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (R (zl 63 1 [62,61,55,47,31] (by decide)) u120 120) u126 126),(zp false [17,24,29] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z996,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),Z996,Z996⟩,⟨(R u93 Z1547 93),(zp true [19,31,62] [] 0 0 (by decide)),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨bk107.2.1.1.2.2.1,(zp false [20,63] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨Z191,(zb 26 1 (by decide)),(zp false [20,27,29] [] 0 0 (by decide)),Z191⟩,⟨Z1107,(zp true [7,22,62] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [22,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,18,29] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨(R u16 Z371 16),(m.conC 3 (by decide)),(zp false [27,33,57] [] 0 0 (by decide)),(R u16 Z371 16)⟩,⟨Z1196,(zp true [11,21,62] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨bk109.1.1.2.1.2,(R (R (zp true [31,55,62] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.2.2.1.1,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),(zp true [19,37] [32] 0 1 (by decide)),(R u78 (R (R Z722 u70 70) u77 77) 78),(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨Z1362,(R (R (zp true [14,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1362,Z1362⟩,⟨Z2093,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),Z2093,Z2093⟩,⟨Z3057,(zp false [6,29,30] [] 0 0 (by decide)),Z3057,Z3057⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 3 2 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1018,(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120),Z1018,Z1018⟩,⟨(R Z1594 u29 29),(R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z1594 u29 29),(R Z1594 u29 29)⟩,⟨Z2329,(zp false [24,63] [40] 1 0 (by decide)),Z2329,Z2329⟩⟩,⟨⟨(R Z271 u14 14),(zb 33 2 (by decide)),(zp false [20,53,63] [] 0 0 (by decide)),(R Z271 u14 14)⟩,⟨Z1136,(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1136,Z1136⟩,⟨Z1780,(zp true [26,35,38] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,27,29] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z459,(zb 61 2 (by decide)),(zp false [29,33,63] [] 0 0 (by decide)),Z459⟩,⟨Z1228,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z1228,Z1228⟩,⟨Z1986,(zp true [35,41,62] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨(R Z2785 u126 126),(R (zp false [5,24,63] [] 0 0 (by decide)) u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u16 Z794 16),(zp true [22,35] [32] 0 1 (by decide)),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1407,(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),Z1407,Z1407⟩,⟨Z2178,(zp false [3,63] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨(R u109 (R u93 Z3150 93) 109),(zp false [9,17,57] [] 0 0 (by decide)),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 11 5 (by decide)),(zp false [18,20,53] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1034,(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),Z1034,Z1034⟩,⟨(R u93 Z1614 93),(R (zp true [21,31,59] [] 0 0 (by decide)) u124 124),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [39,51] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z332,(zb 39 4 (by decide)),(zp false [23,30,57] [] 0 0 (by decide)),Z332⟩,⟨Z1157,(R (zp true [7,47,61] [] 0 0 (by decide)) u126 126),Z1157,Z1157⟩,⟨Z1847,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1847,Z1847⟩,⟨bk113.2.1.2.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,35] [32] 0 1 (by decide)),(zp false [33,39,63] [] 0 0 (by decide)),bk107.1.1.1.1.1⟩,⟨Z1254,(zp true [11,41,47] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2028,(zp true [37,41,62] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨(R Z2838 u120 120),(R (zp false [5,33,57] [] 0 0 (by decide)) u70 70),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z906,(zp true [31,35] [32] 0 1 (by decide)),Z906,Z906⟩,⟨(R u26 Z1425 26),(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2225 43),(zp false [6,23] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3234,(zp false [9,27,29] [] 0 0 (by decide)),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z164,(zb 20 0 (by decide)),(zp false [18,29,53] [] 0 0 (by decide)),Z164⟩,⟨(R u93 Z1076 93),(zp true [7,19,37] [] 0 0 (by decide)),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1652,(R (R (R (zp true [21,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1652,Z1652⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z353,(zb 47 4 (by decide)),(zp false [24,29,63] [] 0 0 (by decide)),Z353⟩,⟨Z1178,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),Z1178,Z1178⟩,⟨Z1877,(zp true [31,37,47] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨Z2664,(R (zp false [5,9,27] [] 0 0 (by decide)) u70 70),Z2664,Z2664⟩⟩,⟨⟨Z599,(zp true [11,41] [32] 0 1 (by decide)),Z599,Z599⟩,⟨(R u26 Z1316 26),(zp true [14,19,26] [] 0 0 (by decide)),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2058,(R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2058,Z2058⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(zp false [6,17,63] [] 0 0 (by decide)),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z962,(zp true [35,38] [32] 0 1 (by decide)),Z962,Z962⟩,⟨(R u93 Z1494 93),(zp true [19,22,26] [] 0 0 (by decide)),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2242,(zp false [17,63] [46] 0 1 (by decide)),Z2242,Z2242⟩,⟨Z3263,(zp false [17,18,51] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(m.conC 0 (by decide)),(zp false [17,27,29] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1000,(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u120 120),Z1000,Z1000⟩,⟨Z1572,(zp true [19,37,47] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk45.1.2.2.1.1,(zp false [23,29] [46] 0 1 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 29 1 (by decide)),(zp false [20,29,30] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1111,(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1111,Z1111⟩,⟨Z1731,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z1731,Z1731⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,20,27] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z389,(m.conC 2 (by decide)),(zp false [27,53,54] [] 0 0 (by decide)),Z389⟩,⟨Z1201,(zp true [11,26,37] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z1955,(zp true [35,37,47] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1387,(zp true [14,26,37] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨(R Z2100 u120 120),(R (R (R (zp true [55,61,62] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3070,(zp false [6,29,63] [] 0 0 (by decide)),Z3070,Z3070⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 5 0 (by decide)),(zp false [17,39,53] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1022,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),Z1022,Z1022⟩,⟨(R u93 Z1602 93),(zp true [21,22,37] [] 0 0 (by decide)),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨bk45.2.1.2.2.1,(zp false [27,53] [40] 1 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z308,(zb 35 1 (by decide)),(zp false [23,24,57] [] 0 0 (by decide)),Z308⟩,⟨(R Z1145 u70 70),(zp true [7,37,47] [] 0 0 (by decide)),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨bk43.1.1.2.1.2.2,(zp true [26,35,62] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,27,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R u78 Z486 78),(zb 62 1 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),(R u78 Z486 78)⟩,⟨Z1233,(zp true [11,35,41] [] 0 0 (by decide)),Z1233,Z1233⟩,⟨(R Z1993 u70 70),(zp true [35,47,62] [] 0 0 (by decide)),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2809 u56 56),(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (R (zp true [22,55] [16] 1 0 (by decide)) u56 56) u120 120),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1412,(zp true [14,35,47] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨Z2200,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),Z2200,Z2200⟩,⟨Z3173,(zp false [9,20,63] [] 0 0 (by decide)),Z3173,Z3173⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 15 3 (by decide)),(zp false [18,23,57] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1038,(zp true [7,14,26] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1623,(R (R (zp true [21,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1623,Z1623⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [51,57] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z336,(zb 41 3 (by decide)),(zp false [23,51,57] [] 0 0 (by decide)),Z336⟩,⟨Z1161,(R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1161,Z1161⟩,⟨Z1856,(R (R (R (zp true [26,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1856,Z1856⟩,⟨bk113.2.1.1.2.1,(zp false [3,51,57] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [7,55] [32] 0 1 (by decide)) u56 56) u120 120),(zp false [33,54,63] [] 0 0 (by decide)),bk107.1.1.1.2.1.2⟩,⟨(R u93 Z1292 93),(zp true [11,41,62] [] 0 0 (by decide)),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2038,(zp true [37,47,62] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z930 u90 90),(zp true [31,47] [16] 1 0 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u26 Z1429 26),(R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨bk107.2.1.1.1.1,(zp false [9,23] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3238,(zp false [9,27,63] [] 0 0 (by decide)),Z3238,Z3238⟩⟩⟩,⟨⟨⟨Z172,(zb 20 5 (by decide)),(zp false [18,33,63] [] 0 0 (by decide)),Z172⟩,⟨Z1095,(R (zp true [7,19,61] [] 0 0 (by decide)) u126 126),Z1095,Z1095⟩,⟨Z1658,(zp true [22,26,47] [] 0 0 (by decide)),Z1658,Z1658⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z357,(zb 48 2 (by decide)),(zp false [24,54,63] [] 0 0 (by decide)),Z357⟩,⟨Z1182,(zp true [11,19,31] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z1881,(zp true [31,37,62] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨(R Z2677 u120 120),(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z611,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),Z611,Z611⟩,⟨(R u26 Z1320 26),(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u120 120),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2067,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z2067,Z2067⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(zp false [6,20,29] [] 0 0 (by decide)),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z983,(zp true [37,38] [32] 0 1 (by decide)),Z983,Z983⟩,⟨(R u93 Z1503 93),(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk43.2.1.2.1.1,(zp false [18,63] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3268,(zp false [17,20,27] [] 0 0 (by decide)),Z3268,Z3268⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zu 63 0 [61,59,31] (by decide)),(zp false [17,23,27] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z989,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z989,Z989⟩,⟨(R u93 (R Z1517 u77 77) 93),(zp true [19,31,35] [] 0 0 (by decide)),(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨bk43.2.1.1.2.2.1,(zp false [20,30] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨Z184,(zb 23 4 (by decide)),(zp false [20,23,27] [] 0 0 (by decide)),Z184⟩,⟨Z1100,(R (R (zp true [7,21,55] [] 0 0 (by decide)) u56 56) u120 120),Z1100,Z1100⟩,⟨Z1669,(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),Z1669,Z1669⟩,⟨bk113.1.1.2.2.1,(zp false [3,17,27] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨(R u16 Z364 16),(zb 51 2 (by decide)),(zp false [27,29,53] [] 0 0 (by decide)),(R u16 Z364 16)⟩,⟨Z1187,(zp true [11,21,22] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1887,(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),Z1887,Z1887⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R Z616 u80 80),(zp true [14,31] [32] 0 1 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u26 Z1325 26),(zp true [14,21,26] [] 0 0 (by decide)),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2079,(R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2079,Z2079⟩,⟨bk43.2.2.2.2.2.1,(zp false [6,23,53] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 0 4 (by decide)),(zp false [17,29,30] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z1005,(zp true [47,62] [16] 1 0 (by decide)),Z1005,Z1005⟩,⟨Z1581,(R (R (zp true [19,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1581,Z1581⟩,⟨bk109.1.2.2.2.1,(zp false [23,57] [40] 1 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 31 1 (by decide)),(zp false [20,30,57] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1122,(zp true [7,31,47] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1756,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1756,Z1756⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,23,29] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(zb 59 4 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),(R (R Z403 u70 70) u80 80)⟩,⟨Z1212,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z1212,Z1212⟩,⟨Z1967,(zp true [35,38,47] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨(R Z2757 u56 56),(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z776 u77 77),(R (R (zp true [21,55] [16] 1 0 (by decide)) u56 56) u120 120),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1392,(zp true [14,26,62] [] 0 0 (by decide)),Z1392,Z1392⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,20] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3077,(zp false [6,53,57] [] 0 0 (by decide)),Z3077,Z3077⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 6 0 (by decide)),(zp false [17,51,63] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1027,(zp true [7,11,26] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z1607,(zp true [21,26,37] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [29,63] [46] 0 1 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z323,(zb 37 4 (by decide)),(zp false [23,27,53] [] 0 0 (by decide)),Z323⟩,⟨Z1150,(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1150,Z1150⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2575,(zp false [3,29,53] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R u78 Z503 78),(zp true [7,11] [16] 1 0 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),(R u78 Z503 78)⟩,⟨Z1244,(zp true [11,35,62] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨Z2017,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),Z2017,Z2017⟩,⟨Z2830,(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),Z2830,Z2830⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [26,37] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u26 Z1417 26),(zp true [14,37,47] [] 0 0 (by decide)),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨Z2205,(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),Z2205,Z2205⟩,⟨Z3182,(zp false [9,23,63] [] 0 0 (by decide)),Z3182,Z3182⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 17 5 (by decide)),(zp false [18,27,53] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1046,(zp true [7,14,47] [] 0 0 (by decide)),Z1046,Z1046⟩,⟨(R u16 Z1631 16),(R (R (zp true [21,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R Z2483 u80 80),(zp false [57,63] [40] 1 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z346,(zb 42 3 (by decide)),(zp false [24,27,29] [] 0 0 (by decide)),Z346⟩,⟨Z1166,(zp true [11,14,21] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1867,(zp true [31,35,38] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨Z2648,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),Z2648,Z2648⟩⟩,⟨⟨(R u16 Z576 16),(zp true [11,21] [16] 1 0 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),(R u16 Z576 16)⟩,⟨(R u26 Z1309 26),(R (R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2047,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z2047,Z2047⟩,⟨Z2949,(R (zp false [5,53,63] [] 0 0 (by decide)) u70 70),Z2949,Z2949⟩⟩,⟨⟨Z936,(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),Z936,Z936⟩,⟨Z1456,(R (R (R (zp true [14,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1456,Z1456⟩,⟨bk107.2.1.1.1.2.2,(zp false [9,63] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3246,(zp false [9,53,57] [] 0 0 (by decide)),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (R (R (zl 63 1 [62,61,59,55,47] (by decide)) u120 120) u124 124) u126 126),(zp false [17,23,57] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z993,(zp true [41,47] [32] 0 1 (by decide)),Z993,Z993⟩,⟨Z1534,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1534,Z1534⟩,⟨bk107.2.1.2.1.1,(zp false [20,53] [40] 1 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨Z188,(zb 25 4 (by decide)),(zp false [20,23,63] [] 0 0 (by decide)),Z188⟩,⟨Z1104,(R (R (zp true [7,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1104,Z1104⟩,⟨(R Z1675 u80 80),(zp true [22,37,47] [] 0 0 (by decide)),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,17,63] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨(R u16 Z368 16),(zb 53 2 (by decide)),(zp false [27,30,57] [] 0 0 (by decide)),(R u16 Z368 16)⟩,⟨Z1192,(zp true [11,21,47] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨bk45.1.1.2.2.1,(R (zp true [31,47,61] [] 0 0 (by decide)) u126 126),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80)⟩,⟨(R u26 Z1331 26),(zp true [14,22,31] [] 0 0 (by decide)),(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨Z2086,(R (R (R (zp true [47,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z2086,Z2086⟩,⟨bk107.2.2.2.2.2.1,(zp false [6,27,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.conC 11 (by decide)),(zp false [17,29,54] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z1009,(R (R (R (zp true [55,61] [16] 1 0 (by decide)) u56 56) u120 120) u126 126),Z1009,Z1009⟩,⟨Z1591,(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),Z1591,Z1591⟩,⟨bk109.1.2.2.1.1,(zp false [24,33] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨(R Z268 u14 14),(m.conC 11 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),(R Z268 u14 14)⟩,⟨Z1128,(zp true [7,31,62] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1774,(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),Z1774,Z1774⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,23,57] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 61 0 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨(R Z1223 u56 56),(zp true [11,31,41] [] 0 0 (by decide)),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1975,(zp true [35,41,47] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨(R (R Z2782 u120 120) u126 126),(R (zp false [5,23,63] [] 0 0 (by decide)) u70 70),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z785 16),(zp true [21,62] [32] 0 1 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1397,(zp true [14,31,47] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨Z2175,(zp false [3,33] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨bk109.2.2.2.2.2.2,(zp false [9,17,27] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨Z88,(zb 11 0 (by decide)),(zp false [17,54,63] [] 0 0 (by decide)),Z88⟩,⟨Z1031,(zp true [7,11,41] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨(R u93 Z1611 93),(zp true [21,26,62] [] 0 0 (by decide)),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [33,53] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z329,(zb 38 3 (by decide)),(zp false [23,29,53] [] 0 0 (by decide)),Z329⟩,⟨Z1154,(R (zp true [7,41,61] [] 0 0 (by decide)) u126 126),Z1154,Z1154⟩,⟨Z1838,(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),Z1838,Z1838⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,33,39] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,19] [32] 0 1 (by decide)),(zp false [30,33,57] [] 0 0 (by decide)),bk43.1.1.1.1.2.2⟩,⟨(R Z1251 u120 120),(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2022,(R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z2022,Z2022⟩,⟨(R Z2835 u120 120),(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [26,55] [16] 1 0 (by decide)) u56 56) u120 120),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1422,(zp true [14,37,62] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk43.2.1.1.1.1,(R (zp false [5,63] [40] 1 0 (by decide)) u70 70),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3220,(zp false [9,24,53] [] 0 0 (by decide)),Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z159,(zb 18 3 (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),Z159⟩,⟨(R Z1067 u29 29),(zp true [7,14,62] [] 0 0 (by decide)),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u16 Z1639 16),(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z350,(zb 47 1 (by decide)),(zp false [24,27,63] [] 0 0 (by decide)),Z350⟩,⟨Z1175,(zp true [11,14,41] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨Z1874,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z1874,Z1874⟩,⟨Z2652,(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),Z2652,Z2652⟩⟩,⟨⟨Z589,(zp true [11,31] [32] 0 1 (by decide)),(zp false [54,57,63] [] 0 0 (by decide)),Z589⟩,⟨(R u26 Z1313 26),(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2051,(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),Z2051,Z2051⟩,⟨(R u26 Z2962 26),(zp false [6,17,29] [] 0 0 (by decide)),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z958,(zp true [31,62] [32] 0 1 (by decide)),Z958,Z958⟩,⟨(R Z1464 u124 124),(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨bk107.1.2.1.2.2.1,(zp false [17,33] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3260,(zp false [17,18,27] [] 0 0 (by decide)),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (R (zl 63 1 [62,59,55,47,31] (by decide)) u120 120) u124 124),(zp false [17,24,39] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z997,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z997,Z997⟩,⟨(R u93 (R u78 Z1548 78) 93),(zp true [19,35,41] [] 0 0 (by decide)),(R u93 (R u78 Z1548 78) 93),(R u93 (R u78 Z1548 78) 93)⟩,⟨bk45.1.2.2.2.2.2,(zp false [20,63] [46] 0 1 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩⟩,⟨⟨Z192,(zb 26 2 (by decide)),(zp false [20,27,53] [] 0 0 (by decide)),Z192⟩,⟨Z1108,(zp true [7,26,31] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.1.1,(zp false [3,18,39] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z372,(zb 54 4 (by decide)),(zp false [27,33,63] [] 0 0 (by decide)),Z372⟩,⟨Z1198,(R (R (zp true [11,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1198,Z1198⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(zp true [19,47] [16] 1 0 (by decide)),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1371,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z1371,Z1371⟩,⟨(R Z2096 u120 120),(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z3063,(zp false [6,29,51] [] 0 0 (by decide)),Z3063,Z3063⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 3 3 (by decide)),(zp false [17,30,63] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z1019,(R (R (zp true [59,61] [16] 1 0 (by decide)) u124 124) u126 126),Z1019,Z1019⟩,⟨(R u93 Z1599 93),(R (R (zp true [19,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨bk45.2.2.1.1.2.1,(zp false [24,63] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨(R Z272 u14 14),(zb 33 4 (by decide)),(zp false [20,54,63] [] 0 0 (by decide)),(R Z272 u14 14)⟩,⟨Z1139,(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),Z1139,Z1139⟩,⟨Z1781,(zp true [26,35,41] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,27,39] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z463,(zb 61 4 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),Z463⟩,⟨Z1229,(R (zp true [11,31,61] [] 0 0 (by decide)) u126 126),Z1229,Z1229⟩,⟨Z1990,(R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1990,Z1990⟩,⟨(R (R Z2786 u120 120) u126 126),(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z795 16),(zp true [22,37] [32] 0 1 (by decide)),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1408,(zp true [14,35,37] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨Z2179,(R (zp false [5,9] [40] 1 0 (by decide)) u70 70),Z2179,Z2179⟩,⟨(R u109 (R u93 Z3151 93) 109),(zp false [9,17,63] [] 0 0 (by decide)),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 14 0 (by decide)),(zp false [18,20,63] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1035,(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),Z1035,Z1035⟩,⟨Z1616,(zp true [21,35,37] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [39,53] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z333,(zb 41 0 (by decide)),(zp false [23,30,63] [] 0 0 (by decide)),Z333⟩,⟨Z1158,(zp true [7,47,62] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1849,(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),Z1849,Z1849⟩,⟨bk113.2.1.2.1.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,37] [32] 0 1 (by decide)),(zp false [33,51,57] [] 0 0 (by decide)),bk107.1.1.1.1.2.1⟩,⟨(R u26 Z1257 26),(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2029,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z2029,Z2029⟩,⟨Z2839,(R (zp false [5,33,63] [] 0 0 (by decide)) u70 70),Z2839,Z2839⟩⟩,⟨⟨Z921,(zp true [31,37] [32] 0 1 (by decide)),Z921,Z921⟩,⟨(R u26 Z1426 26),(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨bk107.1.2.2.2.2.1,(zp false [6,29] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3235,(zp false [9,27,33] [] 0 0 (by decide)),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z165,(zb 20 1 (by decide)),(zp false [18,29,63] [] 0 0 (by decide)),Z165⟩,⟨(R u93 Z1077 93),(zp true [7,19,47] [] 0 0 (by decide)),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1653,(R (R (R (zp true [21,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1653,Z1653⟩,⟨bk49.1.1.2.2.2.1,(R (zp false [3,5,63] [] 0 0 (by decide)) u70 70),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨Z354,(m.conC 10 (by decide)),(zp false [24,39,57] [] 0 0 (by decide)),Z354⟩,⟨Z1179,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z1179,Z1179⟩,⟨Z1878,(R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1878,Z1878⟩,⟨Z2670,(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),Z2670,Z2670⟩⟩,⟨⟨Z605,(zp true [11,47] [32] 0 1 (by decide)),Z605,Z605⟩,⟨(R u26 Z1317 26),(zp true [14,19,35] [] 0 0 (by decide)),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2060,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z2060,Z2060⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(zp false [6,18,23] [] 0 0 (by decide)),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z967,(zp true [35,47] [32] 0 1 (by decide)),Z967,Z967⟩,⟨(R u93 Z1497 93),(zp true [19,22,31] [] 0 0 (by decide)),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk43.2.1.2.1.2.2,(zp false [18,20] [40] 1 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3264,(zp false [17,18,53] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 0 1 (by decide)),(zp false [17,27,51] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1001,(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),Z1001,Z1001⟩,⟨Z1577,(R (R (zp true [19,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1577,Z1577⟩,⟨bk45.1.2.1.2.2.1,(zp false [23,33] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 30 0 (by decide)),(zp false [20,29,51] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1112,(R (zp true [7,26,59] [] 0 0 (by decide)) u124 124),Z1112,Z1112⟩,⟨Z1742,(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),Z1742,Z1742⟩,⟨bk49.1.2.2.1.1,(zp false [3,20,39] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z398,(zb 59 0 (by decide)),(zp false [27,53,57] [] 0 0 (by decide)),Z398⟩,⟨Z1203,(zp true [11,26,41] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨Z1956,(R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1956,Z1956⟩,⟨Z2734,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),Z2734,Z2734⟩⟩,⟨⟨Z750,(R (zp true [19,61] [32] 0 1 (by decide)) u126 126),Z750,Z750⟩,⟨Z1388,(zp true [14,26,47] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨(R Z2101 u120 120),(zp false [20] [40,46] 1 0 (by decide)),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z3073,(zp false [6,30,57] [] 0 0 (by decide)),Z3073,Z3073⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 5 1 (by decide)),(zp false [17,39,57] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1023,(zp true [7,11,14] [] 0 0 (by decide)),Z1023,Z1023⟩,⟨Z1603,(zp true [21,22,47] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk45.2.1.2.2.2.1,(zp false [27,57] [40] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩⟩,⟨⟨Z309,(zb 35 2 (by decide)),(zp false [23,24,63] [] 0 0 (by decide)),Z309⟩,⟨(R Z1146 u70 70),(R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨bk107.1.1.2.1.2.2,(zp true [26,37,47] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.1,(zp false [3,27,63] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R u78 Z492 78),(zb 62 2 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),(R u78 Z492 78)⟩,⟨Z1235,(zp true [11,35,47] [] 0 0 (by decide)),Z1235,Z1235⟩,⟨(R Z1994 u70 70),(R (R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2810 u56 56),(R (zp false [5,27,63] [] 0 0 (by decide)) u70 70),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u16 (R Z799 u14 14) 16),(R (R (zp true [22,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨Z1413,(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1413,Z1413⟩,⟨Z2201,(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),Z2201,Z2201⟩,⟨Z3176,(zp false [9,23,24] [] 0 0 (by decide)),Z3176,Z3176⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 17 0 (by decide)),(zp false [18,24,63] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1039,(zp true [7,14,31] [] 0 0 (by decide)),Z1039,Z1039⟩,⟨Z1625,(zp true [21,35,62] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨Z2435,(zp false [53,57] [40] 1 0 (by decide)),Z2435,Z2435⟩⟩,⟨⟨Z340,(zb 41 4 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),Z340⟩,⟨Z1162,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1162,Z1162⟩,⟨Z1858,(R (R (zp true [26,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1858,Z1858⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,51,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,61] [32] 0 1 (by decide)) u126 126),(zp false [33,57,63] [] 0 0 (by decide)),bk107.1.1.1.2.2.1⟩,⟨(R u93 Z1293 93),(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2041,(R (R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z2041,Z2041⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z931 u90 90),(zp true [31,47] [32] 0 1 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1432,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1432,Z1432⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,27] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3239,(zp false [9,29,57] [] 0 0 (by decide)),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z175,(zb 22 0 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),Z175⟩,⟨Z1096,(zp true [7,19,62] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1660,(R (R (zp true [22,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1660,Z1660⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,6,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨(R u16 Z358 16),(zb 48 4 (by decide)),(zp false [24,57,63] [] 0 0 (by decide)),(R u16 Z358 16)⟩,⟨Z1183,(zp true [11,19,37] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z1882,(R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1882,Z1882⟩,⟨(R Z2678 u124 124),(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z612 u80 80),(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u26 Z1321 26),(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R Z2074 u56 56),(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨Z2999,(zp false [6,20,63] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z984,(zp true [37,41] [32] 0 1 (by decide)),Z984,Z984⟩,⟨(R u93 Z1510 93),(zp true [19,22,62] [] 0 0 (by decide)),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨bk43.2.1.2.2.2.1,(zp false [20,23] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3270,(zp false [17,20,29] [] 0 0 (by decide)),Z3270,Z3270⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
