import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s33526 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 67498689) (lf 16381571008560) (lf 3589)) (node (lf 19795243184144) (lf 16520106008652) (lf 19795243184144) (lf 19795243184144)) (node (lf 99006) (lf 17068241514526) (lf 99006) (lf 99006)) (node (lf 130783) (lf 11700577260552) (lf 130783) (lf 130783))) (node (node (lf 22722974343) (lf 202041) (lf 9023170124238928) (lf 22722974343)) (node (lf 31182900388) (lf 14182019800080) (lf 31182900388) (lf 31182900388)) (node (lf 31325522569) (lf 14182027664430) (lf 31325522569) (lf 31325522569)) (node (lf 32407670441) (lf 18818822156) (lf 32407670441) (lf 32407670441))) (node (node (lf 27824823943) (lf 213361) (lf 27824823943) (lf 27824823943)) (node (lf 12869137) (lf 17068239941656) (lf 12869137) (lf 12869137)) (node (lf 13040393805) (lf 27699232846) (lf 13040393805) (lf 13040393805)) (node (lf 15195757137) (lf 16787446986772) (lf 15195757137) (lf 15195757137))) (node (node (lf 7471476828873860) (lf 13424498599966) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 5588619561984091158) (lf 34141699100) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 126681) (lf 29974093862) (lf 126681) (lf 126681)) (node (lf 65400503) (lf 22295900198) (lf 65400503) (lf 65400503)))) (node (node (node (lf 99987) (lf 203021) (lf 23919097906) (lf 99987)) (node (lf 15692244011682) (lf 13214578389008) (lf 15692244011682) (lf 15692244011682)) (node (lf 28642218693) (lf 8458839066191902) (lf 28642218693) (lf 28642218693)) (node (lf 118467) (lf 13487288907784) (lf 118467) (lf 118467))) (node (node (lf 7048439728771718) (lf 211277) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 28595749) (lf 8953892301238288) (lf 28595749) (lf 28595749)) (node (lf 61710027) (lf 13769712373812) (lf 61710027) (lf 61710027)) (node (lf 8742248285573288) (lf 9023573314296844) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 10884489743) (lf 210303) (lf 10884489743) (lf 10884489743)) (node (lf 24609384083) (lf 8953893374980120) (lf 24609384083) (lf 24609384083)) (node (lf 28105874121) (lf 8458432386473032) (lf 28105874121) (lf 28105874121)) (node (lf 6633810031209914416) (lf 8385584908751908) (lf 6633810031209914416) (lf 6633810031209914416))) (node (node (lf 78361) (lf 17480961031198) (lf 78361) (lf 78361)) (node (lf 16255315481) (lf 33317503004) (lf 16255315481) (lf 16255315481)) (node (lf 23374361) (lf 28374507568) (lf 23374361) (lf 23374361)) (node (lf 6777925770114281528) (lf 12254897004586) (lf 6777925770114281528) (lf 6777925770114281528)))) (node (node (node (lf 39131781) (lf 218399) (lf 17623358165048) (lf 39131781)) (node (lf 31052357287) (lf 17061789054992) (lf 31052357287) (lf 31052357287)) (node (lf 54366919) (lf 12392079583272) (lf 54366919) (lf 54366919)) (node (lf 30722629) (lf 10189287729164) (lf 30722629) (lf 30722629))) (node (node (lf 7610893) (lf 221525) (lf 7610893) (lf 7610893)) (node (lf 8468586027) (lf 6344065068055576) (lf 8468586027) (lf 8468586027)) (node (lf 27567950477) (lf 8742241143152692) (lf 27567950477) (lf 27567950477)) (node (lf 17075330607) (lf 17611278546958) (lf 17075330607) (lf 17075330607))) (node (node (lf 19498866824) (lf 13421544225816) (lf 19498866824) (lf 19498866824)) (node (lf 7126927893) (lf 14041341775900) (lf 7126927893) (lf 7126927893)) (node (lf 43603) (lf 17483234328660) (lf 43603) (lf 43603)) (node (lf 64874163) (lf 15964957601828) (lf 64874163) (lf 64874163))) (node (node (lf 41760395) (lf 24201969716) (lf 41760395) (lf 41760395)) (node (lf 46748826) (lf 13217534860318) (lf 46748826) (lf 46748826)) (node (lf 63069) (lf 28354108) (lf 63069) (lf 63069)) (node (lf 67234012) (lf 15965762910250) (lf 67234012) (lf 67234012)))) (node (node (node (lf 43851399) (lf 216367) (lf 31166877756) (lf 43851399)) (node (lf 14103629321) (lf 13216725880848) (lf 14103629321) (lf 14103629321)) (node (lf 14112033289) (lf 14041347037224) (lf 14112033289) (lf 14112033289)) (node (lf 64872167) (lf 8385306809617420) (lf 64872167) (lf 64872167))) (node (node (lf 10615537167) (lf 204131) (lf 10615537167) (lf 10615537167)) (node (lf 25681548967) (lf 7471064494922776) (lf 25681548967) (lf 25681548967)) (node (lf 6020685853485730830) (lf 17066889363510) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34288819887) (lf 8596688995374100) (lf 34288819887) (lf 34288819887))) (node (node (lf 7121154581) (lf 26220194844) (lf 7121154581) (lf 7121154581)) (node (lf 32930883237) (lf 25817016348) (lf 32930883237) (lf 32930883237)) (node (lf 29718055573) (lf 28358768660) (lf 29718055573) (lf 29718055573)) (node (lf 65399509) (lf 9021514951204900) (lf 65399509) (lf 65399509))) (node (node (lf 25677346447) (lf 50380867) (lf 25677346447) (lf 25677346447)) (node (lf 25954184863) (lf 8738115021727774) (lf 25954184863) (lf 25954184863)) (node (lf 15285306889370) (lf 9776431897608) (lf 15285306889370) (lf 15285306889370)) (node (lf 17626476166334) (lf 31165804592) (lf 17626476166334) (lf 17626476166334))))) (node (node (node (node (lf 71301) (lf 199939) (lf 31166877744) (lf 71301)) (node (lf 20003) (lf 28505325652) (lf 20003) (lf 20003)) (node (lf 67207870) (lf 8458014432464926) (lf 67207870) (lf 67207870)) (node (lf 52837) (lf 11700592989192) (lf 52837) (lf 52837))) (node (node (lf 22720877189) (lf 208189) (lf 22720877189) (lf 22720877189)) (node (lf 87595) (lf 17068237844496) (lf 87595) (lf 87595)) (node (lf 8177645701663940) (lf 17068245708846) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 32407669449) (lf 18818824204) (lf 32407669449) (lf 32407669449))) (node (node (lf 7259957204161670) (lf 219505) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 15179472401) (lf 14039199553560) (lf 15179472401) (lf 15179472401)) (node (lf 15187877449) (lf 28504539220) (lf 15187877449) (lf 15187877449)) (node (lf 15195755057) (lf 16787447011348) (lf 15195755057) (lf 15195755057))) (node (node (lf 14430743) (lf 26222869534) (lf 14430743) (lf 14430743)) (node (lf 33201942183) (lf 16519547359260) (lf 33201942183) (lf 33201942183)) (node (lf 108183) (lf 17620549566502) (lf 108183) (lf 108183)) (node (lf 66973367) (lf 22308483110) (lf 66973367) (lf 66973367)))) (node (node (node (lf 5509637) (lf 206095) (lf 16791473543218) (lf 5509637)) (node (lf 85543) (lf 10464712994832) (lf 85543) (lf 85543)) (node (lf 30791801541) (lf 17063668138014) (lf 30791801541) (lf 30791801541)) (node (lf 120483) (lf 16373517940744) (lf 120483) (lf 120483))) (node (node (lf 37558923) (lf 218445) (lf 37558923) (lf 37558923)) (node (lf 16015909) (lf 12389920552984) (lf 16015909) (lf 16015909)) (node (lf 14651005509) (lf 16518491463732) (lf 14651005509) (lf 14651005509)) (node (lf 29152811) (lf 11426520386574) (lf 29152811) (lf 29152811))) (node (node (lf 12853773) (lf 217471) (lf 12853773) (lf 12853773)) (node (lf 48064147) (lf 12528165338140) (lf 48064147) (lf 48064147)) (node (lf 28105872017) (lf 17481623715912) (lf 28105872017) (lf 28105872017)) (node (lf 32409244369) (lf 13491046998052) (lf 32409244369) (lf 32409244369))) (node (node (lf 14955017) (lf 26216546344) (lf 14955017) (lf 14955017)) (node (lf 16255308313) (lf 6344753068134430) (lf 16255308313) (lf 16255308313)) (node (lf 31765065) (lf 58513456) (lf 31765065) (lf 31765065)) (node (lf 34559355625) (lf 15965762904106) (lf 34559355625) (lf 34559355625)))) (node (node (node (lf 51718789) (lf 199973) (lf 25529711676) (lf 51718789)) (node (lf 8104935117636742) (lf 6344063994313744) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 54365831) (lf 12529518537768) (lf 54365831) (lf 54365831)) (node (lf 61196997) (lf 9017388561344524) (lf 61196997) (lf 61196997))) (node (node (lf 20199949) (lf 218455) (lf 20199949) (lf 20199949)) (node (lf 6589009423) (lf 7188490004479000) (lf 6589009423) (lf 6589009423)) (node (lf 29715958413) (lf 14044590807094) (lf 29715958413) (lf 29715958413)) (node (lf 6597710796861000750) (lf 11289873106964) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 27955371144) (lf 26222866456) (lf 27955371144) (lf 27955371144)) (node (lf 8202250773) (lf 16515252375580) (lf 8202250773) (lf 8202250773)) (node (lf 108179) (lf 17074673999968) (lf 108179) (lf 108179)) (node (lf 15733664309) (lf 13078728570916) (lf 15733664309) (lf 15733664309))) (node (node (lf 16005659) (lf 14044993460278) (lf 16005659) (lf 16005659)) (node (lf 97855) (lf 7471065300229150) (lf 97855) (lf 97855)) (node (lf 38427) (lf 31999188028) (lf 38427) (lf 38427)) (node (lf 125148) (lf 17615036643370) (lf 125148) (lf 125148)))) (node (node (node (lf 6977933276680327) (lf 203057) (lf 31972710460) (lf 6977933276680327)) (node (lf 7661177353) (lf 6415532250651664) (lf 7661177353) (lf 7661177353)) (node (lf 5911824443228325896) (lf 14591102855208) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 60657319) (lf 8385581687526412) (lf 60657319) (lf 60657319))) (node (node (lf 21378702987) (lf 202089) (lf 21378702987) (lf 21378702987)) (node (lf 32128196267) (lf 13218607033368) (lf 32128196267) (lf 32128196267)) (node (lf 32132931215) (lf 14595422988360) (lf 32132931215) (lf 32132931215)) (node (lf 34288291535) (lf 17612083847188) (lf 34288291535) (lf 34288291535))) (node (node (lf 4973805503337735172) (lf 51216412) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 32796664996) (lf 14592978742300) (lf 32796664996) (lf 32796664996)) (node (lf 8600134121530516) (lf 28362956836) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 33484548789) (lf 16789594495012) (lf 33484548789) (lf 33484548789))) (node (node (lf 15281266961550) (lf 32262643779) (lf 15281266961550) (lf 15281266961550)) (node (lf 34276212383) (lf 7260508821941278) (lf 34276212383) (lf 34276212383)) (node (lf 25475613) (lf 10188764489736) (lf 25475613) (lf 25475613)) (node (lf 131713) (lf 25517652016) (lf 131713) (lf 131713))))) (node (node (node (node (lf 71303) (lf 209815) (lf 34393348144) (lf 71303)) (node (lf 85667) (lf 34142485600) (lf 85667) (lf 85667)) (node (lf 102083) (lf 8458289310373918) (lf 102083) (lf 102083)) (node (lf 6381115388755739682) (lf 15961199501320) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 22722978441) (lf 222127) (lf 22722978441) (lf 22722978441)) (node (lf 61691531) (lf 8739762410133520) (lf 61691531) (lf 61691531)) (node (lf 8177645701663880) (lf 14179591298094) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 33483510473) (lf 7331837223405580) (lf 33483510473) (lf 33483510473))) (node (node (lf 74257) (lf 213369) (lf 74257) (lf 74257)) (node (lf 15179469329) (lf 8458838260885528) (lf 15179469329) (lf 15179469329)) (node (lf 15187876425) (lf 32262643808) (lf 15187876425) (lf 15187876425)) (node (lf 15195230801) (lf 11429460593700) (lf 15195230801) (lf 15195230801))) (node (node (lf 40185479) (lf 14590448019486) (lf 40185479) (lf 40185479)) (node (lf 16929599868054) (lf 27674057756) (lf 16929599868054) (lf 16929599868054)) (node (lf 126663) (lf 28364560426) (lf 126663) (lf 126663)) (node (lf 17345866345) (lf 15965226039334) (lf 17345866345) (lf 17345866345)))) (node (node (node (lf 18094597) (lf 212253) (lf 31165806648) (lf 18094597)) (node (lf 5299825684777029154) (lf 10877012555792) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 7473132551373956) (lf 8953894180286494) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 8530729332999330) (lf 14311933124616) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 40705675) (lf 216399) (lf 40705675) (lf 40705675)) (node (lf 28604977) (lf 14039194286104) (lf 28604977) (lf 28604977)) (node (lf 5984586550283113540) (lf 8458017385254964) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 32005526698) (lf 19074674702) (lf 32005526698) (lf 32005526698))) (node (node (lf 21242377) (lf 26210220048) (lf 21242377) (lf 21242377)) (node (lf 92725) (lf 16513910193180) (lf 92725) (lf 92725)) (node (lf 32401365649) (lf 17069842153548) (lf 32401365649) (lf 32401365649)) (node (lf 34423037160) (lf 16789594464292) (lf 34423037160) (lf 34423037160))) (node (node (lf 14863981684872) (lf 26222877742) (lf 14863981684872) (lf 14863981684872)) (node (lf 10985778092986392) (lf 7189178004557854) (lf 10985778092986392) (lf 10985778092986392)) (node (lf 65385173) (lf 28366657586) (lf 65385173) (lf 65385173)) (node (lf 17625670871272) (lf 12254898578474) (lf 17625670871272) (lf 17625670871272)))) (node (node (node (lf 10228231) (lf 197927) (lf 26335021116) (lf 10228231)) (node (lf 7661178405) (lf 7188488930737168) (lf 7661178405) (lf 7661178405)) (node (lf 10890808901) (lf 14182026091560) (lf 10890808901) (lf 10890808901)) (node (lf 60132005) (lf 8174063136557068) (lf 60132005) (lf 60132005))) (node (node (lf 19364385924) (lf 211297) (lf 19364385924) (lf 19364385924)) (node (lf 14911036943) (lf 8455127409114136) (lf 14911036943) (lf 14911036943)) (node (lf 15146256012428) (lf 16518491988022) (lf 15146256012428) (lf 15146256012428)) (node (lf 6597710727469374510) (lf 11289886738452) (lf 6597710727469374510) (lf 6597710727469374510))) (node (node (lf 39660179) (lf 26212352024) (lf 39660179) (lf 39660179)) (node (lf 15718443541) (lf 25815440412) (lf 15718443541) (lf 15718443541)) (node (lf 6128138514200037396) (lf 28355616776) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 15729994293) (lf 22040049700) (lf 15729994293) (lf 15729994293))) (node (node (lf 8194894349) (lf 27430831692) (lf 8194894349) (lf 8194894349)) (node (lf 17062190623) (lf 8948808938970142) (lf 17062190623) (lf 17062190623)) (node (lf 113363) (lf 16383609986128) (lf 113363) (lf 113363)) (node (lf 6886012574028577854) (lf 16378081368106) (lf 6886012574028577854) (lf 6886012574028577854)))) (node (node (node (lf 4757210232804084740) (lf 205107) (lf 17624968783932) (lf 4757210232804084740)) (node (lf 14107828777) (lf 8737700825816080) (lf 14107828777) (lf 14107828777)) (node (lf 31325523653) (lf 8742239532539944) (lf 31325523653) (lf 31325523653)) (node (lf 15194165801) (lf 13487825772556) (lf 15194165801) (lf 15194165801))) (node (node (lf 23526186631) (lf 200045) (lf 23526186631) (lf 23526186631)) (node (lf 32123997839) (lf 8738251655375896) (lf 32123997839) (lf 32123997839)) (node (lf 32132402831) (lf 17481641032776) (lf 32132402831) (lf 32132402831)) (node (lf 8953355324476590) (lf 12251959419924) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 28635900563) (lf 51167260) (lf 28635900563) (lf 28635900563)) (node (lf 93751) (lf 17479207775260) (lf 93751) (lf 93751)) (node (lf 61017) (lf 28362962980) (lf 61017) (lf 61017)) (node (lf 8742593090398388) (lf 11704606938150) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 25443869) (lf 34141718142) (lf 25443869) (lf 25443869)) (node (lf 50159263) (lf 8738252460682270) (lf 50159263) (lf 50159263)) (node (lf 58043085) (lf 11288263542792) (lf 58043085) (lf 58043085)) (node (lf 17345864289) (lf 28342320) (lf 17345864289) (lf 17345864289))))) (node (node (node (node (lf 75403) (lf 201993) (lf 14317562916914) (lf 75403)) (node (lf 5263726380768838660) (lf 5569595485728784) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 13576213061) (lf 8458426749328414) (lf 13576213061) (lf 13576213061)) (node (lf 117443) (lf 15961199505416) (lf 117443) (lf 117443))) (node (node (lf 5921439234722948) (lf 209221) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 12867085) (lf 17061789089808) (lf 12867085) (lf 12867085)) (node (lf 28089931) (lf 17065815621678) (lf 28089931) (lf 28089931)) (node (lf 8742248285587656) (lf 9023160997433356) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 4464137) (lf 219513) (lf 4464137) (lf 4464137)) (node (lf 10770135703634962) (lf 17062862831640) (lf 10770135703634962) (lf 10770135703634962)) (node (lf 15192072777) (lf 17487009741936) (lf 15192072777) (lf 15192072777)) (node (lf 15195218481) (lf 11704335356964) (lf 15195218481) (lf 15195218481))) (node (node (lf 41758343) (lf 16518888349726) (lf 41758343) (lf 41758343)) (node (lf 7664855577) (lf 16521157978140) (lf 7664855577) (lf 7664855577)) (node (lf 111193) (lf 55343152) (lf 111193) (lf 111193)) (node (lf 6777925770117435480) (lf 17614499772454) (lf 6777925770117435480) (lf 6777925770117435480)))) (node (node (node (lf 37032581) (lf 210207) (lf 34393323576) (lf 37032581)) (node (lf 23532490375) (lf 14038120544272) (lf 23532490375) (lf 23532490375)) (node (lf 101959) (lf 8456229068233768) (lf 101959) (lf 101959)) (node (lf 27576901) (lf 9776984497164) (lf 27576901) (lf 27576901))) (node (node (lf 53302923) (lf 211285) (lf 53302923) (lf 53302923)) (node (lf 28592653) (lf 17062862796824) (lf 28592653) (lf 28592653)) (node (lf 5984586549879670796) (lf 14592713467956) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 29678157) (lf 14312731080718) (lf 29678157) (lf 29678157))) (node (node (lf 19499129481) (lf 25812606992) (lf 19499129481) (lf 19499129481)) (node (lf 15718443571) (lf 12392068042780) (lf 15718443571) (lf 15718443571)) (node (lf 8458639374389392) (lf 17070110589006) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 124531) (lf 7330603494040612) (lf 124531) (lf 124531))) (node (node (lf 29031213192) (lf 16518892544046) (lf 29031213192) (lf 29031213192)) (node (lf 47011483) (lf 8737290388000798) (lf 47011483) (lf 47011483)) (node (lf 65385113) (lf 31197024312) (lf 65385113) (lf 65385113)) (node (lf 17625670340824) (lf 22845354026) (lf 17625670340824) (lf 17625670340824)))) (node (node (node (lf 39654023) (lf 207143) (lf 15970863194172) (lf 39654023)) (node (lf 6587436553) (lf 8455126335372304) (lf 6587436553) (lf 6587436553)) (node (lf 14112034313) (lf 17068244135976) (lf 14112034313) (lf 14112034313)) (node (lf 62771943) (lf 11426238319628) (lf 62771943) (lf 62771943))) (node (node (lf 27417449604) (lf 218465) (lf 27417449604) (lf 27417449604)) (node (lf 14914706983) (lf 11565298372632) (lf 14914706983) (lf 14914706983)) (node (lf 14919441935) (lf 14043226085430) (lf 14919441935) (lf 14919441935)) (node (lf 34288819943) (lf 6274520420209684) (lf 34288819943) (lf 34288819943))) (node (node (lf 47001235) (lf 26213891100) (lf 47001235) (lf 47001235)) (node (lf 15717386773) (lf 23379074076) (lf 15717386773) (lf 15717386773)) (node (lf 32940337861) (lf 17620541702152) (lf 32940337861) (lf 32940337861)) (node (lf 33484564149) (lf 13078740630564) (lf 33484564149) (lf 33484564149))) (node (node (lf 16530967) (lf 28504573524) (lf 16530967) (lf 16530967)) (node (lf 50691759) (lf 7190002638284830) (lf 50691759) (lf 50691759)) (node (lf 114331) (lf 5216926054750216) (lf 114331) (lf 114331)) (node (lf 34560929519) (lf 23906509872) (lf 34560929519) (lf 34560929519)))) (node (node (node (lf 4758337233298133508) (lf 214327) (lf 9023168513626180) (lf 4758337233298133508)) (node (lf 31317118629) (lf 12526297312272) (lf 31317118629) (lf 31317118629)) (node (lf 29180138181) (lf 13218612800558) (lf 29180138181) (lf 29180138181)) (node (lf 6489413298765205544) (lf 16374054805516) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 27829019279) (lf 203119) (lf 27829019279) (lf 27829019279)) (node (lf 16378768215182) (lf 14182021897240) (lf 16378768215182) (lf 16378768215182)) (node (lf 8389164252630158) (lf 16520105222220) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 8953285932850350) (lf 16787446984724) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 28635900549) (lf 11566791020574) (lf 28635900549) (lf 28635900549)) (node (lf 15988453943) (lf 28504533020) (lf 15988453943) (lf 15988453943)) (node (lf 6165082517612825622) (lf 28362987556) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 33353271) (lf 22308479014) (lf 33353271) (lf 33353271))) (node (node (lf 7614993) (lf 14595423774792) (lf 7614993) (lf 7614993)) (node (lf 34275684015) (lf 14182023470110) (lf 34275684015) (lf 34275684015)) (node (lf 48719) (lf 11425701448712) (lf 48719) (lf 48719)) (node (lf 34560930545) (lf 25529711664) (lf 34560930545) (lf 34560930545)))))) (node (node (node (node (node (lf 9733) (lf 67494593) (lf 15970863194160) (lf 9733)) (node (lf 19804102078480) (lf 17482178690124) (lf 19804102078480) (lf 19804102078480)) (node (lf 67207870) (lf 17480558378014) (lf 67207870) (lf 67207870)) (node (lf 114335) (lf 11700579357704) (lf 114335) (lf 114335))) (node (node (lf 27017941639) (lf 205113) (lf 16383181641808) (lf 27017941639)) (node (lf 15965644998792) (lf 14594336663568) (lf 15965644998792) (lf 15965644998792)) (node (lf 31329723081) (lf 14594344527918) (lf 31329723081) (lf 31329723081)) (node (lf 33481412265) (lf 13487825778700) (lf 33481412265) (lf 33481412265))) (node (node (lf 27829026447) (lf 215409) (lf 27829026447) (lf 27829026447)) (node (lf 29647407) (lf 17480556805144) (lf 29647407) (lf 29647407)) (node (lf 15187877453) (lf 16520373657678) (lf 15187877453) (lf 15187877453)) (node (lf 15195757105) (lf 17612083853332) (lf 15195757105) (lf 15195757105))) (node (node (lf 14592727393412) (lf 12528863702046) (lf 14592727393412) (lf 14592727393412)) (node (lf 5588619561984085014) (lf 14183076237340) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 111255) (lf 29974097958) (lf 111255) (lf 111255)) (node (lf 66973427) (lf 13491315437606) (lf 66973427) (lf 66973427)))) (node (node (node (lf 6836920372497540) (lf 197903) (lf 16791473518642) (lf 6836920372497540)) (node (lf 15690632610948) (lf 7188076613873680) (lf 15690632610948) (lf 15690632610948)) (node (lf 27567426181) (lf 8740314044999710) (lf 27567426181) (lf 27567426181)) (node (lf 118435) (lf 14311925774344) (lf 118435) (lf 118435))) (node (node (lf 7048439728771716) (lf 212301) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 16012813) (lf 10878086297624) (lf 16012813) (lf 16012813)) (node (lf 54367883) (lf 14182029237300) (lf 54367883) (lf 54367883)) (node (lf 8742248285049000) (lf 11289065703438) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 4463113) (lf 211867) (lf 4463113) (lf 4463113)) (node (lf 32662973107) (lf 11566088993820) (lf 32662973107) (lf 32662973107)) (node (lf 32401366733) (lf 14595397822536) (lf 32401366733) (lf 32401366733)) (node (lf 6633810031208865840) (lf 22026412068) (lf 6633810031208865840) (lf 6633810031208865840))) (node (node (lf 6564361) (lf 25813927464) (lf 6564361) (lf 6564361)) (node (lf 7664325145) (lf 17074673999900) (lf 7664325145) (lf 7664325145)) (node (lf 25473609) (lf 31193878576) (lf 25473609) (lf 25473609)) (node (lf 6777925769845846072) (lf 22831718442) (lf 6777925769845846072) (lf 6777925769845846072)))) (node (node (node (lf 43326085) (lf 205089) (lf 32779589688) (lf 43326085)) (node (lf 6415535501558918) (lf 17474107488272) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 60658375) (lf 8456641385097256) (lf 60658375) (lf 60658375)) (node (lf 30722597) (lf 10189288777740) (lf 30722597) (lf 30722597))) (node (node (lf 10342375949) (lf 210263) (lf 10342375949) (lf 10342375949)) (node (lf 6589011471) (lf 6414433812757528) (lf 6589011471) (lf 6589011471)) (node (lf 29717011141) (lf 8953347377258548) (lf 29717011141) (lf 29717011141)) (node (lf 15195741743) (lf 16374323271694) (lf 15195741743) (lf 15195741743))) (node (node (lf 14313150027912) (lf 13423691717656) (lf 14313150027912) (lf 14313150027912)) (node (lf 15717393957) (lf 14178781253660) (lf 15717393957) (lf 15717393957)) (node (lf 109267) (lf 8742245438120020) (lf 109267) (lf 109267)) (node (lf 16937804211378) (lf 22040047652) (lf 16937804211378) (lf 16937804211378))) (node (node (lf 81563) (lf 26219692084) (lf 81563) (lf 81563)) (node (lf 25548117146) (lf 7048852832017438) (lf 25548117146) (lf 25548117146)) (node (lf 63059) (lf 55367740) (lf 63059) (lf 63059)) (node (lf 131316) (lf 22845356074) (lf 131316) (lf 131316)))) (node (node (node (lf 52240007) (lf 219439) (lf 16386402865212) (lf 52240007)) (node (lf 7663276581) (lf 7189176125509648) (lf 7663276581) (lf 7663276581)) (node (lf 14114132489) (lf 8458290652551208) (lf 14114132489) (lf 14114132489)) (node (lf 62770887) (lf 11701114131468) (lf 62770887) (lf 62770887))) (node (node (lf 4865508142411944966) (lf 207203) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 23533014671) (lf 11977615236120) (lf 23533014671) (lf 23533014671)) (node (lf 6020685853350202382) (lf 17479207796790) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 32409231023) (lf 19879976980) (lf 32409231023) (lf 32409231023))) (node (node (lf 11416121877) (lf 50349596) (lf 11416121877) (lf 11416121877)) (node (lf 32930883221) (lf 24184383516) (lf 32930883221) (lf 32930883221)) (node (lf 32939281045) (lf 16383594257428) (lf 32939281045) (lf 32939281045)) (node (lf 65399477) (lf 15964958674980) (lf 65399477) (lf 65399477))) (node (node (lf 15277104901262) (lf 51216480) (lf 15277104901262) (lf 15277104901262)) (node (lf 34276212407) (lf 8949221255833630) (lf 34276212407) (lf 34276212407)) (node (lf 113245) (lf 9776435043336) (lf 113245) (lf 113245)) (node (lf 17626474069182) (lf 28340272) (lf 17626474069182) (lf 17626474069182))))) (node (node (node (node (lf 75397) (lf 203659) (lf 16386402865200) (lf 75397)) (node (lf 22051) (lf 32263430240) (lf 22051) (lf 22051)) (node (lf 131265) (lf 8739489411272734) (lf 131265) (lf 131265)) (node (lf 58981) (lf 18268315656) (lf 58981) (lf 58981))) (node (node (lf 27015844485) (lf 197951) (lf 27015844485) (lf 27015844485)) (node (lf 10492233332311050) (lf 17480554707984) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 7614145052117128) (lf 17480562572334) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 32407669417) (lf 16374054811660) (lf 32407669417) (lf 32407669417))) (node (node (lf 7259959083474570) (lf 209269) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 12866065) (lf 8458288505067544) (lf 12866065) (lf 12866065)) (node (lf 15192072783) (lf 16521178964052) (lf 15192072783) (lf 15192072783)) (node (lf 17343766065) (lf 9023574388038676) (lf 17343766065) (lf 17343766065))) (node (node (lf 14433815) (lf 13770109259806) (lf 14433815) (lf 14433815)) (node (lf 13081309170838) (lf 14595931543580) (lf 13081309170838) (lf 13081309170838)) (node (lf 114375) (lf 28364529706) (lf 114375) (lf 114375)) (node (lf 64868023) (lf 13078997006374) (lf 64868023) (lf 64868023)))) (node (node (node (lf 9703941) (lf 216337) (lf 25517652024) (lf 9703941)) (node (lf 7394316839) (lf 8454714018508816) (lf 7394316839) (lf 7394316839)) (node (lf 28642216581) (lf 17475986571294) (lf 28642216581) (lf 28642216581)) (node (lf 124611) (lf 17610473240584) (lf 124611) (lf 124611))) (node (node (lf 40704651) (lf 210255) (lf 40704651) (lf 40704651)) (node (lf 12864013) (lf 12527360030744) (lf 12864013) (lf 12864013)) (node (lf 10891856397) (lf 17068247281716) (lf 10891856397) (lf 10891856397)) (node (lf 62772939) (lf 11701385712654) (lf 62772939) (lf 62772939))) (node (node (lf 21242381) (lf 219519) (lf 21242381) (lf 21242381)) (node (lf 63794867) (lf 25811237916) (lf 63794867) (lf 63794867)) (node (lf 32401366673) (lf 8458432923343948) (lf 32401366673) (lf 32401366673)) (node (lf 34557255377) (lf 14315683864612) (lf 34557255377) (lf 34557255377))) (node (node (lf 20574972553) (lf 16518890971176) (lf 20574972553) (lf 20574972553)) (node (lf 10981448363298840) (lf 6415121812836382) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 23368217) (lf 31999188016) (lf 23368217) (lf 23368217)) (node (lf 34559355609) (lf 22845349930) (lf 34559355609) (lf 34559355609)))) (node (node (node (lf 51726981) (lf 204069) (lf 17617720998972) (lf 51726981)) (node (lf 8104935922943110) (lf 6414432739015696) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 60657287) (lf 8949360036965416) (lf 60657287) (lf 60657287)) (node (lf 61196965) (lf 5992632050796556) (lf 61196965) (lf 61196965))) (node (node (lf 4830534739116168196) (lf 210267) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 14911036967) (lf 7258858749180952) (lf 14911036967) (lf 14911036967)) (node (lf 15146256012484) (lf 14182029761590) (lf 15146256012484) (lf 15146256012484)) (node (lf 6597218146260130862) (lf 11289874155540) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 27955370120) (lf 13770107686936) (lf 27955370120) (lf 27955370120)) (node (lf 15719494197) (lf 17065010286620) (lf 15719494197) (lf 15719494197)) (node (lf 109141) (lf 17486992433248) (lf 109141) (lf 109141)) (node (lf 16271067733) (lf 13491047004196) (lf 16271067733) (lf 16271067733))) (node (node (lf 7612941) (lf 26220216374) (lf 7612941) (lf 7612941)) (node (lf 8470158879) (lf 11978420542494) (lf 8470158879) (lf 8470158879)) (node (lf 63003) (lf 34415116348) (lf 63003) (lf 63003)) (node (lf 130687) (lf 13491862800426) (lf 130687) (lf 130687)))) (node (node (node (lf 70153) (lf 207153) (lf 32779589692) (lf 70153)) (node (lf 14107824677) (lf 13217531190288) (lf 14107824677) (lf 14107824677)) (node (lf 5912387942937561096) (lf 16515252404264) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 119401) (lf 12250870472716) (lf 119401) (lf 119401))) (node (node (lf 23526186635) (lf 204137) (lf 23526186635) (lf 23526186635)) (node (lf 32123999887) (lf 7471614250740760) (lf 32123999887) (lf 32123999887)) (node (lf 32132404935) (lf 26893926472) (lf 32132404935) (lf 32132404935)) (node (lf 34288291503) (lf 12251945788436) (lf 34288291503) (lf 34288291503))) (node (node (lf 4974933052512019460) (lf 26894700572) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 32796664980) (lf 24452819996) (lf 32796664980) (lf 32796664980)) (node (lf 8599858840176788) (lf 29973569572) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 64342741) (lf 17614231361572) (lf 64342741) (lf 64342741))) (node (node (lf 7824008685366414) (lf 32263471216) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 50163375) (lf 7471615056047134) (lf 50163375) (lf 50163375)) (node (lf 24422989) (lf 5851894024521736) (lf 24422989) (lf 24422989)) (node (lf 17347441265) (lf 26324531248) (lf 17347441265) (lf 17347441265))))) (node (node (node (node (lf 75399) (lf 220075) (lf 16799526607920) (lf 75399)) (node (lf 87715) (lf 17487010528368) (lf 87715) (lf 87715)) (node (lf 104131) (lf 8739764289181726) (lf 104131) (lf 104131)) (node (lf 118501) (lf 18281947144) (lf 118501) (lf 118501))) (node (node (lf 27017945737) (lf 200005) (lf 27017945737) (lf 27017945737)) (node (lf 16103756350602) (lf 8739899849088016) (lf 16103756350602) (lf 16103756350602)) (node (lf 8177645701662856) (lf 8458428896812078) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 33483510441) (lf 13487836268556) (lf 33483510441) (lf 33483510441))) (node (node (lf 2285640201) (lf 214393) (lf 2285640201) (lf 2285640201)) (node (lf 10703752285147152) (lf 8740313239693336) (lf 10703752285147152) (lf 10703752285147152)) (node (lf 10891858449) (lf 33336389728) (lf 10891858449) (lf 10891858449)) (node (lf 15195230769) (lf 7329778860313636) (lf 15195230769) (lf 15195230769))) (node (node (lf 48050839) (lf 14594742986782) (lf 48050839) (lf 48050839)) (node (lf 16930540702870) (lf 16520352668700) (lf 16930540702870) (lf 16930540702870)) (node (lf 102039) (lf 28366627888) (lf 102039) (lf 102039)) (node (lf 17345866297) (lf 22308485158) (lf 17345866297) (lf 17345866297)))) (node (node (node (lf 9710085) (lf 215325) (lf 28342328) (lf 9710085)) (node (lf 5299825134215644166) (lf 11564209944592) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8036082504795268) (lf 6415535471877160) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 117349) (lf 5850382732893196) (lf 117349) (lf 117349))) (node (node (lf 44899979) (lf 218447) (lf 44899979) (lf 44899979)) (node (lf 28598797) (lf 14588952197144) (lf 28598797) (lf 28598797)) (node (lf 5984022775292528652) (lf 8739492364062772) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 15195231821) (lf 14312731078670) (lf 15195231821) (lf 15195231821))) (node (node (lf 10884489737) (lf 11222518873104) (lf 10884489737) (lf 10884489737)) (node (lf 8202250803) (lf 17063668104220) (lf 8202250803) (lf 8202250803)) (node (lf 32401363601) (lf 17482160586828) (lf 32401363601) (lf 32401363601)) (node (lf 32408981712) (lf 17614231330852) (lf 32408981712) (lf 32408981712))) (node (node (lf 29031214228) (lf 13770113454126) (lf 29031214228) (lf 29031214228)) (node (lf 50161323) (lf 7259546749259806) (lf 50161323) (lf 50161323)) (node (lf 56994457) (lf 55343160) (lf 56994457) (lf 56994457)) (node (lf 17625670871256) (lf 12254912209962) (lf 17625670871256) (lf 17625670871256)))) (node (node (node (lf 10231303) (lf 200999) (lf 16381571008572) (lf 10231303)) (node (lf 5513169417) (lf 7258857675439120) (lf 5513169417) (lf 5513169417)) (node (lf 9816541705) (lf 14594342955048) (lf 9816541705) (lf 9816541705)) (node (lf 29151847) (lf 11288812996620) (lf 29151847) (lf 29151847))) (node (node (lf 14038137640068) (lf 213345) (lf 14038137640068) (lf 14038137640068)) (node (lf 6319525391) (lf 8736602387921944) (lf 6319525391) (lf 6319525391)) (node (lf 15145852569740) (lf 17068247806006) (lf 15145852569740) (lf 15145852569740)) (node (lf 34288819947) (lf 8596276678510612) (lf 34288819947) (lf 34288819947))) (node (node (lf 40708755) (lf 16518886776856) (lf 40708755) (lf 40708755)) (node (lf 8201194005) (lf 13767268129820) (lf 8201194005) (lf 8201194005)) (node (lf 6128983214411523092) (lf 29966229512) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 13096848487663668) (lf 16377276037156) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 5119330265992800268) (lf 27431632972) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 21869721578542) (lf 6415946446563358) (lf 21869721578542) (lf 21869721578542)) (node (lf 113355) (lf 31999188076) (lf 113355) (lf 113355)) (node (lf 6886012574026480702) (lf 16790399801386) (lf 6886012574026480702) (lf 6886012574026480702)))) (node (node (node (lf 4758337232222555140) (lf 212277) (lf 9021518440865854) (lf 4758337232222555140)) (node (lf 14105727497) (lf 13218336499728) (lf 14105727497) (lf 14105727497)) (node (lf 31327621831) (lf 8953345766645800) (lf 31327621831) (lf 31327621831)) (node (lf 16267907625) (lf 14312462639116) (lf 16267907625) (lf 16267907625))) (node (node (lf 27821153927) (lf 209261) (lf 27821153927) (lf 27821153927)) (node (lf 32128196239) (lf 8949357889481752) (lf 32128196239) (lf 32128196239)) (node (lf 8389164252632262) (lf 14183642995788) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 8460704723606702) (lf 19879981076) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 24333593221) (lf 32263430172) (lf 24333593221) (lf 24333593221)) (node (lf 7664854567) (lf 26893914140) (lf 7664854567) (lf 7664854567)) (node (lf 60999) (lf 29973575716) (lf 60999) (lf 60999)) (node (lf 126583) (lf 22294847526) (lf 126583) (lf 126583))) (node (node (lf 8139281) (lf 34142519422) (lf 8139281) (lf 8139281)) (node (lf 66944687) (lf 8949358694788126) (lf 66944687) (lf 66944687)) (node (lf 113365) (lf 8174062599686152) (lf 113365) (lf 113365)) (node (lf 67501817) (lf 31972685872) (lf 67501817) (lf 67501817))))) (node (node (node (node (lf 83595) (lf 204041) (lf 23919095858) (lf 83595)) (node (lf 24337795717) (lf 5921439209238544) (lf 24337795717) (lf 24337795717)) (node (lf 5840188786643076100) (lf 8739901728136222) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 117411) (lf 18281951240) (lf 117411) (lf 117411))) (node (node (lf 7047339141565572) (lf 213321) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 28598827) (lf 17474107523088) (lf 28598827) (lf 28598827)) (node (lf 54368971) (lf 17478134054958) (lf 54368971) (lf 54368971)) (node (lf 8742248285587624) (lf 16374054836236) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 6581132809) (lf 199555) (lf 6581132809) (lf 6581132809)) (node (lf 5516420680164066322) (lf 17475181264920) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 13040390673) (lf 17488083483768) (lf 13040390673) (lf 13040390673)) (node (lf 17343762993) (lf 11704338502692) (lf 17343762993) (lf 17343762993))) (node (node (lf 48053911) (lf 17064349200414) (lf 48053911) (lf 48053911)) (node (lf 16255315509) (lf 17070915889180) (lf 16255315509) (lf 16255315509)) (node (lf 25473621) (lf 58488880) (lf 25473621) (lf 25473621)) (node (lf 6777925770117435448) (lf 7331840713066534) (lf 6777925770117435448) (lf 6777925770117435448)))) (node (node (node (lf 39129733) (lf 213279) (lf 15968447265848) (lf 39129733)) (node (lf 31050257063) (lf 14587878455312) (lf 31050257063) (lf 31050257063)) (node (lf 20746823) (lf 8948810281147432) (lf 20746823) (lf 20746823)) (node (lf 27576869) (lf 8383657542163468) (lf 27576869) (lf 27576869))) (node (node (lf 7118946179815563) (lf 212309) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 28604941) (lf 17475181230104) (lf 28604941) (lf 28604941)) (node (lf 5984586550283110412) (lf 16516863017012) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 12814822679300172) (lf 15962004813838) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 28089589389) (lf 26222862352) (lf 28089589389) (lf 28089589389)) (node (lf 8201201189) (lf 12529507520540) (lf 8201201189) (lf 8201201189)) (node (lf 16520780028048) (lf 17482429022286) (lf 16520780028048) (lf 16520780028048)) (node (lf 30729779) (lf 8597240898675748) (lf 30729779) (lf 30729779))) (node (node (lf 79387) (lf 17480965225518) (lf 79387) (lf 79387)) (node (lf 49898666) (lf 8948396622106654) (lf 49898666) (lf 49898666)) (node (lf 17071611154584) (lf 55367736) (lf 17071611154584) (lf 17071611154584)) (node (lf 33355379) (lf 16790399774762) (lf 33355379) (lf 33355379)))) (node (node (node (lf 43848327) (lf 208167) (lf 27945639996) (lf 43848327)) (node (lf 14105727527) (lf 8736601314180112) (lf 14105727527) (lf 14105727527)) (node (lf 14114132549) (lf 17480560999464) (lf 14114132549) (lf 14114132549)) (node (lf 64869095) (lf 11426239368204) (lf 64869095) (lf 64869095))) (node (node (lf 27418237572) (lf 220075) (lf 27418237572) (lf 27418237572)) (node (lf 14910508559) (lf 8455814603886616) (lf 14910508559) (lf 14910508559)) (node (lf 6020685853485732934) (lf 14180665039926) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 32409243343) (lf 11702189970452) (lf 32409243343) (lf 32409243343))) (node (node (lf 47003283) (lf 22591328284) (lf 47003283) (lf 47003283)) (node (lf 5550549658663143444) (lf 16516057685020) (lf 5550549658663143444) (lf 5550549658663143444)) (node (lf 29181184661) (lf 28356665356) (lf 29181184661) (lf 29181184661)) (node (lf 64349909) (lf 13491057494052) (lf 64349909) (lf 64349909))) (node (node (lf 16530959) (lf 28505374804) (lf 16530959) (lf 16530959)) (node (lf 50691743) (lf 7260371382986782) (lf 50691743) (lf 50691743)) (node (lf 108235) (lf 9638992943112) (lf 108235) (lf 108235)) (node (lf 34560929471) (lf 23919092784) (lf 34560929471) (lf 34560929471)))) (node (node (node (lf 20573393543) (lf 219447) (lf 16793889462340) (lf 20573393543)) (node (lf 31317118601) (lf 8738250581634064) (lf 31317118601) (lf 31317118601)) (node (lf 31327621829) (lf 12530323844142) (lf 31327621829) (lf 31327621829)) (node (lf 6489413298764681256) (lf 16786373238796) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 23529856651) (lf 205711) (lf 23529856651) (lf 23529856651)) (node (lf 16380782793870) (lf 14594338760728) (lf 16380782793870) (lf 16380782793870)) (node (lf 8389164117101710) (lf 17069861040204) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 123505) (lf 13488899520532) (lf 123505) (lf 123505))) (node (node (lf 12389946041476) (lf 13422887981086) (lf 12389946041476) (lf 12389946041476)) (node (lf 15988452903) (lf 50380828) (lf 15988452903) (lf 15988452903)) (node (lf 111315) (lf 29973600292) (lf 111315) (lf 111315)) (node (lf 65400563) (lf 16377544466470) (lf 65400563) (lf 65400563))) (node (node (lf 25442841) (lf 26894712904) (lf 25442841) (lf 25442841)) (node (lf 34275683999) (lf 14594340333598) (lf 34275683999) (lf 34275683999)) (node (lf 65119) (lf 11425702497288) (lf 65119) (lf 65119)) (node (lf 34560930497) (lf 14319978842160) (lf 34560930497) (lf 34560930497)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 34559353537) (lf 27945639984) (lf 4650039322884967428)) (node (lf 19804101554192) (lf 27700019278) (lf 19804101554192) (lf 19804101554192)) (node (lf 67207870) (lf 7261745772531742) (lf 67207870) (lf 67207870)) (node (lf 33866321) (lf 11700580406280) (lf 33866321) (lf 33866321))) (node (node (lf 27022135943) (lf 203069) (lf 9023582441102416) (lf 27022135943)) (node (lf 31182900360) (lf 25807601680) (lf 31182900360) (lf 31182900360)) (node (lf 31327621769) (lf 25815466030) (lf 31327621769) (lf 31327621769)) (node (lf 31333388969) (lf 14312462645260) (lf 31333388969) (lf 31333388969))) (node (node (lf 6132957785691270) (lf 216433) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 6589010449) (lf 13764321644568) (lf 6589010449) (lf 6589010449)) (node (lf 10892384785) (lf 17070129475662) (lf 10892384785) (lf 10892384785)) (node (lf 17343766121) (lf 8386957150813204) (lf 17343766121) (lf 17343766121))) (node (node (lf 14592728181380) (lf 13424767036446) (lf 14592728181380) (lf 14592728181380)) (node (lf 5588619561848556566) (lf 14595394670620) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 108231) (lf 22308496934) (lf 108231) (lf 108231)) (node (lf 64874167) (lf 14315952304166) (lf 64874167) (lf 64874167)))) (node (node (node (lf 68101) (lf 203023) (lf 17616110385202) (lf 68101)) (node (lf 8034428933981316) (lf 7258445358575632) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 30791799493) (lf 8951420279105566) (lf 30791799493) (lf 30791799493)) (node (lf 124651) (lf 15961199507464) (lf 124651) (lf 124651))) (node (node (lf 3938827) (lf 215373) (lf 3938827) (lf 3938827)) (node (lf 28604971) (lf 11565283686424) (lf 28604971) (lf 28604971)) (node (lf 8247326714725514) (lf 14594346100788) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 120427) (lf 11289068849166) (lf 120427) (lf 120427))) (node (node (lf 6581131785) (lf 213375) (lf 6581131785) (lf 6581131785)) (node (lf 47539859) (lf 11978407427100) (lf 47539859) (lf 47539859)) (node (lf 28105874065) (lf 16519547371592) (lf 28105874065) (lf 28105874065)) (node (lf 6633810030940430384) (lf 22027460644) (lf 6633810030940430384) (lf 6633810030940430384))) (node (node (lf 14955029) (lf 26222874664) (lf 14955029) (lf 14955029)) (node (lf 16255314473) (lf 17486992433180) (lf 16255314473) (lf 16255314473)) (node (lf 31769177) (lf 31197024304) (lf 31769177) (lf 31769177)) (node (lf 34559356661) (lf 22832767018) (lf 34559356661) (lf 34559356661)))) (node (node (node (lf 51714693) (lf 206113) (lf 13494536666172) (lf 51714693)) (node (lf 8104935923207842) (lf 5921851526102032) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 52792967) (lf 8738116363905064) (lf 52792967) (lf 52792967)) (node (lf 26511909) (lf 6695219986180108) (lf 26511909) (lf 26511909))) (node (node (lf 20193805) (lf 213335) (lf 20193805) (lf 20193805)) (node (lf 14911036971) (lf 13215385795608) (lf 14911036971) (lf 14911036971)) (node (lf 28105345677) (lf 8953897133076532) (lf 28105345677) (lf 28105345677)) (node (lf 17074804303) (lf 11289871009812) (lf 17074804303) (lf 17074804303))) (node (node (lf 14313150027912) (lf 13424765463576) (lf 14313150027912) (lf 14313150027912)) (node (lf 15717393941) (lf 14591099686940) (lf 15717393941) (lf 15717393941)) (node (lf 108227) (lf 8953351672225876) (lf 108227) (lf 108227)) (node (lf 125557) (lf 16789594468388) (lf 125557) (lf 125557))) (node (node (lf 79507) (lf 25817597494) (lf 79507) (lf 79507)) (node (lf 16017949) (lf 7189590321421342) (lf 16017949) (lf 16017949)) (node (lf 42523) (lf 28360252) (lf 42523) (lf 42523)) (node (lf 67234012) (lf 16378081343530) (lf 67234012) (lf 67234012)))) (node (node (node (lf 43855495) (lf 220463) (lf 16798721298492) (lf 43855495)) (node (lf 6587435529) (lf 11564224630800) (lf 6587435529) (lf 6587435529)) (node (lf 14116229641) (lf 14178785991720) (lf 14116229641) (lf 14116229641)) (node (lf 62770855) (lf 11701117277196) (lf 62770855) (lf 62770855))) (node (node (lf 4866635141830415366) (lf 199017) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 32123999911) (lf 13218338596888) (lf 32123999911) (lf 32123999911)) (node (lf 28105873039) (lf 14045667170376) (lf 28105873039) (lf 28105873039)) (node (lf 34288293583) (lf 19892559892) (lf 34288293583) (lf 34288293583))) (node (node (lf 11422413333) (lf 50415132) (lf 11422413333) (lf 11422413333)) (node (lf 32930876053) (lf 16516862994460) (lf 32930876053) (lf 32930876053)) (node (lf 8600134121530564) (lf 17620544847892) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 33484557013) (lf 8600951750447140) (lf 33484557013) (lf 33484557013))) (node (node (lf 15281266963606) (lf 32262643747) (lf 15281266963606) (lf 15281266963606)) (node (lf 25954180767) (lf 13218608606238) (lf 25954180767) (lf 25954180767)) (node (lf 25475669) (lf 5991532002289672) (lf 25475669) (lf 25475669)) (node (lf 9024755801373886) (lf 31972683824) (lf 9024755801373886) (lf 9024755801373886))))) (node (node (node (node (lf 83589) (lf 205711) (lf 31972710448) (lf 83589)) (node (lf 26147) (lf 33337176160) (lf 26147) (lf 26147)) (node (lf 35395) (lf 8950595645378590) (lf 35395) (lf 35395)) (node (lf 54887) (lf 18269364232) (lf 54887) (lf 54887))) (node (node (lf 22722974341) (lf 205119) (lf 22722974341) (lf 22722974341)) (node (lf 45962891) (lf 7191375148781584) (lf 45962891) (lf 45962891)) (node (lf 8177095005538440) (lf 13767274434606) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 33481411241) (lf 16786373244940) (lf 33481411241) (lf 33481411241))) (node (node (lf 7259959083474566) (lf 203659) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 29647401) (lf 7473263518194712) (lf 29647401) (lf 29647401)) (node (lf 13040393745) (lf 17070934782036) (lf 13040393745) (lf 13040393745)) (node (lf 15195742769) (lf 11429457447972) (lf 15195742769) (lf 15195742769))) (node (node (lf 40185491) (lf 14044987168798) (lf 40185491) (lf 40185491)) (node (lf 16930540709030) (lf 16520084232220) (lf 16930540709030) (lf 16930540709030)) (node (lf 126687) (lf 28364535850) (lf 126687) (lf 126687)) (node (lf 8953906156129462) (lf 13491315439654) (lf 8953906156129462) (lf 8953906156129462)))) (node (node (node (lf 18092549) (lf 205077) (lf 26324531256) (lf 18092549)) (node (lf 13838864935) (lf 8736188997316624) (lf 13838864935) (lf 13838864935)) (node (lf 30791797381) (lf 8742238190362654) (lf 30791797381) (lf 30791797381)) (node (lf 124579) (lf 13487299397640) (lf 124579) (lf 124579))) (node (node (lf 44898955) (lf 213327) (lf 44898955) (lf 44898955)) (node (lf 28598821) (lf 25809664024) (lf 28598821) (lf 28598821)) (node (lf 14651005453) (lf 17480564145204) (lf 14651005453) (lf 14651005453)) (node (lf 62772907) (lf 19074670606) (lf 62772907) (lf 62772907))) (node (node (lf 10884489741) (lf 221567) (lf 10884489741) (lf 10884489741)) (node (lf 63792787) (lf 14589757504540) (lf 63792787) (lf 63792787)) (node (lf 32401365705) (lf 14595934693452) (lf 32401365705) (lf 32401365705)) (node (lf 34557252305) (lf 15964957597732) (lf 34557252305) (lf 34557252305))) (node (node (lf 29165431433) (lf 13424771230766) (lf 29165431433) (lf 29165431433)) (node (lf 10985778093516840) (lf 13216729550878) (lf 10985778093516840) (lf 10985778093516840)) (node (lf 31765017) (lf 32002333744) (lf 31765017) (lf 31765017)) (node (lf 34559349465) (lf 16790399770666) (lf 34559349465) (lf 34559349465)))) (node (node (node (lf 6907426824589445) (lf 207141) (lf 14319978842172) (lf 6907426824589445)) (node (lf 86569) (lf 13215383698448) (lf 86569) (lf 86569)) (node (lf 8106588688450694) (lf 13769709228072) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 64342725) (lf 11288797267980) (lf 64342725) (lf 64342725))) (node (node (lf 27552717451) (lf 212315) (lf 27552717451) (lf 27552717451)) (node (lf 8468585999) (lf 7469964983286808) (lf 8468585999) (lf 8468585999)) (node (lf 7754883078391948) (lf 14594346625078) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 6597710796860988462) (lf 6907426805663764) (lf 6597710796860988462) (lf 6597710796860988462))) (node (node (lf 75283) (lf 14044985595928) (lf 75283) (lf 75283)) (node (lf 7664323093) (lf 17477328719900) (lf 7664323093) (lf 7664323093)) (node (lf 15725791765) (lf 17488066179168) (lf 15725791765) (lf 15725791765)) (node (lf 16271067701) (lf 14315683870756) (lf 16271067701) (lf 16271067701))) (node (node (lf 16005653) (lf 26893960776) (lf 16005653) (lf 16005653)) (node (lf 17062194735) (lf 8456227726056478) (lf 17062194735) (lf 17062194735)) (node (lf 6237280849675981850) (lf 34418262076) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 17347436095) (lf 14316496527402) (lf 17347436095) (lf 17347436095)))) (node (node (node (lf 9808650761) (lf 197939) (lf 34393348156) (lf 9808650761)) (node (lf 14103628297) (lf 11976541494288) (lf 14103628297) (lf 14103628297)) (node (lf 5912387943877872648) (lf 17065010315304) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 16270021193) (lf 18805186572) (lf 16270021193) (lf 16270021193))) (node (node (lf 27821153931) (lf 207209) (lf 27821153931) (lf 27821153931)) (node (lf 25681546895) (lf 12527371054104) (lf 25681546895) (lf 25681546895)) (node (lf 27836386959) (lf 16519568351304) (lf 27836386959) (lf 27836386959)) (node (lf 34288279215) (lf 12251946837012) (lf 34288279215) (lf 34288279215))) (node (node (lf 24333593235) (lf 27431573532) (lf 24333593235) (lf 24333593235)) (node (lf 16791892478100) (lf 16517131430940) (lf 16791892478100) (lf 16791892478100)) (node (lf 8600133718083732) (lf 22033494052) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 64342709) (lf 9023576535522340) (lf 64342709) (lf 64342709))) (node (node (lf 8141337) (lf 33336411768) (lf 8141337) (lf 8141337)) (node (lf 50163359) (lf 12528176360478) (lf 50163359) (lf 50163359)) (node (lf 24422941) (lf 11288260397064) (lf 24422941) (lf 24422941)) (node (lf 17347441249) (lf 27938289712) (lf 17347441249) (lf 17347441249))))) (node (node (node (node (lf 83591) (lf 198921) (lf 17624163474480) (lf 83591)) (node (lf 91811) (lf 17488084270200) (lf 91811) (lf 91811)) (node (lf 100933) (lf 8950870523287582) (lf 100933) (lf 100933)) (node (lf 120549) (lf 16373517934600) (lf 120549) (lf 120549))) (node (node (lf 27022140041) (lf 202053) (lf 27022140041) (lf 27022140041)) (node (lf 12867109) (lf 14587881629712) (lf 12867109) (lf 12867109)) (node (lf 104011) (lf 14591908161582) (lf 104011) (lf 104011)) (node (lf 32407655081) (lf 14312469995532) (lf 32407655081) (lf 32407655081))) (node (node (lf 4464141) (lf 215971) (lf 4464141) (lf 4464141)) (node (lf 91699) (lf 8951419473799192) (lf 91699) (lf 91699)) (node (lf 15192072781) (lf 34141699168) (lf 15192072781) (lf 15192072781)) (node (lf 17343765073) (lf 8174203796737060) (lf 17343765073) (lf 17343765073))) (node (node (lf 41758355) (lf 26213924894) (lf 41758355) (lf 41758355)) (node (lf 8668436843023510) (lf 17482429013020) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 126615) (lf 55341104) (lf 126615) (lf 126615)) (node (lf 16271069753) (lf 16377544472614) (lf 16271069753) (lf 16271069753)))) (node (node (node (lf 18098693) (lf 217373) (lf 31972685880) (lf 18098693)) (node (lf 5299825683971458054) (lf 11976528377872) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8036632260609156) (lf 13217537481768) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 28627557) (lf 9776968768524) (lf 28627557) (lf 28627557))) (node (node (lf 53288587) (lf 221519) (lf 53288587) (lf 53288587)) (node (lf 16009741) (lf 20426274840) (lf 16009741) (lf 16009741)) (node (lf 5984585725245949964) (lf 14042957649972) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 15195228749) (lf 15962004811790) (lf 15195228749) (lf 15195228749))) (node (node (lf 21258769) (lf 13421542128656) (lf 21258769) (lf 21258769)) (node (lf 7664330277) (lf 17475986537500) (lf 7664330277) (lf 7664330277)) (node (lf 16520780028104) (lf 14596203128910) (lf 16520780028104) (lf 16520780028104)) (node (lf 34423037136) (lf 12254093272100) (lf 34423037136) (lf 34423037136))) (node (node (lf 14863981684872) (lf 14044991363118) (lf 14863981684872) (lf 14863981684872)) (node (lf 50161307) (lf 11566103679006) (lf 50161307) (lf 50161307)) (node (lf 65385161) (lf 58488888) (lf 65385161) (lf 65385161)) (node (lf 17144231350488) (lf 8597241703982122) (lf 17144231350488) (lf 17144231350488)))) (node (node (node (lf 18632199) (lf 202023) (lf 16793889441852) (lf 18632199)) (node (lf 14103629349) (lf 7469963909544976) (lf 14103629349) (lf 14103629349)) (node (lf 14114132551) (lf 25813893160) (lf 14114132551) (lf 14114132551)) (node (lf 27577895) (lf 8385169370662924) (lf 27577895) (lf 27577895))) (node (node (lf 14038137640068) (lf 215393) (lf 14038137640068) (lf 14038137640068)) (node (lf 14910510631) (lf 8947708622027800) (lf 14910510631) (lf 14910510631)) (node (lf 15146256009356) (lf 17480564669494) (lf 15146256009356) (lf 15146256009356)) (node (lf 32409245391) (lf 11427313110036) (lf 32409245391) (lf 32409245391))) (node (node (lf 47000211) (lf 17068642594840) (lf 47000211) (lf 47000211)) (node (lf 15719492133) (lf 14179586563100) (lf 15719492133) (lf 15719492133)) (node (lf 6128982939130169364) (lf 29966233608) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 65399539) (lf 16789594470436) (lf 65399539) (lf 65399539))) (node (node (lf 81439) (lf 27699267150) (lf 81439) (lf 81439)) (node (lf 21869721574430) (lf 13218340169758) (lf 21869721574430) (lf 21869721574430)) (node (lf 113307) (lf 32002333804) (lf 113307) (lf 113307)) (node (lf 6886012573489609790) (lf 17615036667946) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 4758337233296296964) (lf 220469) (lf 8177094309748804) (lf 4758337233296296964)) (node (lf 14107824649) (lf 12388858357776) (lf 14107824649) (lf 14107824649)) (node (lf 28104298121) (lf 13218344364078) (lf 28104298121) (lf 28104298121)) (node (lf 6489413298765219880) (lf 15961736372236) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 23529857679) (lf 197999) (lf 23529857679) (lf 23529857679)) (node (lf 13080233331854) (lf 13769705033752) (lf 13080233331854) (lf 13080233331854)) (node (lf 7825252091006094) (lf 14595959859276) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 8953355324464302) (lf 14313536385044) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 28628560517) (lf 33337176092) (lf 28628560517) (lf 28628560517)) (node (lf 8470687271) (lf 27430787100) (lf 8470687271) (lf 8470687271)) (node (lf 36375) (lf 14315684667428) (lf 36375) (lf 36375)) (node (lf 33354359) (lf 22295896102) (lf 33354359) (lf 33354359))) (node (node (lf 25443865) (lf 14045667956808) (lf 25443865) (lf 25443865)) (node (lf 66944671) (lf 13769706606622) (lf 66944671) (lf 66944671)) (node (lf 113357) (lf 11288276125704) (lf 113357) (lf 113357)) (node (lf 67501809) (lf 32779565104) (lf 67501809) (lf 67501809))))) (node (node (node (node (lf 99979) (lf 206089) (lf 16791473516594) (lf 99979)) (node (lf 30783394469) (lf 6343651677450256) (lf 30783394469) (lf 30783394469)) (node (lf 5840189336398889988) (lf 8951007962242078) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 120551) (lf 17610473238536) (lf 120551) (lf 120551))) (node (node (lf 7048438653193348) (lf 214345) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 16012837) (lf 8742236311314448) (lf 16012837) (lf 16012837)) (node (lf 61709003) (lf 13218614373428) (lf 61709003) (lf 61709003)) (node (lf 8460291869348008) (lf 16786373269516) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 12853775) (lf 201607) (lf 12853775) (lf 12853775)) (node (lf 10774258872239122) (lf 8742237385056280) (lf 10774258872239122) (lf 10774258872239122)) (node (lf 15192072721) (lf 7262026287585352) (lf 15192072721) (lf 15192072721)) (node (lf 15194169905) (lf 8174478674646052) (lf 15194169905) (lf 15194169905))) (node (node (lf 48049799) (lf 17068644167710) (lf 48049799) (lf 48049799)) (node (lf 7664849433) (lf 17483234322460) (lf 7664849433) (lf 7664849433)) (node (lf 23374409) (lf 28371355696) (lf 23374409) (lf 23374409)) (node (lf 6777925770117427256) (lf 15965227110438) (lf 6777925770117427256) (lf 6777925770117427256)))) (node (node (node (lf 43324037) (lf 215327) (lf 15970863194168) (lf 43324037)) (node (lf 24606232199) (lf 19352533008) (lf 24606232199) (lf 24606232199)) (node (lf 27038279) (lf 13218342791208) (lf 27038279) (lf 27038279)) (node (lf 28625477) (lf 5850795049756684) (lf 28625477) (lf 28625477))) (node (node (lf 72205) (lf 214357) (lf 72205) (lf 72205)) (node (lf 89647) (lf 5921852599843864) (lf 89647) (lf 89647)) (node (lf 28105348805) (lf 17066620928052) (lf 28105348805) (lf 28105348805)) (node (lf 122479) (lf 19087259662) (lf 122479) (lf 122479))) (node (node (lf 28089589385) (lf 26210254864) (lf 28089589385) (lf 28089589385)) (node (lf 8201201173) (lf 25813864476) (lf 8201201173) (lf 8201201173)) (node (lf 16520780026000) (lf 16521157984340) (lf 16520780026000) (lf 16520780026000)) (node (lf 64875251) (lf 22027464740) (lf 64875251) (lf 64875251))) (node (node (lf 8141339) (lf 25817073204) (lf 8141339) (lf 8141339)) (node (lf 49898650) (lf 6345165384997918) (lf 49898650) (lf 49898650)) (node (lf 47699) (lf 31193878588) (lf 47699) (lf 47699)) (node (lf 33355371) (lf 13491852310570) (lf 33355371) (lf 33355371)))) (node (node (node (lf 52236935) (lf 199979) (lf 16383181627452) (lf 52236935)) (node (lf 7661178377) (lf 8947707548285968) (lf 7661178377) (lf 7661178377)) (node (lf 10890807817) (lf 13766469128232) (lf 10890807817) (lf 10890807817)) (node (lf 61198023) (lf 8174200575511564) (lf 61198023) (lf 61198023))) (node (node (lf 73231) (lf 200035) (lf 73231) (lf 73231)) (node (lf 5444222897855679502) (lf 8737289582694424) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 6020121941324106766) (lf 14592981903414) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32409243311) (lf 11702191019028) (lf 32409243311) (lf 32409243311))) (node (node (lf 7400970914441363) (lf 26216517660) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 5552520258781464596) (lf 17065815596060) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 32940337813) (lf 28356671500) (lf 32940337813) (lf 32940337813)) (node (lf 64349877) (lf 8177090014781476) (lf 64349877) (lf 64349877))) (node (node (lf 5155429569463331854) (lf 50380835) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 66945727) (lf 12390737405982) (lf 66945727) (lf 66945727)) (node (lf 108187) (lf 9638996088840) (lf 108187) (lf 108187)) (node (lf 34560925375) (lf 15757360) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 22720877191) (lf 220471) (lf 15970864255056) (lf 22720877191)) (node (lf 31317117577) (lf 13769702936592) (lf 31317117577) (lf 31317117577)) (node (lf 28104297097) (lf 13769710800942) (lf 28104297097) (lf 28104297097)) (node (lf 33483510503) (lf 17611010105356) (lf 33483510503) (lf 33483510503))) (node (node (lf 27824823947) (lf 209263) (lf 27824823947) (lf 27824823947)) (node (lf 16380782791822) (lf 25809698840) (lf 16380782791822) (lf 16380782791822)) (node (lf 107089) (lf 17482177903692) (lf 107089) (lf 107089)) (node (lf 15195757161) (lf 15962810120212) (lf 15195757161) (lf 15195757161))) (node (node (lf 14588969297028) (lf 13423693290526) (lf 14588969297028) (lf 14588969297028)) (node (lf 5586648824694721558) (lf 32262643740) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 114393) (lf 17620549042212) (lf 114393) (lf 114393)) (node (lf 66974455) (lf 17614499766310) (lf 66974455) (lf 66974455))) (node (node (lf 25442833) (lf 14183643782220) (lf 25442833) (lf 25442833)) (node (lf 34275679903) (lf 25811271710) (lf 34275679903) (lf 34275679903)) (node (lf 48671) (lf 8174200038640648) (lf 48671) (lf 48671)) (node (lf 34560926401) (lf 15969252575280) (lf 34560926401) (lf 34560926401)))))) (node (node (node (node (node (lf 69253) (lf 17695061958848) (lf 16383181627440) (lf 69253)) (node (lf 18979) (lf 28496937044) (lf 18979) (lf 18979)) (node (lf 67207870) (lf 7472852006637598) (lf 67207870) (lf 67207870)) (node (lf 6345578553394901072) (lf 6907837511914504) (lf 6345578553394901072) (lf 6345578553394901072))) (node (node (lf 20573393541) (lf 207165) (lf 16386402867304) (lf 20573393541)) (node (lf 31182899336) (lf 16518482026512) (lf 31182899336) (lf 31182899336)) (node (lf 31329718921) (lf 16518489890862) (lf 31329718921) (lf 31329718921)) (node (lf 33483510501) (lf 15961736378380) (lf 33483510501) (lf 33483510501))) (node (node (lf 7258857692533894) (lf 218023) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 15179472425) (lf 7473126079240216) (lf 15179472425) (lf 15179472425)) (node (lf 13040393801) (lf 17482446339150) (lf 13040393801) (lf 13040393801)) (node (lf 15195755089) (lf 9023162071175188) (lf 15195755089) (lf 15195755089))) (node (node (lf 77335) (lf 25812614174) (lf 77335) (lf 77335)) (node (lf 25683644055) (lf 26868748316) (lf 25683644055) (lf 25683644055)) (node (lf 126675) (lf 28363511846) (lf 126675) (lf 126675)) (node (lf 66973415) (lf 15965226037286) (lf 66973415) (lf 66973415)))) (node (node (node (lf 3412485) (lf 204047) (lf 8600953629495346) (lf 3412485)) (node (lf 15692243223684) (lf 7469551592681488) (lf 15692243223684) (lf 15692243223684)) (node (lf 28641168005) (lf 16513910226974) (lf 28641168005) (lf 28641168005)) (node (lf 120515) (lf 18281953288) (lf 120515) (lf 120515))) (node (node (lf 11279883) (lf 216397) (lf 11279883) (lf 11279883)) (node (lf 28595725) (lf 11977602119704) (lf 28595725) (lf 28595725)) (node (lf 105037) (lf 25817038900) (lf 105037) (lf 105037)) (node (lf 29153899) (lf 11426507803662) (lf 29153899) (lf 29153899))) (node (node (lf 10876099081) (lf 215423) (lf 10876099081) (lf 10876099081)) (node (lf 63793843) (lf 12390725860380) (lf 63793843) (lf 63793843)) (node (lf 32401366729) (lf 17069305282632) (lf 32401366729) (lf 32401366729)) (node (lf 34557255401) (lf 13078728564772) (lf 34557255401) (lf 34557255401))) (node (node (lf 7656974857) (lf 22591356968) (lf 7656974857) (lf 7656974857)) (node (lf 16255314457) (lf 6133646834028574) (lf 16255314457) (lf 16255314457)) (node (lf 25473561) (lf 55367728) (lf 25473561) (lf 25473561)) (node (lf 34559356649) (lf 14316489170986) (lf 34559356649) (lf 34559356649)))) (node (node (node (lf 43330181) (lf 198949) (lf 15968447265852) (lf 43330181)) (node (lf 8104385361822854) (lf 6132957760207888) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 60661447) (lf 13218611227688) (lf 60661447) (lf 60661447)) (node (lf 64344805) (lf 10189301360652) (lf 64344805) (lf 64344805))) (node (node (lf 7608837) (lf 214359) (lf 7608837) (lf 7608837)) (node (lf 8468586023) (lf 7047752515075096) (lf 8468586023) (lf 8468586023)) (node (lf 29717011085) (lf 13769712898102) (lf 29717011085) (lf 29717011085)) (node (lf 17074789935) (lf 6274108103346196) (lf 17074789935) (lf 17074789935))) (node (node (lf 27955371148) (lf 25812611096) (lf 27955371148) (lf 27955371148)) (node (lf 8202250789) (lf 22573764636) (lf 8202250789) (lf 8202250789)) (node (lf 124627) (lf 8953901428043860) (lf 124627) (lf 124627)) (node (lf 16271074901) (lf 17614231334948) (lf 16271074901) (lf 16271074901))) (node (node (lf 79499) (lf 26222881846) (lf 79499) (lf 79499)) (node (lf 42428819484) (lf 7259959066123294) (lf 42428819484) (lf 42428819484)) (node (lf 63051) (lf 58513468) (lf 63051) (lf 63051)) (node (lf 131292) (lf 16790399776810) (lf 131292) (lf 131292)))) (node (node (node (lf 52252295) (lf 198961) (lf 17623358165052) (lf 52252295)) (node (lf 14105727525) (lf 8455813530144784) (lf 14105727525) (lf 14105727525)) (node (lf 5912387943877872708) (lf 8458428091505704) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 64868007) (lf 11701129860108) (lf 64868007) (lf 64868007))) (node (node (lf 4866635143709728262) (lf 201065) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 25681548943) (lf 12389932099608) (lf 25681548943) (lf 25681548943)) (node (lf 28105870991) (lf 14183106124872) (lf 28105870991) (lf 28105870991)) (node (lf 34288293551) (lf 16375128547348) (lf 34288293551) (lf 34288293551))) (node (node (lf 11422415381) (lf 50365980) (lf 11422415381) (lf 11422415381)) (node (lf 24340154516) (lf 25817541660) (lf 24340154516) (lf 24340154516)) (node (lf 7755433910044820) (lf 15346766466084) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 33484556981) (lf 16377276061732) (lf 33484556981) (lf 33484556981))) (node (node (lf 15281266963598) (lf 32262669936) (lf 15281266963598) (lf 15281266963598)) (node (lf 34276212399) (lf 7049402587835422) (lf 34276212399) (lf 34276212399)) (node (lf 25475661) (lf 10188751906824) (lf 25475661) (lf 25475661)) (node (lf 17556546632894) (lf 34393321520) (lf 17556546632894) (lf 17556546632894))))) (node (node (node (node (lf 99973) (lf 206083) (lf 32779589680) (lf 99973)) (node (lf 84643) (lf 34134096992) (lf 84643) (lf 84643)) (node (lf 101059) (lf 7473126884546590) (lf 101059) (lf 101059)) (node (lf 58983) (lf 14311925768200) (lf 58983) (lf 58983))) (node (node (lf 27017941637) (lf 209815) (lf 27017941637) (lf 27017941637)) (node (lf 61693611) (lf 14038125811728) (lf 61693611) (lf 61693611)) (node (lf 8177644761352328) (lf 14042152343598) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 31332864681) (lf 17611010111500) (lf 31332864681) (lf 31332864681))) (node (node (lf 7259959083209862) (lf 211321) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 29647377) (lf 14588955371544) (lf 29647377) (lf 29647377)) (node (lf 13040392777) (lf 17483251645524) (lf 13040392777) (lf 13040392777)) (node (lf 17343765097) (lf 11429459545124) (lf 17343765097) (lf 17343765097))) (node (node (lf 41759383) (lf 14182426123294) (lf 41759383) (lf 41759383)) (node (lf 16930540709014) (lf 14596199980060) (lf 16930540709014) (lf 16930540709014)) (node (lf 114327) (lf 29975148586) (lf 114327) (lf 114327)) (node (lf 127609) (lf 14315952306214) (lf 127609) (lf 127609)))) (node (node (node (lf 9705989) (lf 211229) (lf 27938289720) (lf 9705989)) (node (lf 5298136284355380230) (lf 8947295231422480) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8036632798268098) (lf 8953344424468510) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 100003) (lf 9020686559381512) (lf 100003) (lf 100003))) (node (node (lf 53287563) (lf 215375) (lf 53287563) (lf 53287563)) (node (lf 16015885) (lf 13764315330584) (lf 16015885) (lf 16015885)) (node (lf 14649952781) (lf 13768079740980) (lf 14649952781) (lf 14649952781)) (node (lf 61707947) (lf 19087253518) (lf 61707947) (lf 61707947))) (node (node (lf 12853769) (lf 13420736819216) (lf 12853769) (lf 12853769)) (node (lf 8527149196461202) (lf 21231582236) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 28105347729) (lf 16520084242508) (lf 28105347729) (lf 28105347729)) (node (lf 17624595026128) (lf 22040043556) (lf 17624595026128) (lf 17624595026128))) (node (node (lf 20574709896) (lf 25815500334) (lf 20574709896) (lf 20574709896)) (node (lf 5624718383880622104) (lf 7048440515153950) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 56994505) (lf 34415116336) (lf 56994505) (lf 56994505)) (node (lf 9024343486091480) (lf 17615036637226) (lf 9024343486091480) (lf 9024343486091480)))) (node (node (node (lf 3936775) (lf 208165) (lf 15969252575292) (lf 3936775)) (node (lf 6587436581) (lf 7047751441333264) (lf 6587436581) (lf 6587436581)) (node (lf 102985) (lf 14044587137064) (lf 102985) (lf 102985)) (node (lf 64342693) (lf 11288800413708) (lf 64342693) (lf 64342693))) (node (node (lf 27552717445) (lf 207763) (lf 27552717445) (lf 27552717445)) (node (lf 14914708015) (lf 10878103600152) (lf 14914708015) (lf 14914708015)) (node (lf 14321218848908) (lf 25817563190) (lf 14321218848908) (lf 14321218848908)) (node (lf 6597710796859939886) (lf 7329639273875476) (lf 6597710796859939886) (lf 6597710796859939886))) (node (node (lf 13380115) (lf 14182424550424) (lf 13380115) (lf 13380115)) (node (lf 15718443557) (lf 12530312829980) (lf 15718443557) (lf 15718443557)) (node (lf 6128983214411523140) (lf 15346490689544) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 16271059509) (lf 15964957603876) (lf 16271059509) (lf 16271059509))) (node (node (lf 16005645) (lf 26894762056) (lf 16005645) (lf 16005645)) (node (lf 17062194719) (lf 8737702704864286) (lf 17062194719) (lf 17062194719)) (node (lf 114397) (lf 28374521936) (lf 114397) (lf 114397)) (node (lf 6886012574028586078) (lf 15965763981354) (lf 6886012574028586078) (lf 6886012574028586078)))) (node (node (node (lf 9808654857) (lf 199987) (lf 17624163474492) (lf 9808654857)) (node (lf 7663276553) (lf 8456225847008272) (lf 7663276553) (lf 7663276553)) (node (lf 5912387943877871624) (lf 17477328748584) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 16270021161) (lf 18806235148) (lf 16270021161) (lf 16270021161))) (node (node (lf 21378702983) (lf 209257) (lf 21378702983) (lf 21378702983)) (node (lf 32128196263) (lf 8456776676568088) (lf 32128196263) (lf 32128196263)) (node (lf 32132404879) (lf 17069324169288) (lf 32132404879) (lf 32132404879)) (node (lf 8953355324476622) (lf 7330601346556948) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 28628560531) (lf 27700010012) (lf 28628560531) (lf 28628560531)) (node (lf 32796657812) (lf 17066889341980) (lf 32796657812) (lf 32796657812)) (node (lf 45639) (lf 29973573668) (lf 45639) (lf 45639)) (node (lf 64334517) (lf 11704603792422) (lf 64334517) (lf 64334517))) (node (node (lf 8141329) (lf 33337213048) (lf 8141329) (lf 8141329)) (node (lf 66944695) (lf 8456777481874462) (lf 66944695) (lf 66944695)) (node (lf 24418845) (lf 11288262494216) (lf 24418845) (lf 24418845)) (node (lf 17347437153) (lf 31165806640) (lf 17347437153) (lf 17347437153))))) (node (node (node (node (lf 99975) (lf 200969) (lf 23906512946) (lf 99975)) (node (lf 13914661) (lf 10464695169040) (lf 13914661) (lf 13914661)) (node (lf 11428729413) (lf 7473264323501086) (lf 11428729413) (lf 11428729413)) (node (lf 124645) (lf 18269368328) (lf 124645) (lf 124645))) (node (node (lf 27022144137) (lf 206149) (lf 27022144137) (lf 27022144137)) (node (lf 16015915) (lf 16512031178768) (lf 16015915) (lf 16015915)) (node (lf 20748875) (lf 16516057710638) (lf 20748875) (lf 20748875)) (node (lf 33481396905) (lf 15961737449484) (lf 33481396905) (lf 33481396905))) (node (node (lf 6581132813) (lf 217465) (lf 6581132813) (lf 6581132813)) (node (lf 7395894803) (lf 16513104920600) (lf 7395894803) (lf 7395894803)) (node (lf 13040392721) (lf 17074692878448) (lf 13040392721) (lf 13040392721)) (node (lf 17343765041) (lf 9018628733160484) (lf 17343765041) (lf 17343765041))) (node (node (lf 48049811) (lf 16514593382430) (lf 48049811) (lf 48049811)) (node (lf 7664855593) (lf 28479367196) (lf 7664855593) (lf 7664855593)) (node (lf 8670640303869078) (lf 58486832) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 17345860153) (lf 16789862905894) (lf 17345860153) (lf 17345860153)))) (node (node (node (lf 18106885) (lf 220445) (lf 32779565112) (lf 18106885)) (node (lf 24607806119) (lf 25807566864) (lf 24607806119) (lf 24607806119)) (node (lf 8036632797480068) (lf 11979762719784) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 30724709) (lf 9776971914252) (lf 30724709) (lf 30724709))) (node (node (lf 44906123) (lf 206161) (lf 44906123) (lf 44906123)) (node (lf 28604965) (lf 16513104885784) (lf 28604965) (lf 28604965)) (node (lf 5984586550283113484) (lf 14180396604468) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 29678181) (lf 13488094214158) (lf 29678181) (lf 29678181))) (node (node (lf 4902734445166467080) (lf 13423689620496) (lf 4902734445166467080) (lf 4902734445166467080)) (node (lf 7664330261) (lf 11979749609500) (lf 7664330261) (lf 7664330261)) (node (lf 14390073069712) (lf 16520352677966) (lf 14390073069712) (lf 14390073069712)) (node (lf 34423034064) (lf 12254094320676) (lf 34423034064) (lf 34423034064))) (node (node (lf 29031214216) (lf 26218119214) (lf 29031214216) (lf 29031214216)) (node (lf 50157211) (lf 8455815409192990) (lf 50157211) (lf 50157211)) (node (lf 56988313) (lf 31165818424) (lf 56988313) (lf 56988313)) (node (lf 17625670865112) (lf 22832771114) (lf 17625670865112) (lf 17625670865112)))) (node (node (node (lf 37556871) (lf 204071) (lf 17618526308412) (lf 37556871)) (node (lf 7663276583) (lf 10877029858320) (lf 7663276583) (lf 7663276583)) (node (lf 10890808841) (lf 16518488317992) (lf 10890808841) (lf 10890808841)) (node (lf 29150759) (lf 11426236222476) (lf 29150759) (lf 29150759))) (node (node (lf 27418237578) (lf 217441) (lf 27418237578) (lf 27418237578)) (node (lf 14910510607) (lf 13216727978008) (lf 14910510607) (lf 14910510607)) (node (lf 106063) (lf 13768348176438) (lf 106063) (lf 106063)) (node (lf 32409245359) (lf 11702187873300) (lf 32409245359) (lf 32409245359))) (node (node (lf 40709779) (lf 17480959458328) (lf 40709779) (lf 40709779)) (node (lf 15719492117) (lf 14591904996380) (lf 15719492117) (lf 15719492117)) (node (lf 6128983214008076308) (lf 28355622920) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 33484564181) (lf 17614231336996) (lf 33484564181) (lf 33484564181))) (node (node (lf 8138255) (lf 27700068430) (lf 8138255) (lf 8138255)) (node (lf 50691767) (lf 7049265148880926) (lf 50691767) (lf 50691767)) (node (lf 114379) (lf 5005819820644360) (lf 114379) (lf 114379)) (node (lf 6885977045520137278) (lf 9023577340828714) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 4758337233298133510) (lf 210231) (lf 9021519246172228) (lf 4758337233298133510)) (node (lf 22726658697) (lf 13218604936208) (lf 22726658697) (lf 22726658697)) (node (lf 31325523593) (lf 12392884889646) (lf 31325523593) (lf 31325523593)) (node (lf 6489131342348980264) (lf 18818818060) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 27824824975) (lf 201071) (lf 27824824975) (lf 27824824975)) (node (lf 16380782793894) (lf 14044582942744) (lf 16380782793894) (lf 16380782793894)) (node (lf 8389164252632206) (lf 27430797388) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 8953355323415726) (lf 19892563988) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 28635902613) (lf 34142485532) (lf 28635902613) (lf 28635902613)) (node (lf 8470687255) (lf 27699223580) (lf 8470687255) (lf 8470687255)) (node (lf 60951) (lf 15972892200996) (lf 60951) (lf 60951)) (node (lf 31780407) (lf 15965226033190) (lf 31780407) (lf 31780407))) (node (node (lf 25443857) (lf 14183106911304) (lf 25443857) (lf 25443857)) (node (lf 25683648159) (lf 14044584515614) (lf 25683648159) (lf 25683648159)) (node (lf 49759) (lf 11425699351560) (lf 49759) (lf 49759)) (node (lf 67501761) (lf 34393323568) (lf 67501761) (lf 67501761))))) (node (node (node (node (lf 83603) (lf 208137) (lf 15966836652082) (lf 83603)) (node (lf 12392097727620) (lf 6414020422152208) (lf 12392097727620) (lf 12392097727620)) (node (lf 5840189336935760900) (lf 14589760677918) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 124647) (lf 13074970474504) (lf 124647) (lf 124647))) (node (node (lf 7048439726935172) (lf 216393) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 11291149) (lf 8953342545420304) (lf 11291149) (lf 11291149)) (node (lf 53843595) (lf 12531129150516) (lf 53843595) (lf 53843595)) (node (lf 8741766846058664) (lf 17611010136076) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 21242383) (lf 213919) (lf 21242383) (lf 21242383)) (node (lf 48065203) (lf 8953343619162136) (lf 48065203) (lf 48065203)) (node (lf 6056784125626454032) (lf 8458294947518536) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 17343750705) (lf 11704351085604) (lf 17343750705) (lf 17343750705))) (node (node (lf 6414433838244998) (lf 17476666063902) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 16255315497) (lf 32241664028) (lf 16255315497) (lf 16255315497)) (node (lf 31765077) (lf 29981968432) (lf 31765077) (lf 31765077)) (node (lf 6777679273082794040) (lf 16377544497190) (lf 6777679273082794040) (lf 6777679273082794040)))) (node (node (node (lf 51712645) (lf 217375) (lf 31166877752) (lf 51712645)) (node (lf 24607805063) (lf 16512031143952) (lf 24607805063) (lf 24607805063)) (node (lf 19172871) (lf 7049266491058216) (lf 19172871) (lf 19172871)) (node (lf 28625445) (lf 10189285632012) (lf 28625445) (lf 28625445))) (node (node (lf 7608843) (lf 217429) (lf 7608843) (lf 7608843)) (node (lf 6589011495) (lf 6132958833949720) (lf 6589011495) (lf 6589011495)) (node (lf 28105348749) (lf 17478939361332) (lf 28105348749) (lf 28105348749)) (node (lf 17075330639) (lf 16374323247118) (lf 17075330639) (lf 17075330639))) (node (node (lf 28089588361) (lf 26212317208) (lf 28089588361) (lf 28089588361)) (node (lf 15719492147) (lf 13766462820380) (lf 15719492147) (lf 15719492147)) (node (lf 16520779501712) (lf 17070915895380) (lf 16520779501712) (lf 16520779501712)) (node (lf 64349875) (lf 14315683868708) (lf 64349875) (lf 64349875))) (node (node (lf 41760403) (lf 26222880820) (lf 41760403) (lf 41760403)) (node (lf 49894554) (lf 6415534129699870) (lf 49894554) (lf 49894554)) (node (lf 47691) (lf 31197024316) (lf 47691) (lf 47691)) (node (lf 67496669) (lf 14316489177130) (lf 67496669) (lf 67496669)))) (node (node (node (lf 39657095) (lf 215343) (lf 17620136927292) (lf 39657095)) (node (lf 14107824679) (lf 6133644954980368) (lf 14107824679) (lf 14107824679)) (node (lf 11964549641) (lf 8458015774642216) (lf 11964549641) (lf 11964549641)) (node (lf 61197991) (lf 11426251951116) (lf 61197991) (lf 61197991))) (node (node (lf 10615529999) (lf 202083) (lf 10615529999) (lf 10615529999)) (node (lf 5444222897720151054) (lf 13217533287448) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 6020685853485732878) (lf 16517131452470) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 34288819919) (lf 11702203601940) (lf 34288819919) (lf 34288819919))) (node (node (lf 76309) (lf 26218093596) (lf 76309) (lf 76309)) (node (lf 24340417173) (lf 17478134029340) (lf 24340417173) (lf 24340417173)) (node (lf 32941386437) (lf 28356696076) (lf 32941386437) (lf 32941386437)) (node (lf 65399525) (lf 14315691221028) (lf 65399525) (lf 65399525))) (node (node (lf 21381328527) (lf 50415200) (lf 21381328527) (lf 21381328527)) (node (lf 25954184879) (lf 8456640042919966) (lf 25954184879) (lf 25954184879)) (node (lf 104091) (lf 9639008671752) (lf 104091) (lf 104091)) (node (lf 17626476174558) (lf 27938287664) (lf 17626476174558) (lf 17626476174558)))) (node (node (node (lf 27015844487) (lf 198969) (lf 8389851421921360) (lf 27015844487)) (node (lf 22726396040) (lf 14044580845584) (lf 22726396040) (lf 22726396040)) (node (lf 31329718981) (lf 14044588709934) (lf 31329718981) (lf 31329718981)) (node (lf 32407670473) (lf 18806239244) (lf 32407670473) (lf 32407670473))) (node (node (lf 23529856647) (lf 211313) (lf 23529856647) (lf 23529856647)) (node (lf 12869161) (lf 16518484123672) (lf 12869161) (lf 12869161)) (node (lf 10892384841) (lf 14596228294734) (lf 10892384841) (lf 10892384841)) (node (lf 17343766125) (lf 19892566036) (lf 17343766125) (lf 17343766125))) (node (node (lf 14592728181394) (lf 12391424747550) (lf 14592728181394) (lf 14592728181394)) (node (lf 5588619561984091174) (lf 33336389660) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 111303) (lf 28363481126) (lf 111303) (lf 111303)) (node (lf 65400551) (lf 12254362756134) (lf 65400551) (lf 65400551))) (node (node (lf 25440785) (lf 27431583820) (lf 25440785) (lf 25440785)) (node (lf 8950050333482142) (lf 16518485696542) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 114383) (lf 11425715080200) (lf 114383) (lf 114383)) (node (lf 67498737) (lf 26335021104) (lf 67498737) (lf 67498737)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8ed636b300a3698f7ca820af8aa58f6c08e11163d72db81260a5829205481b20228082245a3d32c98361455d24645563cf3b18f898f2ccb237763c701c81a18efcbf63baa3bd8f0c79a8e563bf3608e463eaa28e47f63b7300a3b58bcca868bc63bb2a08b3e0b38e9e2f68aa58b0ca868b0623b2a1a2398edcfea3708fc5482d20e48263b32c18b2a3d963af3bf8cfa3d763ab2fa8f81891c63e8914acb1299c15212c84a2b263a73008fe63be8fc1890c7ea300a2418bccec28bc63a33ff8e698e7cc068906123301a1212b4ca862f98ad1459c31e30183c60db8366074916537bdeee13a8ded8e6cffe8a251670b6a35d432d12243250f32fd90f643c91b648a916649389be2e38fad8e5c4561c1639316ea38f49490c348390c18e2cbea3e463872a18ad10bce3623ce42e30bc82e2011638330183360e183d58dfcbe63e4637b24d8bc123ac2de011471b23a8b2d1c5c7162ca87198ddcf123008fee3f063732ea87798dbc1e20a4636b1f7a22d8d9c126851636333c92218d7c10e03d80458d6d00620563573a78f39899cc0689963532db83658d3ca8220b8a9d8d2c07206a50ef49190ed8d1cdce8ce63438a3921d8cfc876461d2464618af18cecf063c38c618cdd252458d20e458633329889a18cbcede2f98f898cac7ba20363270c7a2f58c8cc061faa1212b4c2ee2b4631f2d4a31b3368f418a8cbf61e8a2a18c5c63e1b563132d18a32303630f07ba1398c2ca8e2f0630784580458c0ca5627c62ff3c08f658becc9611062f730187b684862f32f98ad18bbc1f284e62eb0498d398b9d22a43c62e33bf8ef631862df02082f68b6c03206c4e872a38e85866ca8686662d716b9fe58b4cc021fa8fcd8b3c1ee27a62cb2a18be22b462c72a18ad18b0c8422b262bf292893626662bb24a89a58adca862b251b346d91b1051c88a2cb4143050800e0514ecf3738dd63184eb33ac8ece31862b318f87758abc63e1de62ab3698db231862a72dc83658a8cd823e947c330187c20cd83c98a7cb72895629b0e081d20f150fb44890f98a5cb6a3488f6d8a4d1a28a3d246490628b2fa8f8d8a1cf020cda28318f871d89fc386301a1221de832a0cd865d89ecbf63bc879e3e862771478c6189cc882248626f237917745da26b48f9135897cb72897517b48a9179899c7da0cda121898cefa3008ff61ee8fc1897c31e0d9625b32c8fbd895c3260d962532a18eca8538c61893ceaa3af8c61420d1b6420506348f9061892d1b246d9231891c3263c4871d890c31e848623f2d88f6588ecbe22108acd862c15a172a18988dc0e6428d0a248d9029334ccd23338b2d88ccd5a378622f3c48fc188acc6e3c88ce9485c4223349215889c08206c622305681a1887c08284581a1886cb26245620f3238d3547ccc922388d3d42ad0aa3e6921a47c8d9116cc6ea32b85b106dccbe88341af06b801206d62172da8b2d884cb720da49ab3328d5a26a8495883c0c2125620b2ca8369881c3fa55662032da8d2e3da45b310384a216c846144bd19e44b564f59395520fa96c587fc2aa87ec0820bd61f72648bc187cc88a01161ef2068a9a20e4ac32b0830587acb5e2cb61570248ac60c152170338491408c0928554f7340892153d8cf622c08f71879d0d2474d21a47461e30e3838a01161df3128de1876d00220161d717180c21498c3a12550134048009718dc1e711856271861d33848ce986be1ae18950db48d90d921bc81e21b61cf0338b2d872ccb234e61c732c8d35870c41e021843d86fc0c212361bb30890a648e91b9479d02247961b748d90a186cc41e0258ca2112501740590a9421d1f642149e320880c62788cc622661af428923643361ab1078c9e39f844e005865d42ed23a42e50e300380121238c3a14946330a78631406d01a43861a720780963288865868cfba403619f20780963288869866cb622b550df48e90dd865c32644acb660db49ab0088525267c9aa2e9899d410d0424869129864c41e0258ca2111618f02181a146fd01646f8c21862cd5a149618725799f541cd24641c618332ca12585fccb234c617b3248d31086caf241e922a46342170858022086617739f86c23b861731cf8752574616f0288caa119616b14284fe3258d31859c1722f04d47351975e6058cde604616348b913f483913d351cd465dc8cda5db4d473388ce66164d433518c26350615f2ffa135856c5ca6cf48e323f88e22cb5b3f3568de56cedb3e6ce8b2d249c382011491b2498afe24661572078ac6326886d854cfb6403614f3558bc1852cb6e0da61472db836d33dd1a633cd23e45d4c1333d8c1233c614324b896584fc94627d5027409916584ecbfe220893629089e984dc88227c613324d89955e8c7b21ee97a137bdbee70584be7084deb37b8c3a37a43732dc836d0d7c3722c1835d84bc32a0df83d584ac5e212561273238d31848c3860f2611f2c88b0204b891d846ce0e380a0c11ccd60266987326556117055815e2f061130aa865d) (ReplayFast.packedGroup 6 0x965cefa3ef6593035835d963c1220db658b1958e858f4cafe8f465873468c61960cca221b657f2db8ffe8a5a57b2ca836d95dd16246b65730c7836d95bca029254f5f34889222468b224088f5d95ac5ca14684fe10d8045959c88229d6563245a55f20a8aa1373cdd6373a24d956c82a3a2a2b5955d1624948fa989bc82e2f5a26e2a842f30bc8aa5954c08a219654f05481a9952ca4e945654701f8135950cf121fd8fcd94fc96e453906994ec7ea3f0653700982f594cd16241f414702f81458f7ce8a8f74b932e4896594bc082068652b24e8995191cf0a1918e85949cb8e3e76523146877d947cc622508daa279518b2a08922246887220a918a33c8a9d946c0320bd64d7237917745d8a9d0cbc32e93549df85389de252651722089e9944c93e266650f21d89b9942c93a2f0650704a8d2a0a58292246808a940c15206c52370ce923593fc08a06c4cf733d8a9d93ec12a2da8d2e92064f7453917d93cc34670d64c32f28e9e93064ef06e843193acaa233c91a630364472f5882e9118aa1939d026484626b233a26a25864e30ca8045937c3860f1645b2da8d2e916891d936ccd63da64d719082b9934cc9a21964cf8d88a9d932c93627964c724b89b9930cc0e33d8aa592fc32a0ae64bb33284958c6e14e379519b3f8a319002c00a46664b7324886592cc46e1c964af05681b1929e4a63cc64ab0258ca211364a72b988cd928ccda3f88f45927cdbe3ef649b91b8fbd925c92e26d64931af84f21c8645f18f8715916cb223da63c302488658efc92a05e89658c0c93627a62bb360879a3ea625334b8919875c43a10d886d85bcf023da5013039901240b612b22089115e8cd7a27c524701d807e2b3523f0ce80bb02e8b2d48ec8528ad52370cb804548ad15645052272fca2b9486ceae894520f2d9a45947ecfd68ef51f73bca3c147ac6ae91751e32ffa301477cfee8ca49ab109a1d518cc42626a441b106863146dc4c285b50e310990e1448c7b65e8445f104845d3ebc42284a4637106863518ec41a18e44671048465118c4121184517105851520dc81a20d483b206883920fc81a20f4aab2a08aa926ecbf226e4aa72a08aa52a7ca822a74aaf2a08aad303cbee3034fa32fd8fa10eecbfa0ee4fa72fd8fa53e7cbf63e749c72fd8fad270cbf227149bf2fc89c126dcbf226d44332fc89bd103c40e10c50eb44890e9464d1b646450334869031440d21a440519748e9195404d23a404512748e9125424d23a42451c748e91e1453d20e453505748390552bcd22a2bc51c348a9225463d23e463514748f9145439d23e4394b9b4918b99447d11e47e519f44791dd44cd11e44c516f467916d422d19e4225053467905140ed19e40e511b47d9119441d1f6441505b47d905946ed23647a511748d9115411d2364114c234708c21466d1c6308519746e8c212e6d1962e6518f4668b992bcd18e2bc51934648af1462d18a2bc446b10484698c4cbee8c462c32d78be28b0648f0c783c93eacbf63ea484b2f98849896cc0289664272dba42584dca4e84d41b710881b586fc42286f618b109a18985dcc9e85d61ab1b0a1a9856ccca856613f2ffa13d113c41e113444b1078449217c81e217486b20788690aeca920ae44431078441111c41e111443f107843d124c42212444971088495123c422123448b1088489121c4221214adb2a18ad92b3ca862b34ad72a18ad5252c82625248632078861219c81e21949eb2ff89e9226c8222264527109852527bcbfe27b49e72ff89e527ccbfe27c49f72ff89f53f3cc023f34fbf3008fbd3f1cc023f1465f10a865d844c42a84463830c983710f4cc060f443c730183c50f2cc060f24fc33008fc13f2cc023f263771f6a3811f1c7c68dd648b3c18e8584bcc0684b64870c683610f5cc060f564832208a522484f5f2da8ffe3488f5d91fe29a011647b07a83861f883cf30183cd91dca5e245647330f8d35212ca863b58849896cf0e896646f3b58eb68aa646b32d8d3d919cb2a0d964632ff88822cb645f1a886b279e645b0d9836e0b7a35d8a6cc068a6645720a8915914c8ee2cb644f1f683361c763f7049831e851513b391a3f644e515346d9151234c87685088d289ae26a451644b3258d39911d1762334f3f8d88f3d910c1d2077804590fc91a2458c8e32e8d3590ecb2624864371cf8eee3ce643328c8e458bec41e8be642f2ea8f9190ad22a44e506f448906d909c31e049836184dcdc684d64233ae8eda8aa641f3d0921e490d2462fd92423e8641b8928f41905cec63d964133b18f61903c31e30181ea0a483c603d810e0df89258aee2ba26d62cf3018882294a2cd902c73e3bb8f412b4cb662b4622f30187f688b6137301a135901c19e0116137081a1352a8ca822a8640324b896d8ffc87623663fb39292268fdd22a48162f32d8a2f18fcc41e1b463ef3f9a3db3be8f65407c6d28f686d5002c00a467901d891c7de8914ad33b78ad18fac93e2f063e7049a3e329982918edc7e6)) (q (ReplayFast.packedGroup 6 0x767ce7e1975a577679dea79f868280c5a4301c82729535a3f6909a3e2839a55767dd9e777869a79c5d9f19a866e7675a3b28a8a1628c9a39690ca022879a41a18c9e627d827a29f685f2d88be63b0a2b5a16cdb622389e5a15cbea2f068532408c9201f8869985cb3a985684f2d18a0e303684b0a98162011684757aa2c257b6843494925645891b226d8ade303683f2d9810e0ba8361a0edcde79285727f8683701f8c922408865a0cccde33698b9a0bc08606c682b4b98cda4b567fb59a83f656a67370fd95a1569d5a6614a7365d055a79fe96660fd95a56f9e82a7a09e2a12e9be5a0ae82a12884d26fe682b70c84a67c367ff48291ad984cbe62fa886d78ec89e34c5bef3268f85621ca1e984587f6218cda61f5bd76fb84ce12d84e66f55bef78e84da12a9bed78ee7fe6f6453b14e9f827a7852a7f7453b14e852e1549e3914ede5a14e9f51993cd5a9935ca37289e9e74385567f75ca3a0a9cea1549ca1a0ac56a1579e59a09cdbe29b8e6da08c01200c82f9a07c00e00982f9a06cb4a28aa811a05c4aa12d9e497fcc03a00781b17acc43a3b686d17a4d41a33693f5793de4e7fc9eb21589e917fcc552156a091793de4e7fc856e7f468133f8a691a03dcfe3cb9d1da02c5ca1226807327844143ace9e43a68039ac8d3543ae3ba0b3918243a86b99a3e68e3d067ff1309e199fec3e20fa95719fdc3e25b667f300c83059fbe1169e181a1204cfee20467eb0208305579cbde06483a53ebccca3eb4cb732d8f19578cf9657995e1585e7ea28b8a3a58567eb5158a2a51167e702480459f8cbe63b58f819f7cd2a9a167db2f38c0d9f5c7d291067d32f38a2a30367cf2f38a1e30367cb08081fa01167c7022a54d9f0c15a06967bf5f08eee5e967bb02380962b367b73108c4e37967b330a8de59ebe46e39a67ab2968e6d9e9cb8e26d679f8ada79e8b167a38b1a2b60aaa79f02482f59e6ca6634a89219e5ca6686943332c9833227aa793251804588ecb5e88e48ab22a91859e3c5263568e699e2cc3a34c6787020808a2b364439d1a442249e7460f483ce0cc89259e0c1d607880459dfc11203e80459dec15208463473f0a3463f1677704a82919dcc7b6203661320b88762f2a612850914a451a42a46988ce3c88c0d9dbc87691188ce44da76b451a7670e5a1419d8c7b60e187799d7c3860f3675b2c18b26247675722481e627a67530fb942d9d3cc4a3b866eb04aa6e99abceea9ab674b401a2899d1c37e0ca83c9782cdf21e68d8e7826743299829592fc37e92f673f43d90820ee673b0caa2f59cdc3da58c67332faa6359cbc3f254c672b33ba727039a72340e91d9941ca66941671f0df8bc19c6c9d229d6717280a71324b843193bc92e93b670f58d8fd658b670b54b8fd654d67070fca7030fd9529938c33293866ff07a83cd9becb960e956e33bb8eea5b866079818f418cfcbf28cf4f3f2cf8f3e2a966f7070a65399483b9985cbd620ba6159bacd2a2998919725dc969bda6ea7d2856a73166f714a85561549cc99bac53a14f9cdd725dc967929c9a1519e31725e6ea725855e78d66f314a855a1549f859bbc53a1509fe19bac53214b9c9d9b9c2a20cf66e330f8ee19b7c08e9b6cc9e11366d733691f92d6cb4a2d666d341ca6cf0a081ba0ee66cb024886d9b1c1f20a455e33bc95e18a4cfaa8a48c0d2d6cb3e2d6961d9b0cbd62a948e724188e62cb66bf32e8cb62cb66bb2f28aa5589d6262d39a7d9a9d62e9a9984d9ade3622a95a8b3f89a899accc8e3e166af3f6a69d490d24230366ab57697da0f994f19a9c3e654b66a307b83c5661e6a23f88fda66166a365d8fd665f669f2f282f19a6ce9e2f582f19a5c82e2a866933cea68f8928c0d579ceea3bb95e59a2ceea3bb99c5496c01214950fb43e92599a1c88229389219a0c12e0c9a14599fe64a244667b3f08fc63c1a2aa99dceda3e1524349091a10c2cbea26542ff0c280160bf66732da8d22244666f32f849599ac7be20166673608fa9998c16601149ab05989a9997c7ae201665b08189f5995cd5a1728525994e53226f664f0568525992c07e21b66472098bc1990c7b2201663f39f877998ecdbe27966373a28f898abc3868ab6633021844d98bcd0a3478c618f6cff68f6662b34b8f6d989ccbe00384917f3c4ca7f34dd33748dca31866230e081fa0f1661f2268b2d986c2ce78166172a7a4f625d66132f5a14293d8a9d48ad22a25b660f2a7a60b8d88f31981d19248c660305481a197fc7363ce65fb2c8892197dc0d60db65f322089e597bc3260db65eb8a6920d979c1020c88361978cb8e25b65df1759b3d976c12e0d765d7049835d974c92e2e6620b2c0a209973ca6239b65cb0228861971cbbe26865c30228c9a21a65bf21da49596ecb723498f6d96dc12214364eb2f28b36287882e93a65b30a58292066a5af079804596acd263d865a73ff8f8107fc3d607dc1f607f80453ebc0c23eb65a3339a40984cca4684c659f048835d966cfe6) (ReplayFast.packedGroup 6 0x329ddd410c0b2410682f056a82d8abc7da8ab463317286319b7c6ca9b7484b2d78849a80c64e9224fa735fa7a63e969ff3ba8fa1a7ec9f227b88929e469f78c48a32a7cd1ae4828e49a4fc63e10da93d8aacf068aa8fc587aca8687a69ef283887626d69eb2f089df05a89dda79c386301a855a78c31e0dba29a8d769df24b9e71a74e06673f895e81669b3400a99b3b18f857e6df9a802852e82d698f40288158f6e3daa6386961aa9e85a63e066835869e7a8682b2c087218f6e0867b4868e83562a30488d3983fcefa3fda86d83eca5ea6c5e932dca3d9759c3562cb53f783ea006381a0fd4d4cde227d52d72dd8b2d4b0e9ca20988223108c32a66a9c6a0a81260488d3e4d488163f48fee4019e924b092e2505941a4fd94220de8b523ba92d61ef93960c5a40a1e7921e41ca28e0ee8faa06e8d7a35fa98d4b5d4225058c4e3108de24db860e360a0154b0e9caa71a99aa0a812620590067a48fee3f481224d480d60f892e64ba92d64bb9d661cf9b064b05d673ba8a322d283e28c7921e48b92328a3913e46ca3fe30392de2e08bce3e8a2a24b683b64af8a4a07c9d65a0ac816a0aa99aa71a9ca00e8c4230c802e0ea900634ca9b22948a5e7fc8282a75821da06cbcea06682ba72a99aa74a35a7a488163fb8c4e31088021e4a9d6378a82a505936e5088d82181a015a0ac3e24af92e64ba92d64bb8a3247ec60647e5e937a483e2a0a92e97a4de9250569db299a9b1a75c7b220053534d483e24ae69d320788222db891da73e75a85169cb4008815a71e9c60f883de49e69c74b883ee49869c30f89261a66e99a0fa83e249f69bf2988309a6ec76e2f069b73008a8a208a25f3c4a25d4fedfd675b85867de53ef29183094fad3ea2808a1e4fb53eb4fe8a0e4fa430b20788260c269b320788220498b6e24569af295a995a67d3de3f693e5a65c826208a63999cc81e208a67150acfd2318a992a658fde50a88164f793e6a67a9a1a69c3e24ba542ba658fde318a99250aa9a5a6acb722a288223c0a25f0c98b2d50ad1de3f7881e007804250a92eea1783060f883f64d0a25e4ab69a74f793e6a688c022a28efa2088b722cb831ea4769a34a483f64b46997318a9964f1699f3b18b728fb699b4a883da4b869973f48815a64cfe23f5942247793c5a63c9f650269574e9882e4ed693f1c5847a8788779a4cc1da25189e9a44cff2965612b2cd8c0d6f9ca4e84a5bd76f59be5a36cd7a3358e612b1cac621a65871f98fc1775cd069615b530598d5a7755af700881a106ac00e00881a96b5e9566b585526d45ad76bd9ad56b9e8da6b99b366b59b5315b9b516b9e8daa449ae66bdc5626bd6913a368552a55690336e8dae31868dba44a902a5da932a3683ee0f796f5a44cb1e2bea93ea448445a4fcc9ea4f6913023a911a62c3e25be69870038012087698364299163f69911a5fd4320fe95459d4c3e20faa751a5eda363639a09a5dcb1e2bea58da5cc35256b51b710a84261e0441310491b5a5bc472034696b18f87fda59c0b604c696330e8525a57c27e068695b00681b1a55db8e6cd855a6b9695330a8445a4de936103694f325a94b0218445a51ccbe12258870648b52621694332584faa4e693f2e78f91a4ec07a11168f713da8f5a4dd03a4266933301949a54283e251b692f0fb96f5a4ace5a0a469273328491a48c90a04e47bf1ef8801a47d312a46c3e24b469175bd96fe3f69701a44c366a40e902a43e90e5bd83ea556690f0f683e257e690b32f8491a41c3e268a6903301a8ff5fe96560fd9589a3ed7f620b97e9305cc1618d68f732fa8f302d8491a35d90a0f897816cbc3ea55b5b071eb88016c0ccca1225adf03084856b3c64e3a15aab55383ea5925a9f32fa8d51bfc6fe6a79aaa6c09b2d6a7c6fe1269ad66b784ae1379acea399a9d6aac49a12784c61329b06a399aa96c0c4a2134849a1bf9b02a399aa5a3bc0b612368eb02d8485a39c0b6a38ccbe1235897a3897761e59895a38c7a21e69755a37cb4667468db2c78c062be96565fe83f60fe958a9639499a35c48e00b8c61a34c3e25d668cf028a8a1a32ccca12368c71ba8461a30c3fa5fe68bf0288469a2ec0ae08768b7384a8b33298ceda2bc0c2176821da2ac0a616da8a1a29c35203868a332b8465a27da2aa26c3e25c0689709f850da24ce5637a688f40c90d1a22cceea21d19e42d420f02b820d50dd4365da957a0ff948950de8860fa83ee50d688756c83e653268835da83f655e554b55283e256c687f62a975aa1ec3e259e6877332a1bda1cc0c208746ff1bf9b726cb84ce6b7686f2dc8f6d6bbc6921a69ea91bfc6fe6d284d66b546ff13184e26bb46fb1bf8aee1be686b2da8b7204f50430d5a6e5065c1661718525018c06220d9042065686703380c227a66ff23ea1a5775c5d6149513344c903d19ec67a77586a679a467b19e867676460331f2a6fd79cc87628389b977acd8628584313e7ceea3f58f9d777cb2a3ef8fc233285de1c38495))) (q (q (ReplayFast.packedGroup 6 0x5b38c0e3378eee1cfa4198e5c3161e5a395b07ca668f5656f95b96edb06c876939c1c2361a4e5b05c0820be6303292a301b04c1f227a6c0f0f896c1b02ccda33998adb01cce6a1e6c030f896e5af7c7361d29891adec3160ee6aeb0488295ab0c74aaf766970c9835e919aac1933ca1e67463fbaba847a1138d1614261d727e8e453a3c12a34aa1d69ba4703288ab7903ccbd62cf8a820c58eee2fe8ce6933a5a2981921e488887a43ba28e33c8702a7fa6963de80f1359ccde933a3fa21dab5a3a38d65affc0ae01163fb2d4a3f9afec10e0d765a32d4a5a1557ca620a545af336955d145c5ae145464b0e28649afdc1220db850e13f832299b6bf3046abef0b9835dafac98a9726953021815aa548525af9ca622676bb32c9836d491c0c2082484f20babb296f409b21392469e1a7ba02665bf27fa5bdaf8ceceadd6bdf3398f35af6cb0a2f06bd78b088420498a5e90f63eb878a3e9af4e1e22f06bcf318abcb24e851e3586bc705482959a4cb4a9a464e7391a4e626f6bc32998e6daefccda2d491c23d18ae68c76bbb0af8361368ca223686b931d2ab91aeceb52aec40f30a780f1aedc82eaec64a7663873e62651ef539873653b4da32f5882e336a4a535ad9a21cd9951359cd6635a91ee3686bb32cf8bd62a7656b1f98fce95a877dabcc322abc67df04ba7dd9e4c1069e4645727ea455929cb529296baf2208a5245d6bab8d7835dae9c12e8526ba30c9999dae7ceda3ae8c61ae6ce8a3e4660f2cfa60dae5cdc627b64a72a7917e33c913e488a4a5ae4ccde3cd6b8f3578949850ca0a8506b8b90a88cdae1e09a2579d0987cc82287c6b831d3874264e6b7f20a8969adecbd6336a6969118cf22b992228c7655b11b921147ec7a247e4f47470a42a3d1a55a2336b773c487f23f36b7335c896dadbcf123ef6b6b34a8e65a5ac782a5a877dad9ceda3ae8ecdad8cfea8da6b5f3b58f91857ca528576b5b3368a223916a6b28181c2a9a653328181c20eea532a9a6b5704a8921ad4d16245f6b4f0a589d20a046a7021aaa91a0e06e1a99e8919ec67a79ea02e1a09de5ad2e75a0d8488f125888e33289f5ad1ccca1426b433348491acfcc323108d35acecc423158f1aa966b379af8d3106dc4fe06d850d4d4cc422088c4e2099351acccc363118d35acbc2960a081f229a6b2b9d38f91ac9cb3e0bc6b2302b82099d0c1269d06583025a581217c862217a1a601f8c921436b1f6fb885dac6e25aa006b1730a8c3a34d6b130238449392cd723926b0f2428d41ac2c1ba8576b0704a8509ac0c15208263fb288a3f9abfc48612280ca3346afb835a01e1549ed1abdcd72187818a73b6af3222a1e97b5c5527b56aeb03e847a13f64f31e8879e63d4977143a62eaba496b25a8b7e25d5bd36f4a4f1abbcfee3e36103336a101abac50e13f8cbe8496ae737d8cde61f64b723da4b5ab8c2aa1de6adf2c08b061c76a9f2c18b021c8aa36aa75bd30d283526f46adb0d29dfdab5c04611f8725ab4c61a8046acf326808a21b6acb3c48fc9ab1cafa2f064f393c9dedab0ea368d76abf24b8a02363a843a108fa9aaec88a2486ab7280a7d9aacc1e60a46aaf076a5adaaacc9e1126aa737181f227b6aa32ff888287a64cf3398bd620ba4cdaa7c47a0116a9b2d28bce3a78cf5aa5d1ee3656827a098e61a97ea5e7e76a9352583ea50f6a8f2809a05959c91e9598919aa2c882a4c65ff3bba5fdaa1c0b604e4cf7287882e33d8c0daa0c9ee27d888229f674f30aa74da9fc41e1b36a7b3a78aa5a9dccd624847cf1f38811a9ccc9e3e46a5303eaa51a9bd2460d86a6b361a7118fee3fa3d0520347f92028a391463e8a5e32e0a5e135acd6a3599195484c7d691751534549211a99de5e9bb9f55a98ceee3ba99a9a97df723ca9fa5a96c8222a28b2d390cd723906a573008a862f9a115921cb660b7a485875e1d614364cf2cfa4cda94c1e211c8292034889229a464b192aa45a93caf62c48361a92dcf62a69c7da91c31a0ae5e537f59e5215b9ffd919cb029196a430c880d1a5bc1e2222a96da8fca569b16a3b1108c9e3e060f320b8ce683c6a3710a84221c8682b0c9a82a0db6a337f59fea2a69dc5a8bdfd67f689527f8635722280d145dc9222458c9221b501b02b807204e4e973708fea3ef4c232cfa355258d17623343af3ba91560ebaa1118ec2ee96740f33a58e8e18e901a30840ef03b800203c48332888d6a20c89613cdcf362b88f45a8aceea35faa273eaa3369c464cf9338f45a88c32696364b31fc8f120c9a4b1a87d3064c28045a86c3220418361a85c7e28486517294a5150ebc3ae26e49f307c8dda27c6777299a775a84cbf68a39186a83cb86a7f6a0b2ef83c59abcbd69a55a9f1089a9d95fcb4a9ab519b2d19199930c12e95f49df2e989dd928cb4a930626f2cea26d911cb3a9115a3f2d1a4a168eda3a68f62bb3bca2b9a81c32a0f15aef1a89aed9bbc52a9bb56272d6962584acbca84a4ac73268ac5a02cccaa025ddf) (ReplayFast.packedGroup 6 0x35e91e2680485f1c0870a68a8eea2bb99eea438ad2684882e4f18b5222783aa97b835e2bf82be0b682e69ab886245c917e33ca28e44f922221788ce95698a9233cb523398f4223388de21d84de6808a567fd485f4ef93c627e89fe680aa3ea4c990a01187a207997a23ea470b2bbac2ea43870a0f88b522f38a1e30391aa90a81220358ad25bc882e94888dd1c2e90e2b4835e0f890f51c0caee2d4a90e2b4aa0e67b9a1220ba2462179a223368a221c080d604888de62a913e48ba5a11c0e90e2b4aa0e6848aee67b885e6888da23a28a2233696f689183160de882e2f793be4f18b52227870262aa59e0afa6ae911917245f887221d907243b914e4829a02a808d6664287960ee81ba1c289f62e98f911c2ceee35e8dd2ad69eb2164862a1c24d6707c8ddaacba3be27d47032888cda3bb831620b8a824f093ba3e58b522fea5a21cf921e48b870298190ee44f920a0af887621ea396237a20a6808d6664284b2376acca1c1485fa438aeea838ad268499ee2278f1e3fa885e043812221898aa83ca25a9ac8d3d217cfeaa438aeea83a2463bb831667b8ad2684882e2a08b522278bfab3998aa967885e0af9c5e9ab9172461887622b9a02295a0edb39ceee0c58b522fe8ce6968873e487a60643b88768e59a02a8f9909891e2466676a0f0f88aee2d4a90e2b490f6967aa0e5ba8a1e9f691aa470ac479689679a83e2465b36523339967943dc2be5baa4ea5bc4aefa438ad23c78bfa43d837a2bbac460498b6e97baa6294899ee6849a2a6678bde2cf879e0c5aa0e4039a22a9d921e45cac7a62aa59e0af8aa6b38ce8a3e16a7741ca28e0ee8faa06e8d7a35fa15e6806a0f6848b3e0498b6e97b999e4ef93c69cf8a66b23990a95a8e8e62a656b1cf91f643baa0e4878872a9da409948c3e243d4aef43d837aa438ad2b1181262dba5ee2bba73e0f893c64ef99ee688999e0c5a52262aabf28d9abae2ca8322680a1e295a990a1e5a531948e90e0498b6e97b999e3bb8ad26848b3e4ef93c61cfac7a48790ee8e5990a1f981262dba73e8d9835e0c882e6878a5220116c7b337a4099cfc31a0b683612bbe90e0498b6e97b837a2b48fea299ac7ab388e963f08fbe1e48d7a36f8aee0f89a0266798aa64283161cf81c29cfa3952bbcaee2b98eee667999266598f2280a6f5b38cb6e2c8a20a0b99175b11ec4643de90e2b48bfab378a822cf90f65be96ea5bd96e62f58a2a0498b6e9f6a5ee46891a646a96ce455a28e33c91c20c58eee4618872b38a40ab39967a5c0abf21e78faaaeb8d7e5bb6ce32db81262cface1b39e90e0498b6e97b96ce5ba92d24b2864a2b4a40a59eabf28d9abae2ca83225bba1e2a9aa56a5a86ce3335ac3e247a59e20a82be2a86b0b3a2a81943de90eb378b3e2b490f65c0864a4b292d25ba96f65b9ac8e0498b6e29996a297b96ce0c5ab0a48791a2b38a7da3358a029a196edac2c7a23ba90728a38faaa7f8d7a3638b965bbab0a0ee6ce39028e8e59e50f7a43acde2cf8a822fe96e6891a3b60498b6e29996ce5a8ac7a0c58eee59e873e8e590ee43d921e4648f4221caa75b37cad25bc6cdb3faa289908cfeab17a4223ef6cd7006803e0bd6cd384581b1b33cfea9f8a2a9b32c7923f3662f2fa8a5e04aa2c22108eb6246a52a98b6cc72bc91a98aae2aa3f06c1b181ac19b30c9369d56cbf28c8a2a67267af3faa7adb2eca0e681656fadd8d7a376a56d392c61a3926cb7b2d95ae1d295c9b2dc74e1d49879b2ccb669798ace2158045b2bc05631f840db2ae82a13faca70aa808e0c16a53048a4862d98be6acba786b208322a9465af96b89e9b28c0922b16a9f14284fe345844d3cecbe63baaa12487ab9a3ce6a0f3ba90f68b99192493aa0d956c64aafc8122a88863e956aa9e0e3a96a059815a0a067af298a7ae8ea657b2c0a579924c50a92484fdb27d11e42d6c9b2a48bc190cccda90c64d32b3a4d28b143af2d488760eb641f3baa41db25c08e10f67773faa25a34f8c8e3e067432db81269dda7429e6815287c6c93011a1e28458bc205a8285b23c126299a3e20a581d6078a4068f5464b0b68649b22c2820a58a520876c870c8ac832f98a86300a1e20118bc2a95816a0a0696f049a96db1febae076a139b1eca663fa8d2a39b409b2db82ea02649d70c98f121f7872a3f38c022a18be62d9a9b62cba1e2331889a2758bc11cac42a10887299b4e6d2487696f0c8a96db1dca6239a6c739ff8e45b1bcd2a4036c6b3ada589b19c4b2a3349f322089f11ddc42a1098775b18cbe63b78f91b17cfea8ea48abb14a69222a921db16c1f237191e1b15c2be9676c532cf8a823cca60e487923246191b22288c0db13ca624b48cd6339967a048abf2967aa220a5850e0b6819a1afaa9d43fd0fe1d56c4b0f896f1b11c3e26756c439d5a1e1b0fd6fa3379679ae5e932076ab96a168b22123863e1c86c3b675ac370c9a365b0cc2be0d76c2f0f896e9b0ac0c21246c279218045b08e516680641b28a967a)) (q (ReplayFast.packedGroup 6 0x4b296f60498b6e97b96ce9cf8a5e83ea59ea86a3d259e8916b1e884648c804646cac7e84a8a165bb514b28599cd41ec936268827227a4f770eb80aaa438a6203c8f762db81260d7a3662c9831a24588460c142f35b096ce5bc96f63a787363bb8b3e2f2ac320bc4f77a4380f22db81263a680aa298830a0eb8bfa9cf8f76b3683e24ef9a2a6679a12b23879e0c58b3e642a56a41e98a93dde90e03c8b6e049a73e02a8e9a298830a2feacde5b392ca2cf8316b2396a21e58f765c0a56a59e907bafca7413dde57a9084e9ba4383268d980f1368cda25bd487b97ba25604380f60b6804624f819a26843afa4380aa3c78ad22d983ae21e80f2049a0fa297a2c2210a43e3a2891698b88824ef937a4f3938a4ea92ca2d28eee1cd8a162f4a81121ec3aea438b6602a8f1ea88abd603c43afa438b6602a8a6203c8126210a21a8d940f3b0099d502ac3ae67b83ae02a80f265396f668482ce8ee837a20cd18241b8e951c0cb120c8a30502ac3ae67b92c60eb80aa2d4889e1c0a90e3a68b662f98f1e4ee93c25bd9a22667837a2f78cda28883163bb87363d0abbe487907a493914a48190ee64e990a4b39a2a403879e907aa123ea87062e38f7a3dd887e21e883246590a6a28849a350a0814b3d3be4f197a24b3593b3bb8b523368f4248790ee0c587960ee870616485b6ad652cf6888e4a62a52c70eb80aa2d48702a438e9a2f996f6667837a0c58eee4669a2a1e788ce487ab9a97f48cf2d488cd466cbe61ffcfea3e347030eb99ee1ffa90e2f98b660c9a83e02a889e93482be2d4aa220eb8e9a62a96f668a837a3ba870248890623a5c78a57947ff2f9a90e2d980aaa8883ae3a68f12a6d93be62a8e961d287fe6888a22aef920639247ff2f987fd3a6cad265343afb0b993a0eb80aaaa6ac491c0cce61d28f410ebec2e1c0a90e2d98be602a8a1e2f3993a46683e2a988b4a30391aa47091a28a390ee41c97025b392ce4b1879e89e83161cda5fe3ea87062e58b8e3de8f76aef8e9a32b83ba0eb919616daa95466cb4a2f380aa2878c0e64e870246a83e24708be62d296ce3bb873697f919a3a296fa3fa8f8164ec0f2b0357a38edaa5144fec465b34703b0b8bcea4380aa2d9aa2203c8702b03a89a3ba8a1e44f874aa1e513f2d28c0e46a91c2b018f411c0cb660c98a863008f12a6d8b2e21c8e96b0b8b4a2878bce303870246a4e972f98cda339934662b87ff3faa49a3e0470390a8b6697d88d902ac0f2a43870202a99ee6759a2a65396f60498b6e3ba87fe6848b3e0b3a69a1cdaba20db47ff02a99ee5bd837a1c09a2a3baa90e675812603c994e4ef93c63c783aa2a18be6921884a0268e9666783161cd879e44f900e688aa7648797a22b7993a70e9d326808bfe294ac92839a96e1ff5d3335fa5569255c3b04993be4f189fa2819a022ffac920c8a36564ed8aa1129c3a7f39e8d5e8cbe698da5fd44fcb6e0498a660db8b1e64e4e97a43ac3a02ac702b00ac2e0f88bcea4380f202a8e9674caa620498b4a5be8a2a30391aa47096c244f87360d782be5e85d330498a662db835e0db8b2645d80922454da35bc97025b08e9e95f40abb0b8e9603c9d32368849a0f88bcea988b4a5be8a2a30391a246a90ee8a391c25c096ce5b092ce4b183161e787368aea27a97faa121c18faa3de8f763a680aaa288cae86e4da33a58da274ce90e0498b6e0db8b1e0c883e2a43a9da2998be602681269218a864b2ac91717cbceaaf470303c870267b99d665396f63a5999e3bb87367179a122cf82ce9a65c5fa438be602681269218b6e4ef93c6b21836d64ec322b244e97b0da90d2bbc42e7a34703a438702049ac011c0c702b0b470b2d28bca3a7a6b6ae447031c0870a3a583e203c96fa28a8aee47857a364ea4a266651e3967a90d44fcc225bc4e97a4380f21c0870a3a5ac020f8a90e9218be60268b662f38b4a03c96fa4b496ce5b092ca28a8eee1cd8c0e46891aa45591c23d08cd692096eea9a96a2a5bac813a5e682a88a59e65099da2d982beb2fa4a2674470b1c28702368c3e22f38b4a90696f91c2c7021c280f2a6283e228aa90e0d78aef0af96f292896c11c2e90e0c98b663008f122a18b2e21c8702b00a4620f88709217ca2aaa3470b2f38b4a5be96ee28a8c0e468915695baa6a5a847033fa8b4aa43835e95e8e963ef8d7a36f87022db8a668d98b2624889163449022024a6123e047032f398fa67381c2280a71295d8c0d03ce90e1988ad22bb87021c293ba4f099ee6849a2a368885e04898aa44f999e1e7873e03c513fa43812262a8ce603d80d62b49a124ef93c60c9913e0af82da89ba35e27e89fe6808946ae5513fa438ad26848bd620b9a2a3ba812262a8ce69838e8a8c550f7192a35d368caee1c299eea438ad268487023c7900e688ace23684d6774c8396783485f1c296f60de870268a8eeaa438ad26848a8267b8aee2d4885e66783161e7ace662aa59e0afa6ae45c88cf41ca28ea8483ba3ea887221d81ba) (ReplayFast.packedGroup 6 0x10f842e1869e591c2e90e02a82f20ec994e03c8b520ea870a6848e9e3cea5feab0999e21e98a93ceda120bc994e22bd22233ca3ba5bd470b02a8a62a4382f20ec994e4ef93c603c8b52921870a66783161cd835e0ba8f3aabaa7ae0a4819a68a80461e781e622b9a013cec0aa0bc83b2653999e1cd80f22d4889e2fa8f1e62a8ce6902ace66db921e2e1a7768a3a27a68a470b865a90d0ecc2f203c83b23d18f3a47887093d1cf761c283b20bc80f202a8beaa438b66921a59e0ba90f60f892d24b28f4644aca4a96c4f472d48bfa5b396fa5b096ee0c58eee336873621d8f4698191aa2dea31143dca32a624f771c283b20bc80f2a43aa229678b663cec2be233c3e25be96c25bc8a32928470b0ec82f203c80aaa438bfa233835e0af83e23ce87093d0ca32b2e4f3b2d9836e0c38c233c7ac0a2278d422d496ce44f96fa5b08eee1cd923228ca07a6db919229288765bb48db5bc8e9e84aa24aab048cfa4380f20ec82f20f8967a0c9912a5be96c25bc8a321d28e9e84aa24a68f48ab067967a5be96c210f8a3210b9eb90ecc3e20eaa90e02a82f20ec887a03c8b522fe96ce5b083163bb873623396f22a08bca3a788aa30848cf02aa90e29882920ea82f221e96ce5b087360c592caaba819e066830a03c8b52921a7ae0119702079879e5bb88af21d8f3921eca62aba819e06682920c28bea0c9aa229678af62be8b028feaa9ea8da84a11ba37a08743b302a8a620bc80f20ec82962d48bfa06783e25b0913e59e843e5b3842e1d2921e0c58eee6f79e7e6b688ae46143b30f880aa29882960cbc0aa298830a0bc80f22d48bea066819ead896c24b2967a10f9702339874a10b8eea3d0921e48ca28e0cb96ee2ff89369d58046878ac990cbd1b23ba8b522fe8a0e21da84e6ba91922e083b2a7f42f303c8b52a4380aa2fe8ad20bc832e048887a6679a1262a83163bb8a82339873e902a606487887221d90ee680a3962928936b04990921ee90e0cb80aa21e8bea29888da268893e23348db06688cf0f88a620c292ca43d432f0bca90e02a8ad203c8b522fa832e6679a125bd8eee2a08bda2339a2233688da62aa59e0af8f7541eca12b0648db03c8cda3bb83162d480aa2fe873eb1ea606487887643b9a028e58a4a9b19909233e90e02a832e5bd837a2b49a122f68a820bc999e3bb831603c8b522faacdab399a2a62a879e96788ce0af91724b3432f0cb887b0f882f2a4380aa2b480f22d48bfa4b496ce5bc92ca5be83163bb8a822f2a31246891aa46191c221c887644f96ee967abf22928936a4c82da96b432f0bca90e02a8ad203c8b522fe8a62b36aa62236aaea0f896ce5bc832e44f83160af8879236c3e202a819e06682f2a43acdaa988a620c28ad203c8b522fe96ce5bc92ca0c58a822f2832e0b680460a481e65bb8876228ecc6a13487b2f28a82487922248c918633c91b22a888a284a432f0d7a90d0bce90e02a8ad203c8b522278bea3c782f2035812223693c64ef9a125bd98aa2f68ce64658d42688832e41e89fa2929a0221da3fe70e913690a990a33c920621e82be0b68aa28d7882a24f89a521ec89e3c78d42339887a4038d6521eeb7635e861a391432f04898aa4ef93c6066827e09ca35e21e861a0b6832e2bfa0062ef8a124b1c9ea68051972fa8a6241e819a43d48db0f888d941ec9a22098bbe24f887a8d7835a0cb48dba4382f204880d602a8ad203c8b522fa96f259e8bca33991965be8a328c491aa90aa3fe23696ee21c8a4a41e5197a4380aa4b292d20bc8bea298887a0d691962688bbe24f832e9a551974b4819a192a6950bce90e0c980f202aa5ee95e835e2bfaa360b682e65e891966888cda0bc89fa2929a0264e9e8eb0692c66425e8f03c8876a439a2233693c60c9a57aa8d98aa70e990a783e7820a05c3b183a4e564eca4a68089fa4f1819a09d8046a90ac1a11f99090bcc2964f1835e0b982da0c9a57aa8d819a01182f20a451970f891955e8d196a43835e0b982da0af832695eaa3697b8afe2b480f22d480aa2fa8a62b36830a557819a01182f2a90847a0f89a1268a98aa2f68eea3398f75465e90e0d782be02a8ad203c8b522fa96f65bc8bca46596fa8c491a64e2ccf24b3eb9a2a952c711ba491465e90e02a96f62b496f22f2835e0af80f22d48beab13acda5c08eea3ddeb9a0eb4e9b33ca55d0ebe60a2a942f3030863ea0a40f3a4383ae03c81263dd8e9a465994e6679a123a78b3e97f922233ca3ba0bc51973a68f7603ca90e04983ae0f882f11c2d6c25be96f21c296793ddc0aa03c8a5ea43a0fa2db81263dd83ae2fea5ee9cf91964b393be6679a2268483162f697a20af82e64b1938a62a52c72cf8a823bb8cde4b157a3975a90d4b3c3e2465e90e03c81262dba73e97b80aa297a0fa3dd83ae2feacde5be96ce5bd92ca2f2831646582be0b992ce4e2e9768d98b120c8804624f819aa1581620a152cf3bb8b3e2a096fa59eac3e4b1c73eb1ea606488887233ca561465cb3e)))) (q (q (q (ReplayFast.packedGroup 6 0x8cdc07a8cccc9611247072ba8705658ca922a1830561feae661f8ce6658630b2d982eaa9b63071b2ab1181bcc6a32a88c63888ced811cc72104883644990a520ecc8a424912620e840d4d1c012084456b15a934580ecb668e15e8b1eb9b7179dc4aea31467719d9e76811868e80e467719d9eaa19aa06d19dc66619d9e8989fd2c24cc625781986e6810624707aa37510cd1568a38431886c45616e50ef3bf8ef6318a24e43b61d736fa91186ec02212361972dc8f657a0c0a61648465729c0b613b813d726de467a084b6787456b726856a1548556744456b7269cee15aa839726c56e15c855a737534772993467268576a0e53471589345729de5e729855e7a86163334a61d83ccef21c160efa408e61839c2a60bd60830c7a4dd81eceee1cfa3952e5cf123f3443326f84322b9a5252e2cdc62de421b0868fa249392562bc90822e283b9086cb962e1821a0ee60773eaa336270604f0c783d17f3d6c265383e25ea483b0b2883977cc8c220d5d937799df21aa9d917b2c2ce1e29c853e2cbe63b08f89459d1660dfa9e17aecefa3fca5b9357cd5e1495eb30c98f02a8d4e5f2968d223975e8f3ffa29579fc0be9b9523b3b28b6248e49df2ef89dd783cb369ae4c470e28c45767cf0a9625d6b2cea6ad406c2724065c9f2dbaa1970ec37ea815b73107a93d6dbca869fb43330ca83316bacb3e9a74f5f2da8f5d6b6cb3a93548d327f88d1695c77689f5a3f24e8d6146dcec28b048db5458fde543430b24d91b629188da84c8f92326830964ece5a26757a33488f61590c7e63f3563b338a9f54d1c56672752cf32592c7023844d48bc47614252279b78f91481ca922a3865d3e9cb0a27a451b3ea8ae63e941771468175478da363f79a2d452d6423f796393d0d14a3d099d9452ca324525197775850d44fd0028f351372d8a2c943dcd222464f3b2cd8f39236cdaa23650ef3438f61236cbfe24d8a46af6a4c91fccb4a236472b3c487f21caabe143aeb82572873657449f329489f1344ca52aa24cff3448cfe3184f7706e9e713d1ca8a9914f3b3a2a6b9368cda253e8a3a6764f378359f8e14d9fe9368ca3628c950d359ca5a2654c47194aa4530dc42aa9f4c232b495052dec1f229289ef24d89ed2b1ce9e97f48db2f2aa79235c936af689f5233ca8622acbfe8de48572158acd21ec936512470b12085f90ecd126473435724d8a4297c432f1f9a3450c2cbfea16a30a31842f3295a63903cccfe24640ab3c7a90e02a8bea03c889e0bc83b203581220c293c64ef994e62a8ce61d2832e1c283565bd88aa0488bea2a1920e24f887a3509b7222bc38e2f0470b62a874a33996f61c288ab68488533a7a3ba8d88f351c2d8aa33993be4f1889e2fa8f1e2d9a2ca2b38e8a3ad8ed620a870a21c88766808a4a24da4ca374887a4038d42359432f04898aa1d28ce64ef93c6035819a09f82725bda35e1e2842e43a9a122d982de8b28ace3a2882a260870a21c88764b1430b0c28852a4383b204882f203cac0e0f8967a3398bfa5bc96ce2f28e9e0c58eeeb14430b214a90e0ec812204382f203c80aa0cb830a0af88ce0af889e298899e2b1ac5eb0383e259e874a368430b0cb8852a4383b204882f203c889e02a830aa628a32b0383e223696790c2c3260438a6221e830a2678bbe24f886a30da35e19482b9214e90e0ec81220bc80f202a8bea2fe88ae22a88d60d588520f896ce0c58c21235e90e02a8bea03c82f20ec88ae04888aa2d9810e2fe83668b28ace0c3831aaaa9d9e20788d60f88c21235ca6221e893624f88d522acb7a0d588a92dec10e048843e09c827e0668b660d9a2ca2b38b260c69d9e207898227a88d78d7937a4ea8a0e69548afa4383b204882f203c80aa0c988aa214ac0e0f880f2a4383b2048ac0a2278f1e35080aa59e96fa1d28a32820a07a4038a4a09e96ee75a83b6070a0761fc96a1214c89e3c78a6221e830a267893624f920e2148c464de93464ea8d3e339874a283a07922ac19a0f892d24b2920d21ecbea8cc432fa4383b204882f203c889e02a8f1e09f832e350ac0a0f888a91c2cb523cda162235432fa4383b204883e20cb43b30bc80f22d483b2653887a6848e9e1c2999e22ba5fd1c2cb7aa4380aa0bc83b2653887a6848e9e03c870a6888cda2d4889e2faa59e0af96f60de8bda8ee83ae45c918233c8ae63ba915641b922268a8f3692c990a3ce8f46024886a0c18ac63248ca20aa9eca19aa04d3d1cf468af9a013d1ca1236192253cec17a1e283a52dec2f20ec994e21e9a123a7870a68898aa22bab9121ec0f2a4380aa0ec870a6888cda0bc994e4ef93c62fa8bfa2d9a4865bd837a21eaa2266783163bb87368c7921e488922e41c90ee418920a3ce82be0ba8b7a783990a1e583ba1c181ba16d859287582852ded3be4f18b5205e819a011878a0e98b7a98188766808a4ab304f3b2d98a862b38366979acb22158b1e8fa487b3c7a90e0bc83b2653870a68880f2336889e35098aa0d782ea) (ReplayFast.packedGroup 6 0xac9a59e919835e8baa86d502d3c628393b62f28c4e3158c5e3108c324509172468a12a50a93d6a6f93b64e9a9569d99d694ebca6699c531f3b4aa7d4a7d29e4eb52df2d98acd3d1cc060e18f454a7d2de50283e20fd931e8c9929daddc61a7ee6a7f2d9aa7d8cdc4fa8cd6a5b3c08c060cdaa59367cbaa3e34d9b6838d866454c1b3668c1a3676907a419805639d8e63f898ddad6cbe68ad643b8518b6e90e6b530238445acbdc1a8fcc23a6f153470c1800e4d1501f8fc901dac9c0420c16b133f696b1649ca322839925abac3965a74aef1cb8aed6f3eaea77983526f36aeb0d2834670b6ae701e813d99bc4fe99b850dab0c49685a6abf0c7a8c1aaccbea22a6a9f2858d7e79c48eb2d9a29a0e1836695588e9aa6cd2639b6a971e4a75d9e9c79a7174f9f21d8a1235fa7a63e76a8f1289fc1aa2cbbe2656a7f0bb8ad51c7e60e194871d6bace9e3bb87366ba6a7b0bb9135a9dc1ba8dd6a6f04b8371a98c31ea8562db020a2da0be67bb4619172aed61cf9eea6d9858e1ce85849632ce882e27f8876258671f0fe944d248cd22248667f2a4a71d248cb72248a86d992e67e9dd49232c88f6224489223b08ebe9924ef73bda195a39c4f6a3961332faa131935ce7e9356a530c8836d33ecefe33e8f6d847cb2a847812e408a1496f7dc166fc849e6f745f789d85f5a91c51e1e165a72f98ec296967e7049a36696b835e0c6a7e53c8d15e3c8ab8977cc05a77c6a3f284a609358cda63586a2b7c384ce7b96a1b47a9bf5a84ca5e26845a77ba9d5a1699f49234c82e2346a0f0248861a7fdade0a448cf2f888cda7dcc3e34f5adb2f59ad9a7be8063e169b7363a8bda62cbe63e3463719c863592dc98a92d6977324a551a5bd02a038688b2d9a2b587bc4c232a88c20168c7a811841235ca88901ac06a87b4c1f0a78c1d11ac0a232a84c211a693f300900d20ed1ce476883a40e80e9a31ccaa9b95447a3181820649445a4bc3b230468c750b818a55868c3048837198acb6a3c0a629a2fe8be75a65f79388b2d949c1220a05e7397da1296c9cef25f75aff3f68b4a2838b7e79c915645891a24948c0e2e0a9fd2dfcb4a3ba8b8e2df924166fdb2a6c986e66bf49bb24b89b95f7e84e36391a2455a28e5b6e526a7b55df5f795de66f96d9a2fd172455a5bda28cefa3f0637b8c887ea2caa37a0f359bf0fd99bda26c3862f0687b3bea53944dced244d685b1f883d1a12cd2e9dd61432f78186850683b0b8a2c5a0acbe62f048d72fa88d59fdcb7245959a304683695f7d7de8c999a1957c31e8a6a55e8d757df66fa7f65f768131599c4d373cdce96667ef0488369918cb6a91867c72ef8baa297884606789999ebc93684e8882266827224567772da89219d0c98a9f1673f2748de98c1cc9e8c1670310a84221c566f73f58fda6355df331c9df19bbc3861fa877d9b9c466a218ce98e9c7ea8e966bb2f8884226566b73a7ab259abc12e851669f0c682da8a9669b07d85ce9d1669710a84261e1668f0c783c5185c61662b861e5304617185861a543416b05a8211991c23208a9bb5018c8c2018625f300a25d98ec32202e5bc36f0824671a47030c6870198deb9a3cc62871f6a285885cd3a34d8f02885611b98da11a82c8dfa82d663782ea0c6388a0d178dde369bca6ee7d25e377929ea214d9e35764e0727ab84a27cc43830e083c547ac4d212e9e211a0dd9247a868179ac6aa79a602f19f86751a1c68619c869e79b468779e868680b55c75e583da5715adb289882e6b6662f36aa5f17a4e86e3239e91541cb7298a54ab1658d9551dcfde3baa2491c7cf021c7544f5419476513a32652a660f8a7a38201d83058e5c72e8e5660b21da6f551de70251d66079428c618dee9ea3f3604f8dea04d8a0cf028a0552b033848d52ad4aa54a83e251d65f710c91a196cd002812e04a7ab866a81c65af0c88106851658b1ec852595fce1e88a4fcb3be8fc9179cfba1798de995bc5c632fa1bd926cc9221a649325488ba20d4a3f38089b228f549b924a49a3f88fd668a521732f8e8348584920328b2d321cc863a0a92e51b4e830f783e25424c87595a8c252646db39e8e821b6463739d86351accc861ac806610361f331d840d307c6e630757733248d3d56ecb6e87c8046041891526edd6aad489b9204d8da20495ba0fd9695436e35eafb481343697728c998b11f4c7d2204451b8a3915635f84320ed851995ac0ae9de65630c7836ea78a55f09ea55b0df83c5955c32207783c5944c1262db8be2210a23a297809a24582de87c819a944652371588c282b64e7326a551935c6c684464b30098032084649b68c8fda68864934789a25727c00e00983067275d332819d3190fca06a8a64230f8985d907c3e25d5641b0f8976d8fec41e10884fd8fae88e03b63cf2d2a68d8efca52aac50db5a583e26364c1f86d90daa2f8c1e18d513331c88c203b913220d63872cf8b4a65c637b8de83c9892cb4a336a3128928f318dec36e0d980ae01da849)) (q (ReplayFast.packedGroup 6 0x25d5c17b2a82fd0c2d3ee0c243af2cf83ad6fecfd690f4ac72cf8ac5359cbea3595bf304aa7996f7c0fa8db58e33c2ac69509cbe6ad7540b01b883d501ce469ffa129500c07298053f301c815aa5745e3178a8754e4d39254b962e0fc973d4e4d39251583fa55b53930ff93914fac4b212b9bdd215cbe221553af38095dd37bd3ae4fa8dee13884de6fe53eb4eb9bf27b984e67c353af4eb93ea12c84b670c53eb4eb9c161309fc14ebc4ae12f84ba708539f4eb939e72684ae12f9e594ebd3aea8a84c61359eed4ebde1e78684e278a539f12784aaaa353973018bc22c483c94e4d52e0fd947d4e3d8e6638537f2db937704783614dcc25e0919ce54dad36a7cf85a2754536b165859276153671599366165859271d536773085a2719535b72b9cf216d9c694cadef280685b6757531ba43a8fd4abcc2e91c52a71ed81ee9d752a33faa6794a7cfea3f1529b2dca5714a5c3060118322483528b2cf8a822fc88769ee43130c492874b0a91a4f14ae702a8c850c4c3124f183124a192a24b88ae649794120b1801e01082fa4a78c4e31087b61f4942289993960fc927a91e9e0a4db52872b9a3260c493c5490d15e4938f9d0c4cae62b883112b3e2b61b28acd2d3c6be1b08ad90c4cae60c48c063c792422d3a9a20c78b66899ab39497cbe63d14b4f4978b0649083862d383122d2929e2098a8aa7993a64b493b64f9aab63ba91a633ca3ba4dfa2ae4e3a7a64d887e20f2525fb0192422d383124a78b4a3018f1e4e992d24edaab64698cf28ee937e8abab3a0c783f64a452432098a8aa7993a61faa75e2d3929e0c48b4aaad91a24558a0206ea71235e8b872e1a2d12d3c3123c78fd22d3a99e3fce53a2e1cb2a8c84b4f3f4a7712b9cae64d091de4c44ae70c48042007802e00e8b4ea878eee2b9932a4a78fda4c48042007802e00eaa1e401a74a4c6a7a699092f92d3d3122b990069974ae74ac929e4ca93322858c4e0c4a9922d28bd230391a28a39156310a7660fd93124a091de4d08dde35f8f9e4c5a0fa4c693324ac9ff235c819274d43130c493c6ac983124f18ae31ed88010c4d2aa89f925e785929a0c483864a7892e3138c563178c4230c8ae22b994264f9942a8c987b680c83ce4ab937606e8b4e77aa5769f44ae791ea7b52b8cff24f9a326a7192ad0c4d2aa89f925e785929a4a783122b98fd20e1881e00780423638ae2a9887e280c92924b4a85e4ed82fa7fc82c60648f9a7224ae73f4929e9dc8c563178c323138c4250a881e4f5a85e4eb92d24e7a5be45594092b8e7724d843132808bce24b928a4d68ef2a108ef24a28ae22808bce2fc8d7e4a18b4e0c48c0e49091a22e1918621da47a2b952874a28ae24a58b4621d8a022f38bf2303924246891aa2e19156a778af206e830e82083d21f892854a5d366a9892a64eb92954d9d2864dca9da4d9535b2b8a26691e93594a2c7922b88a022f3a47a9d7a39e4a181ba2d38c0e468915610ca9de35f8ae7b0693652b8ca022f38d8e2b89c5e5f787921e6a75e06e843279c91a24fcaab62da8b4ea96a39e4a24ae32808bce2b88ae6303a576925529b4a793ea899a47a4e4a7b64da9406363879a3bc94028ba8faa494925645891b23038ade2d389be4a6a9c306ea081500cfd29dc93a54fad29e28593ea4eb9401a44d1a28dda67306e84318bacbc63d15e174aa925ea449e168baa919852c12685262eb4b09e174a7881e0078c4e31580423178c4230c933250a93128988dde4d08d7e99ca85e8ba90024a092b20be82c678569bf049891da44d25e89f92aa4a793ae4faa9c2a9fa9bea44934236392fab0c9311acfc4e21359bd9a9fe9be4eb931a4c5892e2f3a5be456914699c882ea2f92b20e58965a70d3ae4a78d7aa70931a4c58bce96f9156468a84e4c48fd23138c42898a64237c69c3a468c4e310a262b0c8df1497e7660ea925ea7083fe0feac3e4a469c38c9925e0ffaa7d497d276a70a326497627f4aaac4689fab3ea70e9c249a6b3f89f803a00bab3e4976c470fb83fe0fe927eb0fd2b28c992d1b0ed42a4b956db3bc96d9b0cd00a99056db35f96d9b06d3ae4dc63ff338a3fdb03c3f64a0627f89fa9bf4b0a91989fec0e89fac064c493424ac929e207801e3138042310a672a1790022faa9be44f8dde4cc93020c18d7e0b39e15b03ec06898a91db02cefa961627fb018c563178c323138c4250aa9be89f93d5b01c8262a2a9e5a69c3f64a167b73be8ff29eda2d13fccefa3fca5394aae9a64ce92ea50683f64f7a3264aa69a7a699419af8ca9a77f6b3f820aa6208466f72db881e2088912245812eacf58e79bd98e5af6cb6e8976bb70c7ab39ae8df927fb85368366b972a288222d9a25dae2d2764a483f24b46b83178821133dcb3633d6b274b09329a9fc3fa49f69c70fd92eda55ca0e79c525f49783f64986767a71932a49a83fa4ac5e6b19da76679a86859d9c6761a5868599cc81ea1793254fcc81ea1793f18bac81e0078c4230ca85e400a9b2) (ReplayFast.packedGroup 6 0xbaabf9037cb56037a3fdab4cd72ab449db0ba929505ac0c62c28bc22768169946c0868cc63bf946a3be5566a0b8938f85865c1ee7338a56865aa0ab23c29201c828db21dcce9df8291655d95a6538fda655619707b8a560a381eeb218b26865893600d6c8707ba4dda82c1ee0118332a82a755b20ecb66556c7f62c98aa3f698b5b1ac0329fa6c672ea8781b17ceee8f36c532a1a786b346c4f39e8f19b12c15a8896c47a99a909a7dcc2ea7d6c3f9b68f85b0cc3da5a36c1b12d9eef164a1ae7bb6a67003802206c672b0288caa9ca66f37e285a27555ccf2099ccd879e1e61895e3f2088826279831178cde369bc9e3214b856278f5e33797854a78c66f378da6f215baa65b01ec06b069cda1589d01b06c5761579fc5b01dfba73f85668196c0320888260c48a56b006b3b056ab39b00c9e66d48dc635789e9affc5d22016b8f059828d3a1e82e0a046db1938eba1b68e85ae0c15a9626b5f0fd83ea5915aef2f59aeda56c3da60f5da739a8cb239b5ccf208a1960c45ccb86b8461731cdc60c4a90130dc01a00f82fa30d47a364a87a26a0403700da95914cdcc67329cce14c9da5733dcca7e1855e7335ccb158856614d9cc900cc03200581b1acec07206c6ac71649ee1593e62e593682b2a1a829aa3d56659683ea5cb6a5b0fd959b0f895999fee7fa0f8aa59571d5c65ac619729589e9759c2ce20ca3b943bcb7233ea24e43ba195658c31a0c1435b0d699627596a7f009800e0c16a5b0fa9575a92cb667dd62b7294a3d525aca2220b896976dcfde9f45bcb6f283460d29c056f2dbca0d49db53d8c07aa50a6da3d85f772f99f6b92aa2b57d8cbe62b65dc301e84ee10f5db376c9db67dd868a7d85db376c9dc219b9f6976cc6a219c9db18ade1ce8ad6a2b04b8d2e1435e871379e85a87c03200581a19fcc0129fc60ef3aa8ebe349a0eda7acc9e98c69df13ca2f9950c07a10f62ff2dca2fd3c3cc9634d4dd73758f0e59061478518d4192ce54217883d1877c2ee0d758e70d68b2d625c3861df58776398811619cc3e87754cb61b976a1e898dd519d466522a4b25da546751983de0f894c9519d4660fb968d1c5d89661d986511fc63e11f8715a76cbe22d8a2b5a71e9325a1641f907967559cd7520f8967192cc3ee0fe9645920cb6e920534792c9345a6fc00e10da66d916c12a91669af3f98f8da69c31e0d869a385887218d8cc864c68b222c0a9bd22bc52635788ad2aae3622aa6117845a2250f5e9ea0f564172dca415175c5d602b89d209ea991a65c6c2aaa69930598211a57d5ae623874262c50a303890a2a33691b0d180e1a3fec025fa68773008bfe37a68432fa89a10cfcc922388b2e34c8b6221a42af0ab833d9eecb622cb63472da8915589cf8e2fa81a52d6c312379a3463774b435898b5a2cd8b4258c66e79b995999e6e79a567677b0fd83da61345ef108842617b667b980800e9de662f99ea62d94dc00e94d67b70f6a79b0f883de51466e70f8961d99ec3da0f895cd98bd5820fd97b9986c3f252b65770fe94b553ac3de53a651b0b382c257d649f004a519924c3e2600647f0c7a55691f5d5f20883124fb9d5e36f89f591ccae6595643f10f9c9551ec3ea59643e70f994798efc2ca5bc636f3248c8e8ad634f0298caa164a6e58bae35e0d85ba77ba85b67f941ff1f881fd6bec2fe9865ab36c49afa1299ab16e8e59e4c65b9f6e78e0638c9ba16e7dba63869b9d61dd8761e7974d89fc766200446316584617d5c5967d5624b157a0f9874c6e657761bf962880183ec5666e16047172a8ed79dc4b67bb458f1639e75179c9d239585e501ac89e01a602f3298c6e1388f2a8745fc313ba8ed7d5c4ae1b9846332b84616c8c4ae1b9846143fcc1e1b990fd6c6cba23e45b176c69b161589b217cfcb122bd836d7bbccaa7a044ab31d84aa32a8ced7a4c596b195ca72309ca579ac09e08d80e5218cbb62a18ba2268886178ac0722a28a92054abfd6b0dac20d39aad785caf6ab15e0b32ba8aa780ec9e3655deb42c9052072551b22e89565318d2a5465da714b9d11731dda677a9cc61529cdd77ac5761539f49769dcee7d585467f85d873098c2a3785d5f00b803a0825aef2cea34d4dbcb6e04ba271276cbfe2c289da2f0468705982091a0c6824db9aee765869e7804677757868619d5d5f80b9e69754cc8e3b8536f1a09aee1a3869676953634038f523e452fb57e950a0fc96f54afea4a738526f4d8926e4be936e0f892bd49bd26e4db831207b87b60f492be0c7a9a549bd36e49b83fa4af5cc3054827627480c2ae05ca7016a04544cc05a44c5c9b3f8a2490c2cbea0c253730989371258cbd62584b7f3f68b7d722cc7a9245c773be9e91502c0fe8ef4e5f3ff8e5d33dcbce33d4c833229409250c94298b406b320806971ac07a7295c673faa49d717d0023e253534d48311277cbb62775c3305cab8d357c172357523b2f89239708e9960c453efa6b8311465d3ee0c44197171a1be30e819525dd196))) (q (q (ReplayFast.packedGroup 6 0x956c3129e04bf32fca5d1931e55a865644733c8f3a8ea5d5f75786d190ecb6e9f7611f0498a669dd49c72c88d26271a11d903dcc6209a65a0c4551f064951d26ec87627f89b98f7cc129c880ed8c7cd8ea555be73489be58c0cffea6662d725f81ad05ae37605a8b2d8b4c1ee8205b2b6caaafe7b953230c78c062dca9e24c8837e9a8436b3c083260da62bf00884958a8d52a1c862833b1a38981ec5c213f60570c880f60db60332faa2bd757e3de1b3552b2cb8cd254a5ba708195994c8c31e2dc8f024c8a29e983a3f62a482aaa685a8b89993196a0c87627f91569315a7f34aabc169ec3e2616581f2c08b2a9fb52a33aeaa014a7d2a2607929d69ac87627fa44564ad92a8b45a47756a2d67d259bb6e99d5965ce53a64ac7ea2ca83d11e1c7ea0e18785634cc728d3584b25f898e2f05847009831a9875843993856960fc826757581f36f83115f5ce2a7f64de730f8de53b3cdda0c48ecd5cec4d279257372ee83c5379cc4a379572f07ba301037ca1203756d3988820201156af3fa8ff142fd0be1e89a1542fc7a242f9a19566c31ea1650bf1e890be6878fd668485ba2d2a7d2468a28e56683e264197f6075a266666559b2f3aa6256655c3048850942fcbce1e89a1289090bd566c7a242f9a11504c7a242f532786d84112f3c7a25668aeb1e89a111efe7c687847a38d6a9ca1ef97325cb91de5ce8fde1e8960e28a8bce5cd8b4a30391a28a39b065b4a2baa7596ad1efe35a1ef8aea8c991de504984a1e898425839b065f59326a7298454c9e3262d29db6468a28e0759325559cb6e049abad504c3e21ef540f335a4811efe35a2baa3265708aea8c9983e6c199ba0de9a7a1e8960e50399724779a828c9983e1e783160dea9d664aa53269a87bea729a7d1efcef28c9983e1e783161ef87368ae924e49591c2420a31e0ee9a4606e81262948291503d1de6a09a7aa6c940e2ba961a504864a8c9983e1e783161e8960ea75992a94c9a6aaab9a7e1efa2ba493a2e681e98d204882925598a5269186069b5571faf182915c2cce2ab45623a918c61587ca56aa9561b043abed575ccdeb1755672ba87a258389fa5598b6e0498882344a7e624555c351383fa588556728a8a2269148872218df12bacaea5cb91de5ce970a2ba91de5ce95665cb95c257596d23bc87b60e187a258383fe9d7944e80c81ee5aba7a65c755d789995c3aa38aeb570961a587a35a4778ae9570d61a607961e1e8960e6a2a26657095d56a2e6e6586d61a6a290069dc5a8b0fd9a896fecef29e95a8faa08a756a2d61a1e8960e69ea7064779a821ed83869dca032400a75e89992a664a9a7e06e99ba69a879a6fe561ba96a959570cef26a295c29e9961a0fe92a65135a8b0e1a0329c757172ef87795c2cfde8d6973151ec192adc47a31e8913f3f4a2891efcfd64779a811e8e74a51e894e16e972e69e913e65c8bea1e89a7e4008f8d1e8d1de8c9983e1ef87a264a9a820de8eea999924e49591c24209b0666e83161cd83ba8c781ba0709a4684e9a691efc7b21efa1da69f47bf1ec91de6a0a32660f878a1ef99ba1cd879e815568b049a43944fda7a8c9983e0de8bea477913e6a09a7e3baa9d664a9b061e8a66666e924e49583160f7a2e6420944e81e83ba63481ba070812269a8a4a0a4547b2b8894e16e9479596e0661569e7958ac73eadd56230f7983d51ed61ea56972d4edeaae84e53233019eb2a6aa7f50dacb723da836aa39872547de74607d83d1431cffe97350bf0f897f5314cc520115027049a2a12bad62a3f79621270da1e3f69a1916ed47a16e960e270a9d65bc49c35bc9b065bca32659697165b489c24779739270e9ca5cd8eee27097323f88b4a5ab81d649391c2b1e968a0488aea2faa6352baccd6336970a297a439270e74a5bc438f298a40d075cfde8ae4177066893e0e381d605d45bb51e93220f885baa9897f516ec5ba89997f516ec5ba64197f6270a24268749c32f4a71e6868fda6668eee82081ee67f97de8fd99d116ec9c216e49c7296812ea1249c34ec93b65fda7f69c745bb66699065fd994a8e99a1e9c78ef21e6aabe82098a606e81ee1cb845617f99fe36385ba43190be43090268b9925247d89c62ba8b8e270471f1f5871d6a1cc963278f6960bc9f60c45323583947a6c193211c7c3268a0871d4c8e326a7293220f891de61253236a1a3260f893225f5580f296ab695e4c7361e29fb94c8e3269d298422fa98462f483fa51393224c9e9d65e453232d28ef24c993221e68d828a489fa28c8a16603982e2dba7ae344a7e56a1ec926a191de9d29a8a6a35a873f68fde9d29a85b24e326898ac920f89849b24cfde8c9a74a0f89841997d00299744333638431901c3761f05a5b066a40567acb260f4547b51e96f251e959b0fd95f551ecae2566aa5a51e559b5669565607d1de58a57170fb944d583d71667a9a5a0f8981e8c9960d920c12692061633f9a369583c3f6583470f1c3871285863ff8588cd23c64b57) (ReplayFast.packedGroup 6 0x1808ef23e8a70275a9a026758202a9b98aa12181771159cad043d5fa0c7950a00299ee4f193be0878b662f9838692383c68c2aa628998792642999e3bca70268096d20b7a352934400b08795fa50797fa92d817668480aa6898bea65386fe667871e688a2a2642817e067810e0028b260639a022928936b04418f3bc879e0c5837a35f8faa49590829b3400b043819e02a9a262dc93ba4f0a8c20d898aa024800a2bb417f68480aa689994e4f193ba4ef93c205f9a0200298aa9679962a30417f292893607c8fa6774400b1cb842e3bc879e0c582ce2f68a820de8bf635f8faa492924e4959062439a2e642083a61ae86b683c83ba063817e3a48ea218b845a029800a3de893246362a31e7831602a9a260de994e43ea2ba62a9256967a8c2420831a0ee83069fa81c20248aef80c9a011c7d99e6538ffe298a3aaaa6a8062bb98a91bfcb720c9aa228e0a29e3c0a60e1c798aa9508a920aa86fe8a8417702a9a268bc82de4efa5126758ec2215837a4f1a5a69fb9a226808d7e284a39266783161e7a60a64281764a563938bc82de4efa5126758ec22158b720c98f02936a39192dd41e32163933c093be4f1a5a66888ec29fb9a0241e990a05d87d6ab55dd32928936b1088a96d7cc62731a6be92d541f65393c64ef95fa087831e5079a126d79a9a6899322aaf999e62a8ef28e7aa62937a2d2705c79264281ba68085fe1158d8e8e48fa96d7d94e68482ce705950a0608c062faaa6264286026d79cfa8879dd13e8d172460a28e41ba6fa3e85c176539a1254281826a69a260b38bea3ff9a221878c066cc9cde8879dc56a6ceea9eb5a67747a932781541f57e885650788eb4f193be0c788e9507d5fa2d9941e7dd8569507cc066db51f77a8866a8104ac71a6a065276c2aa9fa496f676882e67c447b060819253f421fa40963668aa9ca65f9a2a0de83aa6a6a9566a583de54d896e1e88bda0b39d663a7a3ba699918233c906e48883a62b1ab9205e99c6637a526048a59e9fc82967058a4a11e846e087496fa5583de54d9a2a2d98be67dd89da6998bde0649a966998d726a6997e47dac3602699c61cd9cfe06c81560568d1269d8a0624b896e4509156a9a99361ec877d47dcb66a56aa229638122143832213f91f611da66d276cb667dd9422507997e944856a06689daa56da9a6a59a5233698de350842e7a769578d69a29a4cea1e9fa690361596368c99a29a39e6de7ab685b0f79531a0ce3420f794f198dd5ce8d095d98e5db6aabf8d427c0a062a0ca63543ecef28ae90fa8e54ae70ea8ae5a12c95e827683b1cdabbda0de51e2454f0b0d08f09942ca560cc644f9138d8235f9901913da06363990d195c7261958a869424f0b1e882fe0b19e05195cf0a195a44d9f9c60e8865afb7179af99ebe342899999d9dbd6d20b7a4d19c0cd8e28281bea8966bb1d28f9d6bedafa1e863431cd8f9d155dfba1559e790f5cc060f55ccf13c8e654d4ceea999a342b1e4dd73758bea3e4ab66af2ab9d276c12292189da9674d930c481ee733935107fc38607f41f707da2390ddc3760e945ab35480a232b85aa119ac9e36466b7a0fac259a6cf2a7f7551f060951d6dbc1ae2f89b6d9a5cb3e339882e27fa76d96fcbea2694f232138f2296f64b72988e65239c8e634c529f3958289391ca123368e45490c8762bc924147fc7ea4a74f9f2f682ce9ad4e4735f8e4647f91568a38f9d52accae52a606f78fa9f9307c66e3075c8b130a06d588c822588540309c940171dc05a7224ff73fd9c755bcc7a25bc48572d988552ebc08a92d49432938941277cbae27765eb36c8da636f831231861d79668da636ca1d60c4a24d25de3fa25d421b2fd82195b6cfde5b649233ff892120ec06620e651f207a7e51c0cb1e1c04c1f12e8c1d92fca529eb637b109a699235cbfe235470b3c5a37917ddcc61c285f517ee902af344730e2a1e29e0847217e637b2c88f0a9475e0b26c85b6782636f0e1a37947de36e34c4c470b78c451fbc3261fb91f5903ca5a903a6b9919e4be60b49cf2738b2d903c93e88e884229682de56e62eb0e187ea9a5925eb335d9f24ba83560bc31e8a6a2e9588cc32315a40d484c31e97a4ed3208882660b49d722489d5120e57a3da433307ba4deb23833111fc7d69c0847d0cec33a11e872111fdd9e1f5921211f84828788ed14c7eaae8574ed318f92121f5842258842ef2dc8ed20bbaa7a4c7835e919a55517ddcc617d683727fa50d847cd2284748570ba88559fbca862f88a4a24da9da22aa756207a1e19f7ea023b396419f1c8828d167a71728df167ac7e208199ea27a671f2d88ed2a0e416b0e18c0605a67070e187e29a581fd922e48a3b36557a0d8f6905acf0205a650b3348a8648e8be298141f70b782ea07d6197942a2e1314e932865494b0c7a29a30183868b4a5562f08c5225266e72f9a6a33b08f91996deb2a6a920d98dd5de64b845663559b364799b211598c1988c9ea0c445eb108842617a65d38b08d39)) (q (ReplayFast.packedGroup 6 0x27b8aed2d6c0b613d8f790ecdfee83683b228fc56674744133328d5a2748fae8da8df10ece0da4199c567fbaba22d6a0be0eca64e862857a1749f3228fa0ce104a8867224a3f8259f32325a632201a07291786ea5b343b37158b5a82f826638c90822539b966e6a0de78f83b22648982864a4aa12691c68338c6a2318e9247291da86d916e7a48a3e7cc9d8226aa9ba6dc51c7126826613c9f32463de9245ec59686b4b5b1079c56420894e262a0ae0eca0de356a64e8629b5215e85d27cc9d828259ca608da0ce3258e5232ca6322d6880681ca45e29286ea53b43b382b8c7a7159082253917a83384e69489df20ec8e9145ecd4e3818c7a420894ea5384f27cc90fb7a490a64718d75439e5828cba4a9420d082747a0da1599fed2f3ce522f35083419a82eae850677fb9063836855a7ab4fa738e9eed3e8dc5682ba5223e7c05a31c9e6a9c8a8b53dec07209fa9213c2e072205835257f4eb702185369f09f913a8de92b2794a93a4cdfaa2c4bf70529e760299de92f3ccb213ea449018cc6a25780612bbc9b25c94abb137a07123accbe91247c3667990a11598a91d3c9d2977471f67b9a1220b99d51bfda2a1e7999d1aed6a251b81be5bb46135a8861251b462f1558d7e36096a905fc62e360817d18bda76361993516bc5ae55c45575d296be36197290eed4863609469063c18e9e642c302a9589087e8fa5fb410f5d6873e5f2400b0028342043821ea6282fd087c21e043800a78182c6a628f0a652421f043800a0d082c2781821e02082f6b0f82aa812421f747a0da3e18572a39410f00283420ee800a0d0821e0bf8be69a8800a043821e18b85551adc2f6839aae118bc00a0d082fe2f9a49e18ba2de02082f683982aa4899ad678ca82a24ea58a5c545570d093c640382fe2f9acd694d862e8b78082696a0e60a892262f99ad678c8f922a18aba3b58eb6a0a893a6d78d5d087c00a0b086b677182c20d08bce77f8556156856614d8bea765821e7b246b77719dfe15685667659c8692aa9ea7d8455777f855a1599d967b2a9ea3e4410f00283424be900204382fe155410f00283424be818e2f98342043462f4898569155c2c2779874e9cb43bb98b994e20087b6653421fa0b9db9063c3da986417f35f9921002c00a6c1818e00295ce64fa35a65d817e620962a65e8b72400a9d66e69b96a7baafe764417f063817e00295ce8c9a35a65d97ba087993e1e78ef20de93824e1a59e048a9d60af98ee9998d82181924a7f99b324188dea579ab4e65a80822fa9dd10dde54210f808e0d7418f05f800a0dd818ea759b062dc83ba9678122963a57a0c8a66e02384836a1844d0eecb720eea806950a2fa12043bb400a5b281c9eae1a7869a838a4d6781418f0dd818e0024377002817e0879b060dda3260eeaa4a1e8855661499c218ba9d664c462f0dea35a6a4aa4a1e882ce8ae90fa49298da418a59e3a592262fa9a61155e3268d68eea8eea34245c97da577a28ea7598f693ca6650eee35a0ee87a22f682ce18b9a928c9985267083163bc8a822fda9d615599322cc8b6e181a2ba43e9a4e492924e6368cf22bc81222a888a6706462f0b38bda3ba8e9e0eb8f9e335a5b6af743bb8d68b660ee9a92155d9c28c99852a75993243eabf663643bb1558b66a75abf62f9abde6daac520ee45578d68b66a75abf62d98a86af7abd68e543bb1559cfd0ddd63257695e28d087a22f98376567837a0c5879e0eea4aa7dd92267d88b323a2a9ea9b6a5fe01ea6d10eed632576873679e9792156a065060cd5ea6e417f0ee94ea002817e71787a20b39002699a28a547417f05f9b06002417f0ee94ea0ee817e002821e06083de54c94f23baa8321ae4183060951e54c94f22fa8eeaa0c87361e883a615543bb00283ba400817e1ad9c5e1e882ce8c994ae0609a650eec00a6c1817e002862e05f800a116821e002817e06083ba61497da3baa3421aec7361e88b666da9b6e73f43bb0ee817d1adc45a002462f8c994ad116e3265ee43bb8c980090e9cb6692aa1cea22417f51483de05f9612573800a56783a606396310e9d5ce002821e3ba83a61e89d66901a6350e9c00a0ddcbe6043417f51483de573800a567817e063d0026be417f5148182573800a08796323ba817e1e88bda0b3a3ba98d91821f0906e0dd417f2fa800a043c7b69cea2f66958b063ada79d002c21e57e994e00299ee043817e5fe837a2b99a260639a120b395e6417906641ca28e45e9d6a67581268e0999e0c5879e3bc83ba3ea81ba35ea15e6808d7e8f89a21063d9ee2b99a262dc837aa17a2f23b082be579905e41aa28e453818e667a3823c0a555063e85e20a81922f7a27a2e3a5a6063897105fd3c64ef817eaaf98aa0e993226678ef28e7aa628b49c1682043a70c78a86a0fa2f22f982de252417f0c7994e6899a9a684a83e23a410f321800a06b99ee65395fa087810e68482ce6a6817e689418f35c9a2105fc31e54281922f7a39ea98a2669378792642999e) (ReplayFast.packedGroup 6 0x29c911a14c94aa86991d9531cf8a96054ab52a9bba7139c4225794fd51cca720ec947252beb1a526547329c8132446853239a947223d946e476d1ba95b825e47654ab53094fe137a9d151ccc968698d3e32f91da097947213794c151cdf02a7484b253151db6ee9c4e6fd9c2e71084ae257989d29cc3b2446813213c91da3498d2e869881629c541f6ee91e7713895e710425b6ee825a7184a73547941e54391e6099824a26b8a72742541f6ee9c4e710895e67c51db0ec951e4e1881647651e70929d1674494ea72d51bb46e9bba08b9bc5476c3b2446813234aa1a64768cd65ba96e651b96fe3c98f8e2f996f220b9ada0929d05476dcfe70ba9d20929471473e8126ee51bb08d824a71b515f04e81422dca639446d11a2bbce622bb511b06b8132a0b8aee04c8e6a09da94e20184f217c88165a850ab3539e09362c4e612c9f2135dc4ae70b4ac71379f0124cd52e54e8fda54f48bf22f9c4a137a06122fc4e61389c2d229c25e8fc48079bc858a1619d7d1bddf8214da0c104cc6f624c9e4a20181327ba84a27ee480735d89327f883b27f98dfe15a827e39a88be7f6413335d80b6229856a01c89326cc9b361bd849a78d815a109813204e8b6e0d58312011831a334a8ee17185c220148a724c9fe20ec9fe637f8ac639a88a67f64ac735d9e3615a815a2b14d7724c9c1a24c9e4a1bd84d27ee48077569fd20f4880e20149331bd83b215a951e24c8d764f0849e362827e39a88a67a64d8b15a80728889e3535dc3b21bd8932362972a547849a15a9e3606590fa09f8d7639a89ee42a972675289b27a650fb01ca22142ac4ce3e6c55a8304d7715a827e39aa8f632fa8ee1709e4e203aaca3e69a3124cc6f624c9be21379e7924cc6f613284c670b48070ed96551bdc3b21bd88067f89fe67068dfe36290aa39a9fda35d893142ac56a4fc9e35362c56a01ca4ae78d4d775008569306c26a82d4aef65883b1201c3b2547880615a86f678d8aee4fc9be12bbc56a78d855a4fc9c4d2b1c07209f81a51e9dbe21569c4d1bdc6f639a87a67f69fe27f98e0222f49332bb9d5922fc3b2229cc0a5cf480739a93851e9c3b269586f72b186f67f89fe60ec8dfe6cc9b3615a898e25f9e36a6e87a629888051e9c3b278d856a2b186f62539e4a7f89fe63538dfe31f815a94b9dc61e9909e4798d751e9ecae1a69fb91bdc3b25478ac615a898e25f898a253972a1bd88a67a89e967528d4e31e82361e990fa78847a775285a278d87a629897d9229c55a52a823616888a67c9a1ae7a448a71689e362298a625b4480720196f9229c5a208d87a778d946a170880651b46f75ca9ad654789fa78d856a05682761bd9ae27a88d963539e2242a8c1a26ba6791bdd72a6b5951e78d856a05680561569b866e29b828288c8a3659f267a48c1a42989ae449883622988be99e9e9242b911a16581ba17390aa7938932362a50e45787aa1e983161bd8af1365e89a4914ac703583b215a9e3652b8ac68468d967f69e4a7f89fe67f788c60158c7e3a491ce476912640e9c767f5808a9f082229ca80e64f0809e5079d59365e11a035972a5679ea27a79e9a3538c6a32988c6a2d91ca86d91ba7a493c25079d4a16889b2365559f0358056156a0b683082662318c76a2da72a47693c240e9e6a52a941f14381952b1de3615a815a2b19e4a7f89fe67f7805631f81ae09d9d5a027941e56791d9507cca63a4a57e22788c26989fe92b1de3615a815a547972a2b19e9e5079d4a3e7a4fe7a54ac715a9e36156a0c231d8ca62b19d7a08d85a23e7a0a218990d2474a8b688a889e939a0d53e7c8c23e74ac731d855a01582769f080820229dfe82888c2a2d91ce4248ac687c52471719245698e4e67f554af15a94ae39a9e360569a627f69fe27f98e0206c971a02289527f55a630ec856a52b9a5739a996354793855f6dd4a16896d35ad96d25be5793099823675c56d3170880552bde3605694ae02897927929fe601596d15e4d4ae0ec951e507911d5cae0d21569ea55b4d41e756962ba2a90b2567d03a06ba226088a91a77150ab32b857a173a8ce42a9e4d53cccae780a8cd447c4524479d7a4daa0d208da1aea2a511f1569ea67529e92165823686b4c1b78d94f28349e921658ea242d8d4a447852630685ce3e69e4d53cc55a7a994eb3538ea152bc3b24f08bae78d959e52b9e4a53c9d5952bd51e53a9e967a99d4a79e805a52b559f0568276030959d4f0d3c2788559f17189aa8998209547ce2e385a0d152bc09e08d94ad53ad4ea52a54f37f89fba08c809e0158352038902e40d9092421acae100866a0ed9fb21d99fd153ac09e0158236156a06683494af1688467119862552add5a1569d79507c27606b53c37ba855a7c944674349032a29400347291ce86d9126119800220d53bb32c84f6811508313da56d0ecdfee83690828338e260ec8e6e4e1c8165be43b38369fee0ec922745b8a3d471cc9e731516f4fcaba1420d066a5083b12f3c90a2f34aef))))) (q (q (q (ReplayFast.packedGroup 6 0x34ba5827f585aa372ac3a3744dbb0189e0116aca6a5f585a933ee63214c42cb5b2956e0bf82ca771406320582427798132018860b36e8dc636b8312a82406309082167f881324b48f863b186ba7f78e6e6108cfa59e9c8a1a9aaaa86c860a737807a7f580627564cfb04c82424b498421ae8f863b08ec63af9de698c853235692ba8b88cfa96e90c69608dd91aecf863b18cb234982274ae9c89018dc1a052822601842430859fe20ec81321ae8ece3e18f064799ea60908e1e7f79a9a13ca66a3e39fba7ba8e2a2f986e685d9fb1479cf063e18ece0ec82161ae9fe2abb87c62f9a1767ec8e2a4799fde38797463cb9fb9479eb1a13c9fba1b99ee938ad5de5b78fe25b542430909ea63878e2a7f79fda32c9a9a9cfa2324794f0708586ba7f896fa3e38bea35c96e93b3c3b204c82161ae9e363c1abfe78d9fe24779ea63b3a2313c1cf8604c83b278d8d5a08586ba6cc9fe26cd9de65be949a3878e2a7f79fda32cab1a9aca12650a890a3c188e677784fd479c4f21694ecf32c8db33879fdd362dfde1fcc4be7ee46f71b99fb11aec81608583b204c8f86a45acda5ba9de63698db236f8312ae7a46e3709fe254f9841182c5e2175825b7ba84c2706421709683b20859385096c2163e19de604c8e6e1ae8ec63b0a1d60969c8a182a35a973abc2295ab1e5b486f61a9aaaa01e967a36297da47996e91bdc2168d69b5d182cf861ae825a7798ebe04c8eaa731860a0858e6e4ae8db61fc425b1aea98e7798f861ae8ebe04c8eaa7318ec23b1821639b92d25a8825a69fa5ceac786f6356a2e296ea64e376c2fe5ba96c28ef94c536ac56a09f85051bdc53209f82761bd97924fe88c25b9425b39b825a33ecdb639b87f333ea28a29b425b7798f863af8eaa731aa0a4aea28a36a9e3614c8a6e021a62a09646bb0858f863a2813235e8ddab368dc236f8f8e2f986ba4779b72af09c151aedde604c8dda36c8da63e18dbe0c4ab9e3e38be6370acda0858e8a35e88161ae9a7e70546bb39b89faa0996f65ba96c25bf96f21ae96ee9c4915a33c87f20afa3be321812e2dba9a5376c3b2205a915085c1329ac83b277982163e18dda3aa8ece7819de9376c2169ac81327799b6a37683120cb5b6b0ec9e066da5ea75d297463f6973d781c2169ac8f860ec9de604c8dc27318eaa8d6a915779c41e1099e35085c1320ec82167799e0677d9e4e78d5e073e19de63aa82169ac81320ec8d2e781a9ae2fa9e4e78d841e20592d25be8dd229a8e3d793cf863aaa6b232c8426356ac3a4ae5e070859e030ec9deb20596fa5bd8fde5c05de708583b220586135be96f63f896fd085c21604c8cb21849de677a9df73e18ec632ca51a8cc853200792b977ae35a04c9e364b492b9779ce528d68cb23e183b2a458da6b368dbe4fb967a4b296f65bf96ea5bbab9e28096c21d2a05d184c2168d68f863a2813235e8d2669f8612b368dbe3e38be6705d6e65bf96ea5bc884e5bb4613349a35a7054217085861247781320858cb288c9d9314c9d673e38bea06b5cff3b1aaa9722e9ee78d52bb1098d5aa82460b4ae9262182926d090d6baac496bd085c81604c8e526dc8d267058da636f9c2251b821678d853213e8086090815258942179ac84268ce821609084fa15a9c6305680725895c17a4583b14e1da664e15b9b174a8a16e5ccb288c461318496f9610d84278d5b5f6d79679096c1a68af808699381a6054857d092c24a0965b735a8967a182946d6dac8165265b5f6d7849e12d9e9d6d7de221339f21471c41e4715afb21398996b6ccb23308f6d54ed9f254e95fd38fce2e38fa0b56a6cc968715a6738b8e36830553b54ea9d133ecb6a33e5a63741822e75b5a5f1078eb21a95a57301a5f568ece520a559633cba185085e53a08557db74384b672d457f5f69d5615f9d4d5f6c586ab157936f18586702424b099824a742572b32c8c9634f42435e49c460909bc55c6c8c279a56d33568cca9e9553f9609fd6257a9ea7374a7301ea96516aca6a7f69a3a2549a5d04cc13229c9fe20ec9fe637f938504cc13216a8e623498f863b1a2f916ac81616a83b2b36a91516ac81616a8a725ba8e6239a9fe204c96d2737953e25788f67f556d316a8e62a53813116ac81629c81323988d2a13c9eea13e9c1a1269fe67f8a1a67f583b237f85aa737895e5ba45ab0eca82e7d285aa3e5a91551ce99e4f14aef02180962694a738a28a722bb5247745859672d511b059924529cc132a5081320ec911a547947229c971a86483b25479692b0184de5074a732058a71567e24a6ae4a7329c8e6a2998a5651c8cd65678f863b08e8a476559f04c953f32583b291a8fbea45553b531834e50754c777f9c862579df551cc81651c8d2a0ec951e5be547320583b254794725be54ab3ef949951cce6a29c8a563358f863e38e8a2f991db5ba96e65bb89625bc4a732058a7204c83b244694724768d22531951e47394aa0929cfe13798ad53adf2e7c68a9a76a51db04ca1a6) (ReplayFast.packedGroup 6 0x15a9fe27ee9cde7f5895e6b08f86466ab6e85d86f66644137012856a14c8df67798062089849a0928e6e3988d5a439807a17581be96a8c9e08a8a5a29183128b88f6e96e8b6204da81e35d951e0948db508ac56a12681be96a8c9e398853239b85d63568df60189de69bf822a54787a68b8927606193a51e9e29696e87a508adfe27379d5a7f5895e08a94fd06fce6214c8e6e1758df6018935629181be4e3951e08b9d767588f2e0fe9a25547dd0e7449c6ea038c6a8d3538f54295123f6acda54541bf7f89fba7f79d5a31a8f2e0299512a3181be682535715a80629bf911e4d59a624e3822e0619d7675893fb3cb99f54e3dd0e71ba80e634535753f9512489e9d23cba0c2a129d0d447dfe27ee9fde73799627f550e70928efd36dd50a36ac3f651047a714c8e623568e6e7798a6eae28db5092c226012856a13e8d2a37d8062126824a394a28a11e8a6e7379d126ee9d1626b924635394f1092c56a13e9dea092a28a439813253f404b759804a39b827e3bf404b01287a6358e28aa0b47a701280861e9a28a06c47a70898d263408086779803a054815e15f87a617c8dae43147a7a608d62431404b75982260128daa39b404b7599e36b00815a77982263408d168a28032489a77e39a827678d815a12687a6447804a7565227356a64e31885d23e18d9e98f404b02881b2012962a7f950c73e1ab9eb0f4eff14282253adc5020894e3f65c8c85229c8a608c9d591e9c7a67064963230a92e77c484f0f894b1169e2064be42270899f3221385a68339fee12da0da3899e01169c226169413f04f80bb02c80b9213dfee83685a639b92267fb85a683384b68368c6a39b8df671590662138222af08a62869a0ae9489c15213c5a67fb9066715a0da28f8e6e0219fee833a0da213a602760484f3ad8592253898a729a0ad169dfee83684a3159855a747a94e7ab422701884a2169822636c9a39089c84e16984a2089484f169884e128896236c951d258eb0e6d786bb38f97d67f845a73bfa98e1698efe12880623988d7a43145a73bf84a21ae896115fc57e16949632588eff3bf935601884a28ca8e6236f8d7a62c98a23e1acda4668e8a54f989e629abc26be534b15a9c6278d4eff213934a3bf93563949c223698cb27798f86ae7a33661053571288816b1f534b1288efe3708dd93bfc84e39a890a4fe84a2376e35ab1f484f1289356376884e4e38db263580624d28efea1b83f656d538f4e38db36998db27f8484f1289356376884e35e80628d690c73e18ec23b18e6e61e96de629abc24318a560b3989a627a8be6285e077f89c1a7f79fd6776cc6a2309c17016a729213d35639b8dda35e84a23e18e8a776abc28d68a62295989ab1f98b262798a2466884e6294ddb4d584a20188e623769a3b62b98d60f8a7725db551f128938f635806262b9c164e35357128951e68e82277818cb220582254d2dde63e18eaa3b18ebe7228d5a4d592b9089d34a3e18ec60895e072b19e0320598ad68ec4a25479a3a1aec8164d286b968ed51e258cd2233584a239a9dda2988a56205989a62798a23e18ec23a28962629551f1289a3a6d78ac632ca8012b1d51e2b19fe16d7eb1a4e35a3b7769b5e3259e0268e84a239a8a6691a88163efac7d780e94e6d75ddb128881654f8061447c56a37d8e6a09d911d6d7c4a2205856a78d815a77980624d2ac7e9aca2aa8968d3e6d794c22998e6a174a78d362c4b612ba06135dde027714ac737f9fe5128c4a27ba8ac67c884e27c04ac72b184a2a509dd92b1c4a27ba8ac66fd44a335d84a236284b612ba062a509e79362c4a23629e49780c3967374d8ba508d8977adfe27069fda737824e256a28a53f4d7735d9c1a12e9fb935dc4b235d5ddb7ba9e221319f0173fcbaaaa244a3128849e7ee4dbb36e9c6e08c9bb94d5d42a4d55c4373f8f85705c7d29065b7312ea06527acd5e37aa2326d489e9496c44210f8c2a4965b6b0d793196d9cbaa9715b5f0fe98a96b0d9fa67b8fda67d4db736daa096a6d5125458fda54257db3e18ec6a7b579362b98aa3f798b55ccc98287d48872daa77689c88855b7d67a54fd8aa0fe94c14fecfbe9aca4694e1c0ca88551eb8daa8090cfcbb20cf51e7325a1c9382d4560fb95a1376cdda3824f076b09b65382e0c237fa0c5376ce0a387a0d127accc627a44a7129aa1a7c044a737684a647a9e79376dbe21289c2d090c242376a0621289e9d3b3cece82788c67104ecf22d88ba7124e2b19a9e6e19b9d9519ac66a1a69dd9376e81609044db1369e9e6f884ea79e44db13684d21359c491d1ecb61d19601136e0621369c2d36ec22a0919bc5085c48a1218c26003844504cc13282d82167444957121848a008a96116aca869ee42cb2c0aafd090df2278884d67c04217255a0a104ceb86256895274140630859fe20ec82420188dba3be81327f78e1e3e18ec63b09732a1b82c904ccdba01882420859fe20ec9de604c8cb23e18ebe3b18ec23aa9e4ea6b9e367228bea)) (q (ReplayFast.packedGroup 6 0x37c8c4a30a8f863678f8e2e78ba22f983caa66ac3d0f2c4ee3b886caa99a59e125889a0f29319291c64639b804a0f39d922d6841206a8cca36b84ee06f8dba49d8a4536bc1aa191934a1434b5b0f3804a172853278d808637183121088dae33290c506ac04a0f381aa3328dc28da848906ac04a0f385e21918e6e33281aa14c85ca5b4a8ee1238a5636e802e291d2ba6a641ab1918e6e01283ce3328b5a17296d21238a4629581a92d6c04a0f385e21918e6e3328e5209f8b5a12380ca78d8f86367a3060f19b692d6de363ad83ce0129e360218b59394de36021804a0f38cca394848e0089625394ce523adcc9e3e14e530f380860128b5b108844a2d69cc5191c3ce191804a13c8d3f78d8d1b8628569191c3ce394804a178864614c856a17293ba3568c9647a828a36e8eb66a7464701283ce3948cca1088d3e3708da6708a8e2a5191ea00380ce88b9e368cc8c9697a86462a39a5e346972934fc3ce394804a34f85ca5b4a8e2a198ba63e34d3fa539e352d6ceba3e143cf0128e6239a83ce14c856a13c8c963b48b5a299804a15a84f232f8c965f68d3d2d6c04a14c856a13ca56e3c28dba2d64f0b13c890a358c07aaa14b5b5f69a990f3cf0a39a9d6629882762998a56056804a3988b5a32f8d623498d9e3e38b9e2e88be60f3aa668898f2e125889a0f243cf05685c20f38f2f8899ba1358ce6239a9d66298804a358aa66a384d630128e6239aa6b232f9d662998d3e2d68f2e8918d613cbc04a3988e6a7598a62b114ed395b8ed2108a2aaadb85c2a5143cb0cd83ca0d787124b54eb754295163e18eaa3ad4f0b0128e6278d8eff13ca94d3adcfda5444ea38da8fad39eccbea3880ce4e14d7733291ea88c4d6b332a1ba9954d638e093191aec6ba8194d3313aa065346ebda4c64c7b710949920dc4d6819474f88b8c850d2cfc652642270039af5012c816012a0da7fb8a3e012834a833a0da7fb8e267cc8226126874e34caba206f94020889eee760474f3bf834b012a0da7fb8a3e012a0da7fb834a38ca0be381a0de089874e3418d2634caba206fa82e356a64e2929b9a377434b0129fee089874e349a0da6888a3e34b8d266769fee7cca0da126834a4199d8213e9c56ae881be6d48276837a0be1658d4e28394f11d3c04a8369fee28f804a7fba0da089849a3468df63818e32837a0be32c8bae82b8d3213e9c5685a889e20d9d821d3aba120dc05a31e9e6a40b912635c883534cc04a4194d1b7fb9f32836834a7609066107808613e8c967158d1a4f5aba206fa6326d4a0de3c2a59e16582da9e0990d346e0da7fb834a760aba206f85036d4827639a434b12680a6164855a7ab84fa715a07214d82367e4862643490167a4845e83786ea99385d2825404b205804a7c99eea346804a7c99eea38b822634c8d6235d9f023e1850235a81be9b7812276a834a57f4d773588d320129f2639b827e3ad81be35a4d33012822634c8d63089804a7c984fe3588d6b7ba8d4b14d9ee134cc4fa4f04d1b1599cb5069d38e069496f1ed948d210c84285e46bb0d39dfd06fc15a8634133962880d012c81601281be15a86ba04ca99a3d846f7a1b88a504cc04a06f86ba14c9de608981322b18db23568cb23468f2d04ce28a01281be1ae822614299f215a85327798d0634ba1a604c941e29a89ae4f58f863b092baa829a16352896e7f58ea282946bb15a82263e38bea2f9a5821ae84fa36c9a2e48999f11aec0625268f8e2e9856a3e18c9e14c9de61bd8ac636c86ba3568cb21d38d3250a8e7a3f085d26cfa51635a8dba5424d6b3f883fa54446f715a806214c9de608985d6142949a3e38bea2f9a58267c9a2e68893d63e1a25aa7486f60f894c65ff808e1b2a4421fd8d691bdd3d63e38be642f8bea3e182be0b3953a654981eae78d5a52a41bf779822606f8d761bd8ac636c84fa3418d1a78d8d5a50a8c564ae46f735d804a018822668886f604888a53cbd42a315aa0935dc1be08984fe1428d1aa66a631229c3f657f47a7229ab2d1bdc04a175c13601841bf01280623679d6606f827209f86ba08a9a2106fc2261429d66012949a3e38be62fa8f86ab38d9e896a6b206f8d9e3e38beaa0b8be63e1824b85d878106fdde60189e3606f8ac6356942a39e8fc2174a64d06fda2267c81be09d822b0f883f65ffa68e57f41bfa8b8c0a82d855a7a6413768883fa543404b7798062089849a37d804a14c856a04d9a7e06f8f1e349aa9a3988a622958d5a869831208a8122044827a96a8c9e8b88f6e2c1824a54785668309d7a634a0a1092d31a35d83c61b2a0e508ac2227819b5208a41bf04d804a15a8df6018822612681be13e8e6e298827a9bf911e547ac0615981924fea0c106fc22606f850908ac22a4738566064a0c275ea0a21649ca508add0e7449bba7769d0506fc136012955e012856a089813669f822237d849a869829639481be08a8566092917a834422b491a1ae08a424b08a91ce1599e92834422b6ee9e9274541bf) (ReplayFast.packedGroup 5 0x171990e167a0960ec89aa1f685d50b2d3ca4f493d613ca0ce8378ca613b9c561269fee10885a208d8fa26438626328847643491be39ca27504cc06208a8136012a0da0b29fee1599d1e056a94a30a81310b2dfee0b28cca17885ca35d9fc29939c5646e83ce2ae94c10b2e0da7fba0de38182ca62b81961859d8212885fe159a0ce6439d1e139a82e7158b7a45b9a0626ca0bd0b2e0da7fb84a2398422b018906506acc96069ce7aa514137ae8806320581a601280622b18db204d84f21b24137012806234f8ac5018c1a6018804a68881aa08a82ca3be813613c86f504dc1aa0b28efa012813614c91ea3ef41370b281aa012813647aa59504dc1a601882ca06a9a2204d804a0d284126c0a22e17544130128062069813668881aa08a82ca02186460d2d8ae3f2834a643874e0308272104434b1fe85d50b2c22a069804a68b8f863678f8e2fa8be696099f285d82ca13c9226a0b87810b2c22a0698f8606a8f8e2e8804a30086a614c91ea0d294aaadb85c20b246a7327a94908ac1aa0698062688804a08aa5963a89972175c3e25ff422b15a9e3606a81a6018804a367a18a7779a220d294aaadb85c2333849603083e20f197fd06ac1a60189a2204d949a0f897fe08a80620698136688949a3e1a99a3b09a1665482ce0128d9e06a85d68a2a30686c94c667c45d70f897fe1a9822baaf88a506ac3e25ff93d61089e360fd822a57f85c60309322aaf848504dc04a06a853215a8136201881617548072b18db213c91e9104e8e218c413701881a601281aa14c88062b1813506ac81606a804a10484f236c85d5104c412012a18a78d41372058135201ccca172a2311d3c80669145d706985d506ac04a1048cca06a822612341ab1d3804a06a84111d3c04a1048cca06988be6c0848e0038d7678d874e31e48bf104804a1729e3602181a61918db21b2ddf652b464701285ca78d81a64f59c4201285ca06984225268f86ad99c8918cc8be7f79fba13a9c19104c8160698ac617543cf17891ea0a28a565b443cb1eb863106ac5de20341a7205804a0f3864639b81aa0f28dc20698a621b2841229184ee3a14a4706a864639b81a6a2585691b2c04a0f3853278d80860f28dbe0c48da6332842243141a70f383ca370864639b804a069841238f41a70f383ca37081aa1918e6e0128cca0189e3614c84ee0219cc2321a22e12580221e981a67ae8db50f2ca461918e6e01283ce29596d214cabc22989e3602181aa2d68cca))) (q (ReplayFast.packedGroup 1 0x18e70a54c404b012806283681367fb8132172a64e28f4133205806208a804a04c84f2833a0de8368d4e04d8e6231a9fee3899a220b29d82) (ReplayFast.packedGroup 0 0x4dd14a3f88fda58f413324c8fde3f89541))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,1705716888382521411653671),(2,8949217221441565),(12,53552781),(13,53560973),(18,131132),(24,4584399457722089488),(26,22292118931989),(38,15146926027397),(42,13213634720287),(46,8670640303837831),(55,11548249968366105),(59,9293627408785417),(60,8495335842613384),(67,3465179635650949662),(76,4584399457722090000),(77,4584399458795831832),(79,1163753641890677153403524),(80,13766483845257),(81,4439367835581750919),(90,1177902294594044955536528),(93,2995319750692459020),(95,8951010106334816),(96,7826077124484267),(99,10878116216861),(101,22995357327),(105,2217814681018647007399),(106,2217814469082947341989),(107,53551245),(109,6415535634980488),(111,22994559117),(117,13449172703538735),(125,1007758479850705944130191),(127,3500961729890296964),(131,7258857692533897),(133,12530342776485),(134,605636406856062699580430),(135,3826243865622907422),(137,37821063),(144,15965241767977),(146,8742589048638106),(150,5849965724196905),(171,6414434241162886),(174,12252775786643),(176,3464334109466227224),(184,3843905110712587398),(187,33476143769),(188,8988604112669841),(191,28501422229),(194,32400841370),(196,105667),(203,9024753373896354),(204,7332600406949521),(206,16929599869575),(207,595927024402684864226995332),(213,31998188233),(214,2272955696431133692548),(215,40183944),(218,4494183296958804628),(220,33460399240),(221,24203315865),(224,21380013195),(227,2226532450392323469969),(233,15146920528537),(235,1182775522678407211540),(238,4581789212952246288),(241,21381065870),(242,16449909118631),(244,25543126158),(245,2208356487242832491670),(249,9908497692697),(259,10280715587439108),(262,21035421296149),(268,7444458922175127054),(271,24203315844),(272,30648914085),(273,30645766788),(274,15692244011652),(275,30648912516),(278,6802973879461918),(279,10347922430381574),(280,10351840516657191),(281,529431662614259995773956),(282,20217633197577),(284,1125715986002742680035972),(286,14044580821517),(287,4403548629337726596),(288,8777842679696004),(289,12530342776454),(290,15829952975015),(291,15828877659782),(292,15829951401606),(293,15829952974470),(297,11429480527913),(298,12674084645129765),(310,15964965992489),(320,9023783637950093),(325,10492584982748682),(326,7444458926604590623),(329,31452649098),(332,87180),(334,31183161448),(341,4584115650308922908),(346,84108),(351,11704628443183),(355,10351223251427879),(361,13214578389009),(362,8777843493670038),(363,4474618165323905048),(364,10351841726713381),(366,28479629388),(373,8457464676663837),(376,32122162831),(377,17693038444175),(378,25547327118),(379,31993716387),(381,1145039635637045798192270),(382,2236405611060827610786),(386,9024342813662882),(388,17074692882972),(389,16518488334385),(395,4584115650305515036),(396,31174195241),(397,10774465702553106),(398,14661586334353),(402,47526547),(405,80961316230728760966940503341610134),(407,16654588274322),(410,6272996782402085),(413,32795871285),(414,12254117392437),(416,32792193077),(417,6133853018201734),(428,20081801185813),(429,13080899693188),(430,10184993813001),(438,32662440084),(446,10911423485731878),(447,8950049102921247),(448,3970004593401469572),(449,5588620181264952870),(450,2282522399502236216994),(451,2051487105161052909223),(453,4582072756907572776),(454,2272956331818945424521),(455,7473132550012997),(458,4602201932090400406),(460,4474338760936452153),(465,2290861374406069086761),(477,97443),(481,34272269471),(488,55673428),(489,19094599697),(495,3700037106596127366),(496,6767929783795751),(497,66945719),(499,66945711),(500,66945695),(507,3501244098625221252),(508,7223610724903),(511,66970332),(516,33330098216),(524,12003169403155476),(525,7435812098597),(526,3330936772472681533958),(527,11406619798702596),(528,4476031122216950469),(530,60140233),(531,4329024683728189968),(532,2310107476485237277),(533,28642194053),(535,8458431308800589),(536,7438223057164420),(537,15695473642116),(538,15696547383940),(539,15696548432516),(542,3700104586686115856),(545,1201782019976424447106184),(547,3736100264967216262),(550,15833181032070),(552,158742090460163964025488837654),(554,15146524973722),(555,8248428375661739),(563,28642744986),(564,850138490570293909512),(565,16383072351374),(566,4584114684210496016),(568,4439755275991616150),(569,600791126498393804704948886),(570,8460287827070629),(582,15970888681608),(584,8777498014880409),(585,6838846670838916),(592,32408182473),(594,1040861216133072539951748),(597,12530343563431),(600,2165675696575500297),(602,5984763572326273548),(603,3483511103927368720),(605,2264094093824456214664),(615,27971127436),(618,24472538767),(621,11759150178276422),(622,2996110820124686),(623,11759150178274318),(624,4584397540019192404),(625,4494292637438005913),(627,2272956331818946997391),(629,2355804233216162607748),(630,14592735259277),(631,32131618447),(632,32130567823),(633,16383207118022),(634,8953355317632171),(635,16383207119502),(636,17551302418065),(637,16383071587470),(668,5922472849383561),(679,11970670340647492),(680,11969020535539732),(681,11970670340647444),(682,13272491570268180),(683,11970670339852308),(688,7789308166874244),(690,4788929347997221),(691,7755433906367141),(692,55929497),(693,16796599290004),(694,16797136160916),(696,98975),(697,25803420191),(698,55623764),(699,15145852553861),(700,7588219999861902358),(720,33341648985),(723,7755225462302373),(725,28628558469),(734,16383072362129),(735,4476743352096318),(737,66968735),(738,16589230792337),(740,5984022775290934796),(741,34288008375),(742,7444245549811274778),(747,31327619725),(755,16455282543241),(764,7444245411029359130),(765,969860914154058030605),(771,12393708111573072),(772,12674635349135400),(773,10773365787747858),(774,14308162429457),(775,13690644608068105),(776,6767858239449104),(781,28501690008),(785,28636426899),(788,4348802641728185489),(800,22276404709925),(801,50412688),(813,8953906156130998),(820,8142874722520726),(828,213845),(829,4511584128113225),(830,30648915109),(831,4367979984651125922),(836,27835835019),(838,32122949284),(844,7435812098569),(848,17074703667368),(849,4476028846138249758),(850,5992765333725734),(855,53304491),(856,7048441747546249),(857,16588961583812),(858,16447353737383),(866,15950984532519),(868,17480965242513),(869,1050398291187872923983498),(870,4582918419585229423),(871,131227),(872,8458019004269137),(874,6765864154315280),(883,8989158966648482),(884,4602202692574348450),(885,8986128461160098),(886,8953905331372584),(889,16731107859630),(890,17487022103726),(891,31182098473),(898,4329025237782938136),(906,6274108105978421),(912,6633810031202572848),(913,2310319754713010736),(914,6633810030397266473),(919,17143558675145),(928,2273100658525699920039),(931,4348943173466542737),(932,6489096433257451560),(933,9997660194092052),(934,14685433269103124),(940,4494221511301360290),(947,8176261616931388),(957,17625670346393),(959,31316593293),(961,14519709497369),(962,8212343525023881),(963,8742248285556901),(968,159987345389664694688725371972),(973,32793749564),(974,23397530905108),(975,1118157804029904973844),(976,8458432407454289),(977,57771679),(983,4494078983618767496),(988,208757),(989,11761420202710089),(990,8212343652946566),(994,67236565),(998,15956893000229),(999,2003297341852884489),(1001,1894365150268104719),(1002,13449243307596862),(1007,34426711278),(1011,34290130110),(1020,67239583),(1021,17556946911897),(1028,174397363760381440808979460),(1030,13766481484425),(1031,16798201504936),(1032,32936921749),(1033,4331669437093847689),(1036,203529),(1038,207625),(1040,12528190827145),(1041,199439),(1044,207631),(1045,217873),(1046,204565),(1048,17614231337009),(1051,221981),(1052,211743),(1054,2309826000707673631),(1056,16034633162377),(1057,204577),(1058,207649),(1060,201509),(1064,524607676662008246438916),(1066,2021525599668948495),(1070,201515),(1071,17074698102813),(1072,217903),(1074,221999),(1078,1792600491682034947205),(1079,201523),(1080,11980184309381),(1082,6767930584920633),(1083,4620463519929287833),(1084,2870760691398346570766),(1085,8777498014091400),(1086,22989052553),(1087,526670751980211677705),(1088,203577),(1089,204601),(1093,199487),(1094,11773486375055),(1096,13288527649822),(1097,201541),(1098,1912937800243756732548),(1099,207685),(1100,1894190602793263113),(1101,17139791915668),(1102,5931248489339068464),(1103,105089),(1105,213837),(1107,217933),(1108,189261),(1109,211791),(1111,1178142210354561658458756),(1112,217935),(1113,3897948306243662481),(1117,1996074744839839223940),(1121,7444104811786046486),(1122,147315368538553383839426681022998),(1123,2021521470997143561),(1124,7732335187937758230),(1125,63281859),(1126,66970325),(1127,208745),(1132,220001),(1133,33476156105),(1136,215929),(1137,8636833684348581),(1140,203625),(1142,1959073029287767494684),(1143,130753),(1144,4584399464164552801),(1145,8460704581505189),(1147,3465180458405622288),(1148,1173420042735280538865814),(1149,6274102737269301),(1150,2292093699007471135),(1151,17555860571295),(1152,1743736115787415566973964),(1153,28367743155),(1154,217969),(1155,3843903803834835594),(1156,7507624618439313),(1157,2273154701721228365991),(1158,603204246493442935081223322),(1162,6038629745811559436),(1163,15973968859784),(1165,6838365632402564),(1166,33480354509),(1167,4439367835577029255),(1168,307639654923383807198138902),(1174,12392904609957),(1175,55936671),(1179,51207214),(1185,99871),(1186,1118157802722487996950),(1189,917802228369371332678788),(1190,33461973640),(1191,4638196294064085128),(1192,66971317),(1193,27833745041),(1194,65111672),(1195,17075108172456),(1199,4402419562538360844),(1200,51216927),(1201,30648912533),(1203,31320001173),(1207,15146924716692),(1214,25809723488),(1222,50412696),(1223,2198898610675049374340),(1224,2300445528026483864209),(1225,26745981390345),(1226,8385307077533743),(1233,3826312857559310479),(1236,605636461780104487132713),(1238,4293277227992243724),(1240,9059870647367872),(1241,4293277228008235567),(1242,8385307077534255),(1243,8177095811617433),(1244,27953996297),(1245,7613657560721541),(1247,13833189533829),(1250,14687013817068052),(1252,32252174448),(1253,15145446751898),(1255,31182112809),(1259,8456771172868662),(1261,1912938048735532360324),(1274,5851894027407911),(1275,34288797329),(1276,28096404105),(1277,8389851422707792),(1280,37558921),(1281,1182631125189779562544),(1282,27835835015),(1283,14251949630057),(1284,14589760940061),(1289,117461),(1290,4367733418487251569),(1293,11566118412328),(1297,14039212109837),(1299,28491950096),(1305,22590070824),(1308,17488084304001),(1309,2292093906378340425),(1310,5984762472143557661),(1318,17488096100481),(1330,4581790868255571496),(1338,4402420800562690086),(1340,1035021001272032513545),(1345,9024343474786969),(1350,583804440609583474438838793),(1354,2272956331814239162006),(1362,11565283687960),(1369,3826349694823768708),(1382,23529861774),(1383,28356671537),(1385,33327493240),(1390,984109663875323186975876),(1392,15965644993169),(1393,11978435248174),(1397,605580976870022623292969),(1399,32260022326),(1400,8738251657244184),(1401,9997661133616148),(1411,28507678796),(1413,4330643718895084056),(1414,24333591173),(1415,16589230005905),(1416,16587612308639),(1422,1182631054339324796969),(1424,34290130095),(1427,24200687668),(1430,22027464753),(1436,6344753079937064),(1442,15970888659601),(1451,66970271),(1462,3529349403374287360567),(1464,17479206497820),(1468,55617564),(1474,15958105428521),(1477,53312690),(1478,2436864160667457556996),(1479,27955369608),(1483,14252498304657),(1484,7825389260190861),(1485,28361698446),(1486,5774367854187017),(1500,8741766838717096),(1508,8953348998890024),(1512,17625670345417),(1527,1182883607762180018735),(1539,16593391555241),(1543,16996433733777),(1547,1995748864086720455825),(1551,17555864247454),(1553,1163827537165161588667027),(1554,7825389799158925),(1561,17487425035950),(1565,8953905197154856),(1567,4330504908779606580),(1569,2183160955518882333),(1573,49894559),(1592,63810231),(1593,2272956119880549608073),(1609,4330715593155318318),(1610,34287992462),(1614,9058976347293836),(1621,8953898757849652),(1633,8953347378049588),(1640,7611458537465989),(1644,3681352831417227303),(1646,8385307064950831),(1647,14523743890992),(1658,14321487273631),(1679,32005528234),(1680,27417975433),(1685,1163698193149439382459524),(1686,3699788614818142854),(1690,3665026476184084),(1694,4476025953465713181),(1695,17624585294481),(1696,28391767314958),(1697,17144227410085),(1698,50425496),(1699,4331843912636899470),(1702,8953898748412432),(1706,6132958847327260),(1708,4619121350418694185),(1712,8953900371608140),(1715,33081648821),(1717,114340),(1718,17625669029592),(1719,12530342776463),(1721,114368),(1722,2310106995448637972),(1723,23380213668425),(1727,2292092596138572814),(1729,98999),(1733,55399466),(1734,125139),(1736,5299825891608910887),(1737,1182882868545022357039),(1738,2051486117795280740390),(1739,8454709719612956),(1742,4439155490506180656),(1743,8460704180427947),(1748,62740111),(1753,27971106444),(1754,25811298440),(1755,15284770775181),(1756,7429767319049),(1765,8953355324185771),(1767,16383609987633),(1769,27829026457),(1776,5005819829559822),(1778,11702210941977),(1779,19899906073),(1780,19899930649),(1781,15965241806889),(1783,14317183640199),(1785,8777499089408708),(1787,67226309),(1788,8494304110138001),(1790,2310318100881632815),(1804,27702433451),(1806,41756302),(1815,65383105),(1817,34290131663),(1818,13766353039497),(1821,22279761463817),(1829,44648588),(1830,2183901962205182025),(1831,14595554095751),(1832,31181576296),(1833,3699591022661129),(1840,16452050296461),(1842,1035019169691819068944),(1843,8495816870547109),(1855,27971127451),(1868,1182883608859946290238),(1876,8742593091709108),(1879,6131276118674681941),(1882,23376050819604),(1889,17487022115502),(1895,22962928652814),(1897,34423033552),(1900,8597241712372266),(1901,12393641540890701),(1904,24203053705),(1908,2032932169073637794436),(1909,4494115958587740834),(1922,2021525393510518287),(1923,23380216818196),(1925,29584888986),(1930,14521590422153),(1932,87204),(1934,8742248285587529),(1935,62496963),(1940,26349701168),(1946,4758337853920645636),(1948,1182883326286264049166),(1949,20217631886863),(1951,6414433838246543),(1952,10351221367918095),(1953,5777665313490953),(1954,6839055653622437),(1955,33484825289),(1956,20218437193225),(1964,33468270233),(1973,9018486457137713),(1999,55390856),(2005,10351840919839271),(2008,32805062804),(2010,15147331840165),(2013,29046958245),(2022,27961907280),(2032,15828877396617),(2035,25817070644),(2044,53577357),(2059,12674429056479793),(2060,14252497773196),(2062,16797136153241),(2067,3897948924718953110),(2069,29031211655),(2075,4294759441364491396),(2077,605636407630738981682190),(2078,6732263973013640),(2080,41759374),(2107,2365677463422323479202),(2110,28335694349),(2111,17556947698329),(2112,2365369909050779934793),(2116,16654588274325),(2117,7826077127879309),(2118,16386428559932),(2119,8777497073758865),(2120,49888918),(2121,8742592823282888),(2122,24206461151824),(2123,25543124622),(2124,32400841412),(2125,16589229743775),(2126,27836912270),(2127,16383070510219),(2128,11686650724760081),(2129,4476031113879694472),(2130,13833189533841),(2131,8425243860378778),(2132,9059459271852223),(2133,16862759955090),(2134,16524806543015),(2135,16383071298190),(2136,66974391),(2137,7826077119231115),(2138,4476030912020434056),(2139,17143959761079),(2140,6767926818665001),(2143,8742249091680456),(2144,8742592824857288),(2146,32122949261),(2147,22183746186),(2148,51728549),(2149,603213589625130023880574106),(2150,17143954770068),(2151,28506688165),(2152,9059458332065983),(2153,27432946341),(2154,32931145381),(2156,26488164517),(2157,199463),(2159,31457629834),(2160,24203315853),(2162,8460704588861608),(2164,8456771293439527),(2166,65372862),(2167,28635902600),(2168,13353362459780),(2169,12709261494210576),(2170,8670639898856598),(2171,3842321375841801),(2172,10281059184822788),(2174,12389946041485),(2175,12393570708109),(2176,17144231334569),(2178,33191962760),(2179,8742592823282856),(2180,17131724417160),(2182,2787442124183280833038),(2183,7826077113458829),(2184,22989052548),(2185,27419548298),(2189,5316783586016496644),(2190,28642218644),(2191,17625670871253),(2192,66928281),(2193,24607800977),(2194,55337485),(2195,8777776389260450),(2196,8775229330510472),(2197,12246578130471),(2199,8986886527348377),(2200,66974401),(2201,93855),(2202,261619953289292855430646852),(2203,1876493624525727752),(2207,50685611),(2208,65378997),(2209,33468279455),(2210,131277),(2211,211839),(2212,605636407631978352910398),(2214,21380014731),(2215,33468265108),(2217,33460399252),(2219,48065183),(2220,25549433514),(2221,14252364870289),(2222,13449243306257967),(2224,32805067465),(2225,16797136956052),(2226,16796599294612),(2227,14252096437905),(2228,27824829073),(2229,28104794253),(2230,14595949406861),(2232,8777913827689634),(2233,215863),(2234,34288806559),(2235,14252499099281),(2236,65383060),(2238,31320002725),(2239,17625670315673),(2240,65397429),(2242,15146913442949),(2243,14252499091089),(2244,12393710260369481),(2245,32797190804),(2246,1135576492943257451977882),(2247,1182882868063986015758),(2248,66928278),(2249,50675353),(2251,67218101),(2254,8989020060222626),(2255,7444104398663094806),(2256,2310108438557649437),(2257,8775229331048584),(2258,14038137640073),(2259,1108825958293239254543),(2261,7083486392946823),(2262,123585),(2263,3500503712831706249),(2264,8706509853786270),(2265,27017948305),(2266,67239607),(2267,8987300189542559),(2268,58031282),(2269,48053902),(2270,6837817086647940),(2271,125141),(2272,33468265096),(2273,14592720024116),(2274,125133),(2275,196399),(2278,65397453),(2279,49888921),(2280,33483513040),(2281,66974367),(2282,67233997),(2283,9024343216869080),(2284,34425137303),(2285,66970287),(2286,23380884744733),(2287,14594338744853),(2288,15695473642133),(2289,19364385929),(2290,8953355324478158),(2291,1182775521852833964088),(2292,26749511816),(2293,14321084347025),(2294,32792172597),(2295,1108825956367881740297),(2297,16588411839118),(2298,10736186664427529),(2299,34290919640),(2301,27019522705),(2302,44385928),(2303,315037542049191405510224072342),(2304,5984586550283639308),(2306,6777925768231022121),(2307,2226676954399494451844),(2308,34425131189),(2309,17625670838937),(2311,6415121824115752),(2312,4584112345327911453),(2313,13833995626641),(2314,215881),(2315,125083),(2316,3396511017660884226608),(2317,6777925769841634857),(2318,16589229740697),(2319,12392366938244),(2320,6838846670840452),(2321,14689502887193108),(2323,8458431329009263),(2324,2273154701721233337481),(2325,7613663596814917),(2326,8777703231672977),(2328,8777841881485974),(2329,1995749427243638925457),(2330,8742729321386152),(2332,13215379550748),(2333,3898336713567707784),(2334,45956753),(2335,1792258112626897789572),(2336,15970754441873),(2337,28628559496),(2338,4602273061310914210),(2339,25543128217),(2340,8738939655471645),(2341,11759150178277958),(2342,16040144767620),(2343,24199113355),(2344,2310106995455191572),(2345,3609647630862553145),(2346,51734693),(2347,27425315460),(2348,4600369248871464598),(2350,16448428265094),(2351,3970781748956334225),(2352,17143548957337),(2353,4348764152375090314),(2354,16383207119558),(2355,3826102565608661581),(2357,32931145365),(2359,41757838),(2360,6836922120737924),(2361,16863704746637),(2362,4510276845343252),(2363,11761421947805261),(2365,174925),(2366,17138985554577),(2367,27432131210),(2368,27417975428),(2369,16588827087505),(2370,8493684685880977),(2372,7508385767961233),(2374,16035841395341),(2375,7085618310226570),(2378,16178659564228),(2379,20036262538),(2380,1043666891110413513750),(2383,5137909820337460236),(2384,24203315849),(2385,7050432593597062),(2386,16589230019214),(2387,14038138165892),(2388,15695473642125),(2390,3717134510257938052),(2391,3771846210603000457),(2392,3898476965178192529),(2393,2217796243169519673480),(2394,7259957204163209),(2395,16034633436815),(2396,29032788616),(2397,4473139872877788189),(2398,64828040),(2400,28507736741),(2401,34426711215),(2402,16106311734922),(2404,40183817),(2405,34426712814),(2406,66974446),(2407,22722979985),(2408,13238136257932841),(2409,65397461),(2410,17625670345385),(2411,52769415),(2415,27567687820),(2416,16864778488461),(2418,14595962014349),(2420,2254834446429674904232),(2421,27017947281),(2422,27022144148),(2423,8460704180426383),(2424,11689678545656332),(2425,14866129954951),(2426,8988677405264034),(2427,29039080072),(2428,16383207118025),(2430,8706511870202504),(2431,6777925769841634869),(2432,19364911748),(2433,586208347920316431466054810),(2436,30659676804),(2437,2093475991198667276),(2439,1163827537165161588665478),(2440,14320815146638),(2441,16036109831813),(2443,12390752086045),(2444,30648912525),(2446,4439367835569164935),(2448,67207855),(2449,9638992945679),(2450,1178013191444372999213766),(2451,32123737741),(2452,520199608483262426000398),(2453,32122949258),(2454,2300626340513438048906),(2455,65372855),(2456,3500820990655270020),(2457,6886012573490379823),(2459,6415535634976902),(2460,7444986762792312911),(2461,67226293),(2463,15285304770195),(2464,27025822361),(2465,8495405637407368),(2466,17479206497888),(2467,21381067406),(2468,1182775522677467684920),(2469,1117688337233120350749),(2470,8171105100526128),(2471,33467740819),(2473,8455127417544800),(2474,6414433836384310),(2475,27022144150),(2476,67228389),(2477,1007656318752479142023302),(2478,2310108438557119005),(2479,8213862748890262),(2480,11970669802986004),(2481,14321480180360),(2482,15696548432533),(2485,1173551972241622196271),(2486,32930613892),(2487,64309909),(2488,8742591614003380),(2489,127701),(2490,16588423123601),(2491,66933919),(2493,8742244922525337),(2497,6837815473677444),(2499,4584111933416063000),(2500,11759150178277902),(2501,11759152459979278),(2502,8460701361315983),(2503,2300590312476094567558),(2505,6505733887642307588),(2506,529875304121149771747844),(2508,67213941),(2509,4329025233484004381),(2512,14388849352333),(2513,49888915),(2514,63281857),(2515,17075375286452),(2516,20438893087),(2517,14321487258247),(2518,15969947823752),(2519,49888910),(2520,50685087),(2521,51199120),(2522,3847806284220272228885),(2523,71531252252367396711527904982933124),(2526,16513910192665),(2527,3500750621911618697),(2529,15147331820165),(2530,8742248554809544),(2532,979405834208519798723204),(2533,8493823476189841),(2535,4403268670215762066),(2536,4403268670215775896),(2538,17624593439433),(2540,8460704186473646),(2541,20438859293),(2543,4473986776815134750),(2544,14041762306692),(2545,8775230137141384),(2546,3735817413582200452),(2547,12393708110518857),(2548,12393710260367437),(2549,4600510672747176580),(2550,12393708110520397),(2551,4602343773653261986),(2552,67226325),(2553,2787497856710645404174),(2554,14592727393421),(2556,28501420683),(2557,4492423457056567953),(2558,17475993402465),(2559,189281),(2561,32930615461),(2564,9353914751496),(2566,2183901962205174328),(2568,28494080651),(2570,29852275866),(2571,27425327757),(2573,1021953249555268367619208),(2574,521705705897824184357129317941),(2576,27971130508),(2577,4403020722129113112),(2579,12393708111568457),(2580,31328406153),(2581,15283963401370),(2582,8735636013989405),(2583,65383108),(2584,2217904012901363059849),(2586,8775843361131652),(2588,7259960295104138),(2589,32275021486),(2590,34426712735),(2591,25813924904),(2592,5921852599843869),(2594,16797136160921),(2595,156425),(2596,9059870506851502),(2598,15285306889375),(2599,34141699103),(2600,34426712766),(2601,4757809466641222660),(2602,20218434833935),(2603,7261128526208650),(2605,6489096157701104168),(2606,7259959083209865),(2607,3876132708717076),(2609,1108825958292836601350),(2610,16447352950406),(2612,6766965544996893),(2613,13217534860317),(2614,34422972009),(2615,7472856573456980),(2616,16035036089990),(2618,12530342776457),(2620,15829951401609),(2621,31320526473),(2623,13769706619464),(2625,17480558378013),(2626,16036109831814),(2627,50409503),(2628,3259152567065300738127),(2629,17488083485212),(2631,26222869601),(2633,16448426692230),(2634,9058976331537544),(2637,9330737541040644),(2638,30645766793),(2639,17694254546624),(2640,61164169),(2642,30645766797),(2643,31316855437),(2644,11980184308365),(2647,4474338759325807144),(2650,4582425082473299098),(2651,6990995647979850756),(2652,6766964729204745),(2653,16039071025805),(2654,4584397127699979823),(2655,5569595503295512),(2656,8953898756276782),(2657,14179607584389),(2660,7259960828305030),(2661,16860340898436),(2662,67236533),(2663,8953899163648609),(2666,17140997254809),(2668,65372853),(2669,2290824721524350484),(2670,7826077127376555),(2671,6416017343713413),(2672,41759247),(2673,1922034155528182583324),(2674,127681),(2675,15969947824776),(2676,13487828138040),(2677,98991),(2678,17143954774724),(2679,31320002213),(2680,3897947000169374865),(2681,28239565983),(2682,32930613901),(2683,34407010469),(2684,6363594053298200624),(2685,17075106320552),(2687,3753410425473802888),(2689,21381064334),(2691,14595962014357),(2692,7754676517020300),(2693,45956758),(2696,14868013200017),(2698,17138171857049),(2700,8598475693652016),(2701,33065617046),(2702,17621761216677),(2703,534643409198532269978646),(2704,6977933679333511),(2706,28635646617),(2707,28360124552),(2708,29031207047),(2709,34281429643),(2711,8600952557066282),(2712,45956761),(2713,53549703),(2714,11759356201950751),(2715,17138171851414),(2716,60143781),(2717,48053775),(2719,28501420679),(2721,7048441742037636),(2724,3284190124229028880),(2725,41753663),(2727,2310319202811289102),(2728,16933634019990),(2731,3735817411837107844),(2732,28240091802),(2733,12393708110519885),(2734,8177645701632135),(2735,17133874262673),(2736,1173364647401579100835974),(2739,16864779537037),(2742,10184993829401),(2743,29175148210),(2745,7048441475699334),(2746,6415520168946189),(2748,8670639898833543),(2749,18820143633),(2750,32792176748),(2751,4006810749039628455),(2752,6132957785692806),(2753,15969940753553),(2754,4417793067936160312),(2757,17074704208552),(2759,17620693782725),(2760,6132957785691273),(2761,26223131744),(2762,17074029177012),(2764,17074703650979),(2765,1173364702432691474763926),(2766,27425315465),(2767,5779596979229192),(2768,2051487103507484191878),(2769,16455154094728),(2770,4186954117532690568),(2771,16451776092296),(2772,30645766805),(2773,4186954599251923601),(2774,32805857988),(2775,11566103941145),(2776,66970295),(2782,10066998415078414),(2783,11694763786934796),(2784,16106311734925),(2787,14316640475275),(2789,17552106155673),(2790,112757),(2791,8636282440346274),(2792,34404368444),(2793,13835337804948),(2794,3500503713100407434),(2796,29043274376),(2797,2347211893991695531673),(2798,14863981678613),(2799,1018956456831687860072518200),(2800,17624593437329),(2804,2051559162479399996548),(2808,5215341765757500),(2809,16588959982220),(2810,14596633102989),(2811,24333586565),(2812,24337789573),(2814,20574184069),(2817,71736),(2818,34426712751),(2819,6871830661184541),(2821,14588969297037),(2822,3947871805906959),(2823,16588827079313),(2824,3645993771343593550),(2826,15829951401615),(2827,14044568524831),(2828,11557767495193),(2829,27025814161),(2831,34407008900),(2834,27425319565),(2835,8953906156915894),(2836,7826077935573133),(2837,22722978325),(2838,16589228957329),(2839,1182775028789914136631),(2840,109237),(2841,58025130),(2842,14595956746893),(2843,4638654321203183785),(2844,6363594053566636080),(2845,17624595012241),(2846,6777925769438981673),(2848,4474338621886853684),(2849,2226585613083045338250),(2850,1857037853862400692358),(2851,27955371141),(2853,24203315861),(2856,32935873173),(2857,14592735267477),(2859,10281334062729737),(2861,6767791535354425),(2863,7191381600944721),(2868,7826077127875204),(2870,66970317),(2872,131189)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33526,get4 s33526 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33526 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9a1811e041804607e894695251672dc9166a988d91491e8bea369a6946ee3f66a64fa33e8944d465cf027a350c7867aca21b44fa35398dc253b4f3b6518dc26654a3f28e8a3d376cf4e9144d9b8c48a32338ac71314c31e8a68c064aea9aa4914a9f9ff90c526de3261cc45ef003802617b487b37ea00d1e1cc066b79736abf477f0e6839e72447331cc83ce0fd83fa1df913a1cc8a9e1e294391dfc7d21cc8fa20fea2661e195e21ed83861df87322a78c062f4943a516943e37087361e8a82a357878a21e94569d2900606b9446747487b37d887a46ea6911e1c7b6876473326d87323f48ff11ccc3f62a7a2663148dda1cc8d9a26d96025748dc23bb95f61fa878607b83d264aa12e2c18b2636f972e57f95ee2f993a51e1c9b63148d9a89995d2376960237095f61e1a2ea57f478731495f20e18d9a89995d2376960237095f63bb8a9e1cc89b63018bd24e38a1657aa6922d78e8a2f9a82a9e8a2c270c8785376e3a626d4d9b3148a9e4dd4c531f489b70fd8c523768f3a4a3a5a657d8b362a795ca36696063f48bd230291960ca95be57c8d8e8e695ee24ba8be57a8a6634897a22da8e8a3af8aa645c915626d88729924f3b0fd8dda0ca8c525818a9e572a2665748dda57c93ba3bc8bd2363879a6fe97de3ea95ee492924e33c91c23ce96022d28dc297f93c257d4f3b3ffa5a6366a3aa3ce95f54eed19656f53770fd95c94dcc78a44e4ec3348abc1314e35a376432b2958ec22c9832a3144ec307ba29a9314ddb0fd8dd939cca529f14ddb2b891962b895fe4dd96062a78bd256f8d824ee8dda574a2ba49492560e1916246c8e728c48b322d295ea5808be646d8ec257ba79e4dcaa054f0ce8aa1153bb2b89a894e9eb0a9e7538f28c8cda8f353873f799f94dcc1ba07ba71657c4e738c48e712a7caba2b88a9e4dc83f64a3d6023f69605447cd9249d4a9f2b891960fd93722b896025818a9eb1895f52a7cae256fa2ae574911e2b892924a383862f483ce2a795ee6fea50a57c4a9f1e68eea2d28bea0c28f9257c8e8a36397de3ea95ea492924e33c91c22a7a43620aa6ea56b53738c0911d4d5c5fe886511f2b891962b8937244793724d58abb1fa8ab94d5e2ae2b8900e8cb93554dccae28e993720fd937757f8fde58153738e9a6e68a18ae24d5c3f6376cbd257f95be574960657d81d63bc8d821e68b3637652d73f98f85465e47a0f3511f3f48ff25264ddb495a29246c8a3239c4b873b79f6286486dd2aecb862aea6ed36dc9fe36d4b5b37d8b592fdcdda61d41ab13c81a91d1c49a1d1422f08b8bf5431cfe290c4fd746592d53e7cffe431468f3f7aa9d19ac68e19a4ed71398f9d3a4cc6a3a44e473f58e451fdc7f6447485b3b588594a5c7a25fd4d6b1728d6929cc4ee29c4f472b4aa4917dcc5e58845ef4a582f517ac5ea17d447317b847105ac33605a494b3d189494d2cb0e86553233ffa0ed093c24e54652d7215a40d4aec32699652477ac9321489ca9261144c3130a7290d6c0760d650ef3ff90ed47acc068db438f588838d473c4b68d351bf11493e946ece8a8df487b285961621e89fa28599ea512517b1e6935145be38e9f9514b2d2935144ecfd2012511f0cda4b12e6cb9a2fc892ab08485b2169f6143ac326a8d50e73f79805431cd2290450676838fda6824b8b2ff8b8ab168a5658781f22c28ba60a3ac8eb344e739f48e71405d90e6459906aa799013f2e85a6144fc70c7a04d044c112a6f4fc328699e53ebd10640d4fa33e883f60ff94853e8d5760fe945d3dbd6ee6e996a13d8cf626cb96613d8c3e29cd4e7357b8e7257a4f2f872a5953c8ddca7ff8a9a8074ed3181861a61a4ecf2cda8dd3adc1228fe4ea310a84261e14e8793385b939eca862d8952939cc3fa3039442285a30e57c4e532858d865014e3fa5f83fe0fd946136ac3e255b43cf0f38daa51b4dc70f8a575370ceee8d04dbb309a6e136dc82e2ce88763c84db30b99375234cbde06495e635ca53d061c82e2ce8186234a14208c9a824504daf0b3a9b5369cef253b4d9b0afa2f28ef4d778808d2e408a9cd34fda5a267473343a8731333c34285c873a669457362c80aa5d640df338913a03742c30b0960114fc53e15c4c7b31ea6466f04c7b097823a0949bad2f5ddce0d19c292e3cc2a9e24b5b9138d992b1c166171a8712aedb529d749732e3a5e29158971211c8468d148d32f588d1095d37270782566ed4a4785ca95d150e97a644453f291854214f9d3515cdfa273485727904a477b3854e72a4a3f28a94fd1a9cece1a94a0b02dab4124ce77a5cf46471c7864622fd9e23f699dd229c4ee0a048072828a2e68047fb09ca5691d3c07a0a546f77de9dba2a69f8d169c6fe5fe43cf0f385a51b2d986660998a3f799791a9e0b271188c282646476b0882e270871d155c822209a621128cd821554477a859319104c15a8d243cf0ff92f90ecd42a4f5434b5679b310b2dc867418a9a746422b021a50104ce70e58c406304c8061) (ReplayFast.packedGroup 6 0x53541f7497830a48494d653f81f6566436b2f9809a2a1a2f246d82de25294fd0c2ea624d7411f0fe801a3e587320c789b6047a36649c401b0fe801900fcc423138de278f401b3e587320c789b60069ba68b4911e49c811e93789b61cca2d20e192722338be62d9831e8c2a76d006c7320c789b62f483120c2801a00f93aa4e6a706283a84e820935e46881ba10c430b0c4830a0e18f9626d87323018bd2047a5a6a0a9212544892a53e95023baa84e5f791a253591563dd95990c2c3863e589b61cc8c060c29ba68b494d6447927253e950e3688d8204793ca53b88cea0aa37639e8a7e277900e842430b3e587320c789b62f483123d0830a006803e4ea939a4f3a706a13a0822d6a672468430b0c28be61cc8b662a189b63d083123e5831e16ea85e8bc851202482de25281fe53e950e05a836916ecb662a183120c78c0640392129f894fa5438a7a544ab3684045130c2873221583120e189b68bc86560b7a47e53e950e0dad3ca53b430b3e589b61cc811e4ea93b24f3a9c21a342131cc89b6459811e3f7a2d20c483620afa39e1e4a08206eaa62314aabe0e18212a83830a16e999a67f99d23a1990665298a67678ef236390f21cb845645a86fa432862a16f85121e0430b1cca39e1e4aabe314aa628209ade06ea2d226d830a0da884636387daa2f8a0e21d89be62747db0da99ca6268c0a1f6a711211d94667399e6628882e1cb84567c1436b64098fa26e98fd0c2d99666398f2a6d9991084e2d20c48362aaf8c52a98a0826b783862dc8fd23018bea0808a628ea8ebe36c934a7699225080e44e37a990e577979211585fe7bd411f1cc830a04782128b48201084c9b6544a2663e842031cca3f626d87322f4a0828e7a266a9881ba1e493764fa8f3a6bf9942370998d047c30a26d87322f483860849ba68b4911e535944e5398b360da811e89994ee3bc879a07e950e293892107eca3e360a291047c8822fa8a4284e88aa08081fa2a4804604788450dac2ce1cca2d20e189b653ea4ea53f8bea22aa26653b93ca5438ffe84ca3aab289ac9084c30a1cc82120daaa6226d950251394d6363896653f8a026fe9e72a9d94ed259c9b654094d6363944e53982ce1cc8bd22fa896653b8ef21e693d23ea950e4928ffe91149672dca376465816a4d18dea6b1436b08483120e187322dc830a26d831e301aabe314a0828e7aa620d881261e181ba1e493760af836a1a3896622195de6439bfa67c49671a38b361cc831eaaf8b72314878604989b63018bd22978c2236389663bc8faa492925233c90c22a8882a2468d224d598ad259cbea57789666234c232fa87320c7aabe2dc8c521e1812626d8c0661a9016259cffe1c1aa3a6ac436b640999662884560da8ffe6c48706221ca663d747073488bea2978e5e85388850dad902681a44e45ba2b9084c30a26d87322f4836a9fcaa7e1c194faa98950253582125f7a37636947070c2836a0af87322dc89b60c78bd2aaf8c52820a39ea98878606e87924dd870693a896663f99e66c99991259c7063b38bd2259a31e2fa994666598a23bc84563088ffea8e842e78b4db391fa7ea024abe5308cf42913a291259cbea64098ea61a90162838ffe298aa3a10b9ec11c1d8fa673998e6268d8e3bc92b90dac31226d87322f48362513950253994fa0b3a84e4698cf27838e8aa9894d60da8da65f743632dc831eaafa0828e7a46660b83621d9801609ca43d0c2c9b61cc831e4f5a2ae19287066e9a2d2447951230894ee25994fa0c282e62dfe7ca937430b2208b6e2d2a2ae8b494ee6e994d61e6864a0e1831eae994c24d4950e293830a4dfa7ca45da79295249671cca2d226d9ba6535879a0e18bd24f2950e0c294fe287882e84a8b7e469914611e89651c1c732192a2ae4f589b60c783121c18b6e8fd951253b95024e994d636c81fd4e9ceea2d2879a3639bfa3ea94fe493a38a4708e8a90da6ae53047070c48732192a2ae0e189b62f493a64fa87063ba82e691f950253e97de53547071cc864a8ab89b62f493ea3ba870650193fa5f7a84e63f91a2820892e4558f754fec3124fe540763e99ce6729bfa66347072f489b68ab93ea3ba87322fa870650197dea1394d663c91aa470a59e9689869501c31219293fb0c795028a6aba91c1ceea0c4864a0e194fa63e99ce663a08260b879a363a59e06e9e163eaa4a6626892a493845681da2e61c153eb6699a0a6779b2664453d726d87320c78bd24599276308a3028a1864a2cd950e53b8ef24f294fa4f495026e994d6360879a8a48a3e84ea7ca0b9a2a54f4cb361a38d7e28581baaa5a2914f2c9b61cc8bd28c491a2455a28e5b6a2ba5409ba653553c348495154ddc9b689993754eee2d254549c754189c696a49bf26f87db45a90ca4d5436b1f683694e9ea621cc4e7b2dc831e301a3763c087da311820207e87260118e7a0ba99a1195cc060e18be248e934a2dc831e1f686554ddd90666685ba6fe99fd4aecfaa49490c24d549472dc8d22)) (q (ReplayFast.packedGroup 6 0x528949e2ff8bea0d5a13a9aba5ae4db9866761820a0588b12342a605044ec7a487a28e8aea9d6523403fa6c801a00f81123f4880a1eea42200683e2084cfe2084411300fa9b20f8801a04491de6174113044864a5869b061e88b360068bd20f5812296788020afa3fa1ee912261893425f98eee10c981a96b8046181830a344971e46b983a27e8a5e4828d86390982910cdc9a93a8e8a8e298290f5c112192961a6c187a22cd801a2f483d610c8eee477933e4d09776b1e873e33792328f3938e46c89fa606830a94795b910cd1de5f943d700682134779861044c01a0fd91de56a403fa6c801a00f8fda3f79a7900fc3e2a6c9b061e88b360068bd2044a9d6586864a0f58ef210c803e4cb93325e6879a084976e048a59e0af844a604a5ae0118d125c7983227e8d8e8a4444b4cc932e93a97de608912a60c42135e68ef21cf8456126979a0848b6e8d98b1e17f9b29084cd46350a3ce7c389faa3aa9fd00fcb3658684323bc821200f8eb64bc403f5868f962cd844a048a59e20082be1e4803e1448d828a489fa2858a320a4971eaab804696b9809144cb36144978696b8046344971e5e389fa14acd7e8a445132cd8a3293aa2925e28d7e44a978d00fc02e310831200f8a52ab0444b3e587165d392f6360a2922858a2a28c97665d893b65d742133bc8f962cdac7a1cf8cde48792224e3a3ce8a38cf227e8a1628aa2ba084803e5e3978a4ed978510ccef2616933a4cd979e360879a8a48a1628a8a3260d98264ed98150f5d61a2cd95de4c197e24c2977e3ba8d820f5975604888021e4a29227e8a160a4aaae5f443d74c29306337860e3948d9a5f497ceaaba13a55941131e8a9b26c18b3630d801a0fd8f6256995e2a75801a0fd95864a08bd255f8d821e693528a4957a2858a2a28c811204795925638d125028bea011836b2a49dd10d8d4b23f794b90c2e312303981a2858d1260e421310a841e75742033d88fe256941ff5608dc256141fb5eb8dc25f341f72208d12a0d417700683f650c411f00683f60f89595006c3fa047801a26d873207e831289081f5047c3fa00689b61cca2424ee873226d801a04781fe05d8fd26879a0e46ea28a678988667e41ff8909a3505dc01a1cc89b605d83fa07ec31e8c893b905dc3fa0c4873205d801a0c789b68c881f74f893c105dc7328908176047801a26d9a36687995a370a26666a41770fe89b600681761cc81f63a891fd07dc31e4f993e25458386192a29a436a47d05dc16a890873105ac3fa04789b6403949a0069a321cc95164eea082a989a0e37a8b5a285a10a09d9d420e78049047c3fa00689b61cc811e0e1a85e8bc925e8e980920b793e291f9515047c7322dc801a0c789b68e993e64f895164ee9a1e820a266a98a7f6aaf878666a9916656836262d82ce115816a67881f6047416b62d995a06e9a0e283811e05a89ba67e416b298ac9610b9e25047d91668c8dea2d6860e7bd401b1cc89b63e5801a3f6811e0fe8fd23e29a9aa6793da484411f0fe801a3e587320c789b604781fa1cc831ea8587323e589b6006811e07f81f65138f9e53982ce49d9272465816a2538b6e3f4831e53581763a28ebe08095026f98946005886d080cb369b091724558a02363a4ee937417753594ee253a3ae96a848a06b94c206485fe05d41ff1cc89b63e5801a047831e8d988d905ac01a3e587320c789b605a81fb8d99a9905ac01a3f48f9626d873205a8d2207da7aa53f41f70e18c06a988126909a11e2218b0a1c1416b0068fde3e589b61cc88da820a266a98a2d2aaf9ade080411f1cc89b63e5801a3f68bd205a894e0479a9a22f9a1a191a082a98a2d228781ba15090669c4a8be9da9159047c16a04789b63b38bd28c081f653e944e5398a1e20b82ce2a8917e460914e41b81922e48e9507dc73226d8f96047a30205a82128b4939a4ec830a4de8dae4ea416b26d801a3f68fd205aa28a67d416b3e589b605a94fe4e8821105ad13e006411f0068fde3f68f9626d88da47893ce084401b0fe816a0478a861cc801a2db831e26d8c062f4925e2b48be6212809a07d857a07e894e1449272539a5a65448b4a07f9502aa88a4e90e870a530844aabf94ee47b845610b9e1d07fdbfaaad8a02363a91253b41fb07e851253f41fb3f5a3f649c41f72f9809a2b4925e2db81fe07da3f696982de31194d6544a2c684d8eea47b8e8a5408a029a4416b0fe811e2a187320068b6e0e18f960c789b63018bd210c857a2f9a82a026836a253816a4038512543951228f8d822d28eea07e87920f483d684289ca29d45132f9809a2a18126921894905ac94e2f98f9615e911e2a1831e8bc82de252927205a94ee6fe8b7e540436b3e5911e0da900e14494fe4e89211144c386301a82a3e5a23a8b088ce24e893e9b78dea91385267b69fae14aa02910cc11e1cc801a2db89b62f48ad22f9809a49781f625381fe0b78c468bca4268b194ee544950e5398e8a3bc873628fa69107fc30a0e1831e91f81fe) (ReplayFast.packedGroup 6 0x2c7a365081ec5215a404300783122fa889e4e08042081996e29289369d583b2696819e0da43b380c83b2024abf9081ca1208143b30078bea7748a4a218a0310c4d96a288994e4778207653997a336997e8c997ba47ea9d663b4043477994d00ec01e00885ed00bc50a4b384fd007c3122ff82060ec8856477801e4b89b064a192b21f392620ff927e2d9abb5007c5f60f883b22f9881e208a88a3a28ad217d8bd200688566c191de1f487ca1558206007804200e802e4d0930a4cc870a3ba873651da6924c589fa9bd482317d83e217d801ab0345f721585f6ac9400b1e280091f4c7ca155a35a2b988220c488261f482f2b168d928d693111f4c3b2497a7651f2c2064aa45570ec8be63f48f8d0fbcf2a80743b308183ee0ec941a01893dd0ecc5f60ec85560fb85f61f243ef17d83b24ac92e24b083ee498820602a92e917dc01e2098a8a00e89d61f381a21f4801a49ea9e600693fe17daaf650547d3007803a06888262a2a9e617d8a751f3d2a60c447cb018ab25155cae64c443b30ec87ca21587d215547cb0eca35a1f245f7313803a17d85261ed98951f2c20651c45571f3983d0eccc323108c5e3158c4e50a94163138c563178c4230c942a0ec80624b9420721582067fc8c32007a9b21138569081c85608183122929e3e1f28c4e3108c5e007804215588da8988de1215d3c64b4801aa4747cb1f2a35a4f147cb2088312081ac5a4fb8d928d6a91d0fccb469f3420708189de4a4820649d83f208192d114fc56e7994207207a85e0078c32081a9b21134207277a26229382063138c42378803a149926e215801e00e81a214f8d824e442070c4a76608187ca9d74a7749892e6abd92d9293c9de29385f60634a4f313803a149801e0688531277c9de8c9a765277e766275d3c600692d11f7c7deae89f5e152a0210eccc4e3158c5e3108c320ec463f29990f511fc63e1b487d611faade6a149cb3b192d5226c9de28f484b15885367e09f8e3ca9f6d1f7eba214b85627ea472b6888d7267b47231c88f1243a47231f78f12300889aabc8326aa8884aae58722ad889ca2f98a862e598e2878872a8c6489b2d989ca2a1a25e2758a862d9a25e1c8889a3008f1248fa5ed1c9d7fe0f89a211c8cf160c98b662a18f4629387261c8876678c4a4f6b58cd1290c87a801a012380a01521ec87a3888e0e806487b21ea00928fd3f63868e3284349df3848e3a84149cb2f983268c249bfa45937265549bb15da0210bfc2fe1a049b76f29bd21529bcd25bca862f8819eaf449675969fb9252c56a8889e31251cc9685f49435a4969a5a5947659f493348ea5d11c2d2fe4c0804516fc5be0fa870924ad68228a9691248ca3259f48db07ca559233c37aade48bf4c783122949e3d22ac12ab224693341850919acd0648b466719e866a1a48666763486f5a696923f7968d215d2ee0189421213d62e26d956d211d486018953518ac3de18a480b51f83e254b47079a98e0a0fa87051f6cd2ea9baa2a04ba5829d6479b3889fdd042c10aaae4733040aa511c5c6de0aa86d10c2c30a577470b5929662594917a59a41372bfabb104cd5b258c813204d47070ff94b11becbda9a546570e79cf1191d2ae754413758b963645e95d9045c1160a08296294a98504cc13604c462b0fb973d16fd556553957255b879a45245bb44e8009144c5123718fc9144c5125d0454363680625a5451352083ee599444b64996a50f9d8826248dc25a3418f0f9818d0f5c3d6a2096450f9e7529ed83e655a44333d8893258b43d7552ab5eb0c43630fe94b1063ce3e063965d0c2c60e18894d1084c65e19d420b61f988a6608ce265941ff357a65627d41fba049c1905dca32aef41631599fd9018c3fa00fc7a200f816205d83e2006949252d80623709b0652541770f8816200f801a5249372058801a1e8803e524a26252e81fa402a28a52882ce499926a05da4ea997949e43ba64252589425239bfa52941fb1e8803e006816252482ce89894ba2f494b20d8900299794963bc880a2cd87921ec896e9998d82492a29233c8a2a2a9a732528416307e937205841fb8d6816200f801a0f897be07e8fde898821107ed7be3f797c5058c3e28d6a9ca00f87a20068bd26c1816207f82ce477820a3a78dc292895de5f98a1628c8eea5f481fa50383ad082c01a2f497e22cd985a47798623bc9336a75979e360879a8a489fa2858a3260d981634488820498b6ea0d41ff1e8803ea729b060588b360068bd24c092fe5f097be9ef91de5f181fe5d48122967a7f2a9fa9d6200977a99b8792360808e8a4804628c831a8d981f907fc01a5e98b362f4ac7a1cf8cde487938e8f3a28e07e8a1628aa2ba5ed97b28bb9779058c01a0fd81fe5694113006a62d018d4b63f6816100fe35aa6c803e04491de01841130f8803e044801a058d1de52e411300f801a213803ea6c87a20f88b360068bd252d8eea05d9b065258112522a9d6499926a3e5948e360879a8a489fa2858a2a28c94a6))) (q (q (ReplayFast.packedGroup 6 0x8c9817200f81227cfa59e0afa3fa0dd8342088803a477961a2b4a9b22009b06a7588161e887923f4817696ba0562cc8306a998bea774821a0c396ba5ac96be5ad96aa5b88bca11285290c3cdea0c384a21819fca7f99c2a1e3910a443910240c908a1d880ee1028bca2a7a3110c3d7125cf97465d297262f296e25f7421b37a8a82018830e0c895de6a49a4a69b9a96613a68a21d81c20c582190c8cbda05f86067f983920c899c266b99b639199c50c8c3226149a726938316a8f43230c8a2ba6159a5269d8cda41e43234e292490c3d9325e5993664b98f664699229a28bfa0c592410c1c01e00fa5ae05c803a96782da048a3fa58682960a081b6aaba6de8e28a690bdc6567f94177007803e967817200e82da6c1961a048a3fa0daa1e201186be0c8878105cc6622009b061ec83ae00fc37600f81725a391de0dd8bf6a6c937200e4173a7583768d6803e635968e05c87a261b860605d82f662e830e150830662487c68c998de532a6d50c1c01e0dd817200f968e1e8986e05d82f60c385424d3a35a1b883e60c1961a1e4879691097690c3e35a400a9b200e800a83f8ff63cb430762e98d661b8606150a6d60c142f70dd934e8d698d62db8126b0da3f68d9835e04d98925da82be0bd98ca3448a52a0d42f70de87960c38bda0708d8694ca65223398c22b790763a682f505dc37600f934e5a389fa05d8b6e0498136245971e947417727e83768d698d662e882228498ca24da75605d830747798dd05dc01e2fa83764d38f96002803a1929a5a268403f05c87a28d68376018a3266c18b362f29692591967605d803aa6c85423f88eee2058fee5a6879ea75966e360803e8a48b6e248403f8d68172018a3260dd96466c196762058fee5a6879e4ad817600ea9b21508eee5a48fe20c587a22f28b362fb8a82088a2ba360924e8a48af200f8a1628c88722fa968659f892a947a4bd05dc8168d6817201883766c196761e88bca3f490023fb85426ba8e9e0afa5d6250417300783762b4848600e921205d91de16e9b06907801e0dda35a2b4803a121921205d91de3d18b5616e9c5e2fd8bd21e28be60c188125db97763ba87364e3975e049a366944835e921870205c9762855a9d116ec78a16e417747784860dd968e6c196768d696922b4803a2f98b6621b969a71796962d28736a75966e075924e495817646c967e76da5125a0492b27e8a16a71482362e98c228898d500fc03e24a481f14baa5d0fbe0120fb9fc5191da86ad4448b1229e9e3e69fdd122c48a154856e804448b7b18562796437712688021228376586844630a8c96207896e191ab8227588221fc9f521529fdd1fcc9de15287f27ba49df7d184be7b748237f1882280449d727584ae36284b6158a07d275c9d67ce84e27c449d71588d49191c64614c496f37b827eb01895613884ae72e85667ce495721884be7ba9ef215d9cad218e0127f7857673a48570078d3d209cfba761482312f9ef1207c48a1268802a7587ae085448b200a35a1269e3215a815a9628c2a30e881e34d939e17087ae122481f05684261268b7281587d24e78d3a409a366947835e0bda2251f4c5c212347cfa8c8d8a53a46b77aa9ed21589e61191eb8e96243070f880090bdcb262c1a475002c6620024173198868219d82aa0bd868219886760aa81722c1ab5a0c14323056864505cc01e19884861a086760aa832201186b62b0801e2c78b122f0870205c9c951adc01e121876a87883221ad47cb3d099d66808a1268843cf0f392f91d5ecb662c470b2dc8f690efe75e4e583be848468b2be8b1a3d9466f1c2866e80d868a821466f1c286a219ba0511c2de12778867277b46cb3eb8761199cfae1d546470828281044d5ce044955117dec4aace835d17bc01a4b245571998e2914ec4261079c95121c4261079e31116c3223d2a63a0db43130c499750eccc269ec43135b2801a5ef83e25b2420b00784269984207653801a7f3403b8d68312a72820aa759b0600a820600e420b0498122950820a3508539081c422081848500ec35e00b837678c402b00a80f600e835d0ebc1228fe82050c4e9d60109b061098206496a35aa72831215a9b06255925a056a3261498c2a30e8d366f596710c4c01ea72a9d66c18426081925a357a35a04980f6350820a728815aace85266b58bea25bab29081e59e048803a00ba66e1258c264b14043010a9ca653404301099768d6994d010d94e11696c665e994e010995e4778df61b2ac3664f8eee4e08bfa0c582069448a5e2fa90be8e18bda0c48f910dae9d699b43130498b6e3a2918a3358646b1583ad081d94e010995eb0d81260818be60c4835e4b1ac6a15a43132f98baa30a8c2e0d7a7f2844a3729628781081c04265781263e482063238c9aa7342070079382653804265791de0818f929d39c9e3b88e7e0c4878278ca1e2110808e967431365a8d720c4801286f43130078a8e30f997e37d9382559a1e265b9c323778d7e6ea8bc1081cb6e7dd8206) (ReplayFast.packedGroup 6 0x3689ad26bc85626b84da3368855215b9b4d368db861569b31214d656600929621497a90ebc3ae6b34d9b366a0091d1c746b204d933688da63649bd9369c55a1589be1368dc266fa85527134d9b15b9e55364c56e7064d8b74a85627394d530069679145cd520538515355c1520308045352c0a288d9e91351c5421e04d03340922d33ed6fe6898cfa9244d3f6a99aa22f04d0b6d19b4a2f048e739688e5270c9c26844bcb32c8bc9341cb4a3c98f2aa7ca7d11c2cf021c24c5f317a11533fd99e00696cd1d5d50a006946d1d1c6621d1875533eda2600696fd318c01a1754c5f2f9ac69315cb66a22a3c28b14c4fa1aa16d311ca226754c430a09a8d30fea6230de47a0f34ad70c39641285c01a2b5485f37d885e28599e52e1d7fa5fc8a165ff49d75f2965637098010fac9d60fa8361120c07a1204b1334995c10b7c2de0114a430498b7207dca5207d444b112a3ed284e4aa269468f3258cf905ac00e05a8fba91e868e6d48d5e0f48b12a79468f9bb800d05acff200340df3568525005d372653400f2fa8f8e2b8841e2e18016023837e4038c360038096021a0323f4803a1a3816a1f295fa68a99d66808d7e28498aa18680dd284c436002994d1a3c37e2e1803a003809628f808680c8fd22848a425bd97025bb96e684a868e46881ba455a28e5b6a3765b34c372dc8aa5284cc365c88a125c34c3728c8a165c1400f2e18096005800e1078a5e2154b870df900e8a0a6da8e24a435bc816a6844a3fa17900d226ca422268e2628f499b24ea85516aca4e16a49772faaa72111437f298837e25d819a0a34977298841e0df8976250874e0f1a19273f40b370e828e0a4a4de02c8a891d3ca620a3819a1d34977021807a0a2474f70eac850dfcbea0df874e00581ee07a8a62107a192111a52a3098c963998e6e2e185291d3ca6210781de2a281d21d380450dfc1d20778a62107837e0118096215437f298899a3998c960df8016113437f298899a3998d0207481de1078c0610d80462a4837ea15893a25d8f91266c1ee07a8a622669b5214c940230dacda37c4c37340ab452e1cfba37c499b07481de3558c0699f841e0118a8a02589992d0cc7223084c12b5c3e25fb484f67b8727b0b97ed0d8c362568884e57f43f712e9ee90d8cdaa255403b0d887260fd803a59843f72b887250d8c7260d88726255816a00e4363255816a0fd836256847275be87265be816a25546bb01c80821ae9c4d255da222558ad61ed9a212b5c80268849d76888957613803b00e8431202cbba2ec8156887a3c60d747f31f39a225be83e21bd47cf1bd803b00e862a202473b2b583091bdc6f61ce984e5ff836300e83611cec01a8c99a211bdd6fa8c996610e0c38201145bf7c59c3e822a08e87ba091153ea321bd8536af8a0a1151ccbe3c345138198f2a83043d70f5854e80443d714b85627e7430b1e882cb30d82ca15785627499d3a2a69c8d0b2cf2215d92bd085c3ee085854a3cda69a7ee42177d69f463ca9f5104ccae26c1a9d6085a1920808132950a942a4e8c9e0b286be2e187a220087661f389d63c887f215342cb04ca93a3278f86401a42e950a9b2a508202a7582ca00f95a610c861a3378782a5488610b2c132a4e8c9e3e1900690ba542a6ca9420809b06a7582161448782a54ac06255873e0c241330809b06a75821604c808e1118c9637b4203519803e0f541336c1a9d608582ca864835e59383d6a6c8b868d68b42569885a151a95235791de10c820296f8131080c7a28d6820104cc35e04c9bd26f3875235c857666c9cb1151e9d60d782ca593a9b20f59b060858546a538ded151d1de0d78b8621687a22d0a35a0f585466f38132080c0620804547151839e0e69c8271e84ba6ec45470d782025b5956a115873a6f2854672c4203a6ca7fa0808b3616f95a5216d5c60189aa919be6de327a93a0d7454f1529f510b2c662110843eb258c2e005885a1e882ca6c1865d0b2c66210f80121108c2aa01ac96870a1920b2a58a8dc8f910b2c66e76c854a15382c930dea320b2856677fa0a22a6a0d530cd13a8364c2382d9e9a1569fd9303c34e134a93603a4bcb35683052e5c28e11fdb52399401f007847d2e4c01e9f24b7f0078fc52d6c01e7744b570079a552ccc01e3754af3007a6b52b0c01e98145eb00785e911cc01e11c433300783312a9c01e60b47ef00787ed17ec01e17e4a9f007a71d1efc01e1ef4a8b0079a5929dc01e4c84a4f007a2e1277c01e9df4977007ab9d25bc01e9574943007a4e124dc01e8de492b007a7f51c0c01e1c0432f007832d249c01e9f549230079e8921bc01e95848230078cfd204c01e25d47c70079235195c01e77545bb007a9e1150c01e878452b007a441128c01e249444b0078dcd102c01e37443e7007920d0ebc01e3ac4377007a35d0dac01e89342e300782e10c8c01e486430f007a3390c1c01e31840470078045086d612558801a0f8959105dc35281941738069cf215d9fe500fe35a00ec01e)) (q (ReplayFast.packedGroup 6 0x3d3833d1dade323c1848614c88023af87a20a4854e8b0819a36c8f1e8d68216207884a8b286d62be853236c876a5cc484b10e86be0b88ab602fab362ec8781207de321538be22658b4e2ef87811e8c54e2f8848678c8f0614c8086249819a00f898a09d8acea768ada56982e22bf8ebe13c82170858ece212881e144454f20087b61e88f0600f8f0e8e28ece78c85328b6a582153856214b9f962a69dbd3c3cf0600f8f0e3c5d0025694f0f3c1803e1e89e3214c8216a50900610ca38a8b6a58226d8f2235c959255883e25844f0714ca38a06b4ecf3cd856214b9fa53b2e066138a0c13afc13278c4eb72ed8742aa4a6a9202cdca202a6029a34e9b0298e993acc6beb294927249800d2d3cbe22d34eaf3888e3a7f84e9789f9e311adeafa1ad856e1569fe93a1c966137973939cc2de2d98731354c08614aa601273cbfe2734c4700696f1300ca2a3114bf3048a5412f6d9de02a97e92e6c0a2230805a2d080e6181932640a446b028a23611a4b3b20c9cf92abd55a00695f91f4c0261f4a12d115cd521f0801a11542eb5be8fe25bd42df0ba82dd2a8c01a50449734a395f925ac95631896f9095c26a09549379228e85197d7fa28a97ed102cd2eb1b42b34818c02121840a19780260aca61d151c4f215148d391c96fd1d2c74a5d6489762a967a354a8d1115d6ce11596a10c4cd960c4483320c8566157a0d920cdd3e1589d1d1bfce32386a0d21549ecd0fac3ea5ff45d7a7a853105bc16e85943db24d9c390a1cfe217540170a18fde00597010a8c0262a482a2ad042875bd80170f682860058eb10f6cfd23e1435b2e98f810a1c28600690e50a1c3e20a18eb23f48f8a68442870de8eb20f68eae22583e257e896a3a28ec665382ce2349a020a199d620c9d690a1cbfe65382ce22082860c98f028a7a4620d69f3d0a1cbda2a586fe66782860f790761d58cf20498aae20a8e71234c3e23ac896a3b1994e0b38eae225837a281892e1e288d125ac3da0f895fa25a8b3a6758eae2258bda68a8ade0ea819235c8972680a2b632142870ea88ce32181ba0a1497324b8d7e281922a92542870498a525598e72022828525ac3e268a8fd20f695fa3aca2fe6678ef20c586fe2dc8eae2258bda2a0837a2fe83aa2a8917245f9072461914e233887232181ba0648d7225a99d604989722e64aa30f683e257e8eae2258eb23f49a2a8bf999e3bc83162dc8bda2a0837a2fe819235c8eb665382ce75a8aa23a583de675882a417906a1d59186453812621c89728d18bf22949a013adcbda2a5a4128ec8eb60af8aa20f7871e8d987553ade212a5086dd3abc3e23ac8eae005cec60054eaf3f4a3a9225d38667b45ab1218eae3b285aa22583053accdf65264ea336d8dfe89a4e9f1878755366c4eea3c4c230d895f228195ed210cc2236686cf15885527af447b3d48841062c47a062455715586ce36540d38d580d232e9771201c80667b418b51b818a5ba4e9b12fa8c5084c36e0848d953a1c4261478ad539ecb022c8891691a4e470d783cd25dc08625d4d5335498a931acc7231b8c6a83d467b8309ca6828455715586792b2de462b29ee50fddc1a0fd9fb9361cd5a78c4bb750b8bb650c83e25144bb7514801a50b4b0b02b80452a3cd5a398434b04080450ceca862a49f3e0be410b6c6833a0d28a86a148ca22a3a4aa9b7a1921b08d2a36c8b823918e7a15881090cecb0a0d28a869608bb62e8a1920ce8db206f89a12c2c34a2a1a5822628e5d0cecb0a2bd8a5ead5410b0d2a1920258a869608ca21078a8e2a48b0e2bd9b766d88db23619abe262815a011833a0428d2a13c8b826c39b9e8744e7b6d3834a86480962a1a582328841e2a38a922c38af636c8d866ad898a0569b42011833a0428d2a13c8b8266f93ae6d54e5f3619aba6af85626ad4d87361a0fa6cc4d8715785766d3434b0d29b326d38db215d8d866ad434b8928db2361834a1589abd361cd86a0b460f5be860e5a84e53325a631391ea4e6e19b323c19b923818361361cdb23618a5e2ed8ba206f89a5361cb0a2bd891618be942244436f1a087160aa8676365417f0db818d047c03a361862e047817d38fdd960d19be138ad4e253d954254c95266fe95211d5c7563214e0b181950d37cc4eaacf46831b786823654dd7198867687f86810bfc2fe5934dd396b86850efcd5e0ef4dab36a9c2d373dd2e3ca9d39284cd5e2844aff2bf8b0603447cf1f3939134ce0c234c9c4d08cdd4608c9bd9372c072020835d26ec04a26e9cf9371c01a6534d978d6820708196c1316dd6a93d89690dacfe6966a3ee6b68dca0da43af31683ad007cf020074d5712d8fa52d0c05a2d043eb0ea83e908bc59208b4bcb1088d552e0c4262f2442b10a8e7e0c149732e089711f5c16636545eb1f585e918bc62e00e4dc3960a5ca15a4ccf0308291291ca46333a95d36cdb1636c852e1529b4d36cdb3214d9b85267e1922674ccf333960136be1b2870899d36adc361529c05369c7d68ac4da3) (ReplayFast.packedGroup 6 0xfa9421ee803a1ed876605fac0601e848630a852211386d60b8885a18188623c58f2a0fb8dfa809417fa50a64e06f93f21ed803e399889a10c4173200806202f856aae0876e15a80720568da26b5899a06c41173a586d2068803e0bf406302f8062045817e0458062143880202f806215a815a1498c4a30e8c2a05c81fe0458da26b587ba1eb84fe32d849606d80ca239829105cc1fe00f817204580623a5850e3d486d219d964d07fc116018856a143880213f87b21eb8cbe089849505fe07a200411704581730188e969d8411f11f8291045c06202f8802047900205c8202018856a02f8802ae08c3a30a8d923a1811615b85627918df212e848a7868d361c1a92905ccd9250d8e86045856e1589e460d484ba2ed9e1a1c18231047c56a00f8dca252411704584ca7a141177f184d2797406302f880207f806200f817e0a081720a581666d485ce96287b61ee87ae30a8c3a31283560ce8e5aac58f1a2e3836222a81160428a52241844e051ac62047433b07f806220080be05f82821ed81669628c2a0d585ce0ce811634b84450d5c50a37b82010cec356869806205f82964028a6a20082821eb87b600f8f4e3d68f521ce808e0ce9e7e273435720080be018817e0a081669628c3a30a87b6173829607f8a5e2988a4aa618446400a16905fc8021ec81fe20080beae08c2a0218446142844e35680621db87b61ee9002401ac622e3810aa0b803e266835610c811f21686060479b59018c0be06f806105cec060d487a207e4063a7583ca20080be4008fee401817e6e587ce0bd806231e816696287b62e38dd20634063018946a0ee860605c42f72a18be606040632118062536860636082f51e8c3521da815e1e6c55e6ef476b15885766ed41fb07e9bb90f2c1fe200850a37b87b651941ff20080be1c181fe0a083c907fc0be20085c2a5484f207f43cb02f88021ed8766063835e9b783ca325a9de13c901d0f2c80202f817e17087b60639f3e0608bea0f2417f2be8c062c7817d0f2c1fe02f88021c182820f2876a2268e661f3476b07f80be200870631e8282b0185c235783ca3f48c423fe900a6c187b61daa58a30e849603389f629b8e2a96b8eb51dac02200484962238c2629b8e2a1138eb60d7a9ce877a6c91c1c7ae26a41ff02f8802170ab8230e876e1eb849626a81fe2bd8afa089876a0a441ff02f880217087ae26aab8230e84961ed876ea5483ca1cc870607f8b0e2c6876b612a82d07fc0be20083ca17087b61eb89aaae08c3a125a9521cc8706033815a07f80ca0098c2a98c87ba1db849a357a82e06f894e263898a0888a622b38432b05885a181811e6ce8d0a34f8bd644c47070a4889a39987051c3df4e1529fd91a4c5621529dad16bc53278c80869b6868e085441778c8532a52a94e32782150a7c52e704415f70983527f140bf20087b614c9e3202f8c9ea52849aa7a86629b786c23a28db20578cd613ca9423d4835e26d95a6063822210585ae176829e7ed852e7d945db76f852e772429f06382223f4839a0a7954655a8bfa6c18b4a55583163bb8f3248c85da36a86e66ff45db01482d2416903603880ee21f80a26c2919116be06677fa0427c99c4e3078052028a96d105c18e3d4a942327a94a13c849aa7a86629b786c2021900610c8f7e10585ae14d8e0638c9b1e7df9f8ab348a5e25145af7ec9fba7ba9dc643f9c19105c5621529ede7d19dae70090fe7d0415f1a4803e105815e153900610c454f0ab83d6158854a3889f4d0abc2ae38c87990abe0b23899fd9057c4161a4803e1539e3202f8532a7a8802327a94a9b78db209f850a26d815e16b85da2988a4a10c90023fb8eba2dd876a612870e8ff80ca0ab476b6df8e266cd45db14c8db278c80be153869205780864018f7e29a8bfeb34415f09f808605744171a4854e78c80be14c8c9ea52808636c8416ac1812a176815f297a58206c815e0558f7e785acd22c5891d176de3202f8532a7a8c9ea52812a20080865c7829206ca8ae03085da0d5892292e44171a49e3202f8532a7a86c202184861da84160308d45105de3202fa6de14ca9ea327a94a15386921da84ee26da5c200f822212686c216ba0c27e19dfe8109d7a8289c4e10580520a7814e20688c2027901116bc3d64009006569843216b8cda01896091dac53278c8c9ea52850a03e9e3214ca9ea1b080861218d451a4c54e14c9e3202f8c9ea52a6de063a5da14ca5c278ca18e057815606ba9ea1b08db21a4ac662654693401aab229e454f78c80be14c8edea7a433f7f8a0c275e9f2609a8d5502fc53278c80861538f0600f80be06c833e92aa49e1a3a19a0858ae2569433fb18854d031dfe28308e1283440bf3c1803e153853278c8086121892602fa4aa1a3a9da08595a502fc54e2f8848678c8f0614c8086249819a00f80be3afa94203e82162a795a502fcf061e882921538be21219e3214c8086249819a00f8db23af876a569900a44da9da2a786be02f80c6030850a1a48782)))) (q (q (q (ReplayFast.packedGroup 6 0x15a815a7f88002ace81b208a9c4e141808a75ea18a183e0a216fced6834450378c856a7a89fe2126800237d82223458d2a954a0a201bab3a713822a75e8c323938e5a834a0b616888ba0c0c626a239e6908ac56a78c850203ec00203e853208a9e3103edfe2126800237d82226d4a0d203e9f264639c4eace827a15a84fa2e540fb03e89aa89985ad03edb528349fe21268df60888122713918e7c989aa8998fd215380020c08cfa02a80f90c0c1222c4a38226a40fb059854e5fb96560649d12889a59d000c2226e19b8e298913a30ca0b60009ea203e9c4e18385be067854e78c865239386723498d2a33e80aa5fe97ea22e8a0e82897f226489820c08b7a08046730009ea203e9c4e7f884ca153a87e183c00203e9b861834653015a0b637da0c239988c631d84c28629f25183ca6278c829207a8d5ea7940fb29880fa16f940212180b116fc00215a40fb03e80027a89fe2153a87e131896503ec00204880fa121856a2a2940270e85ad000c37e253822216f9c4e000a192828abe6a5385ae830834234c9131000c5be713837e298a0b630c894e088849a7f8860e16b8342000865282888ba44c80ee830902a39384f286da0d27a49f25194c19a193c41e967a1de94786be431460f16f8c322988532af981b6025a4aa399980eb18a49916fc37e16f812216b45bfa50a0c230c80620df841e298a0b644e8dae864899e828819a50088b616b83768f997ea2b9a69e67740030d08a62253822292a8bf236ba0a2af99c4e126913200045af1539319166c4ae1ba9cc915bc07a36684ee3098445153c06230c4103040a0d50cbc7e61dd832d063caba063450f018881510ac3760a4433f3b4990e17f98ad037db520a440033949fde0378002394a0c27f7853606f9f81037ce528309fde14d9f8206f80861138c2a394a0c214d9f82056852615ea9ea92a843e088827609fa47a75d80de35c8e0638ba0c683385d2862806216f83b68e297ed037e4aa8279c4a016809e15e849a119a061000c0861138c2e30a8e5210fa9ea1078002832a0c214d82ae7e0831205685266f7804681886721a8a03e10a9df9000e4aa394808610f822200080de143a0b638e88b61539c4e09c9dc20cf454f12685ae81983528f7450f92a80de021843e1268e52a7a854e14d9f7e254850e7028216258450f021844e31982727709d5616b91ce7b840df82885367de4003021844e3198c2a92a8e5210fa9ea107815a149857a6f780460378272770800282aa09a8169d6e7c68e3a3ca8e99037c292047891a1a99b52173889a67680de2034003021844e3198c2e10f849a394a9ea088827277080020cfa0b5000c2ae0c4850e15b88b6254800115bec1a75c450f7cb9f0219c86a27bf9daa10ac652844400332a800233b4427323842a1de430310989e681b889208242133498486143a94e1a0836e02082123d69ad678c8da205680460c0ac1681589490c0c15a349a94e1a0856e365830219d456f05686d20c0e226a7687725cc42131438d26a5386821218d0e1a282122d8a23e2939b6e78c8d86056ac7688942131438d26a5386820db856e349850ea539e32343815a368868a1a0808208486d21dc864e2e08e6a612a225084c36e1a082123bd830115be2feb054093024a499148c4468be808e8c5450f3438d2615a84468be850e02386d5143cd0e349a2fa14c864e2e0a3a23968f8512ec1ee0a044972d9a7861c0447f68499fe280960d10ce3a64c643cb13291be78743bb250a4dd0d5c0720548b09083e746083433b16683b65e0430b30d93190bfc01a7f383e21d298010bdc60e59e42e32c0a5f90aec98a022a7c108cca8e14c4203357838a2f041ff42f96f106ddb524a7417f20c89b905cc71a457403b24e8aed005c01600e41335c096ce1e79655045cfd2a2840bf0ed97fd018c0be018811643e80de04c4117037811604cc13215a4117037806202f815a01c827e200ab8230a8d5aa4e8e96acea7624018c3a00f8432226ab163d4893204540df20087b220080be03787ba05ca64e397817e40189e905fc80202f87ba1db8d5ea248bfe3df8bc105cc0be200806205c80de01ea6da9b7876e1ed86c2357848605f816602bab22a2e804609e82ba2c989e505fc8020188172a5084ee06d817e08085661589d0e72d9c6e38981fd05fc0be05f806106dc802018817213b80de01ea6da9b787ae02f86c205fac0606d82327379cd672b9c7e1b9839a5a7423308c85767ba9fb277186e6aba42337f89ef27ed839e1b9969d080c202094855e0319f26830ac1a75e420371c9cbe74d9d2e08e8e12b0641ff08eac1906dc1b64d999ba15d935906dd36a4ca41037fa856674640df40188021eb87ba02f87b61d9806205c807a0408d5a0378826378a8763318cc211386d64108f920bd8ba2639a821040c1b60188172a5088021ee803a22680be1db87b6063812e0408a7e29e868623541b720080be018817205f803e06da58a3e48bea2f9a582a08830906dc0fa) (ReplayFast.packedGroup 6 0x7c9809214c80860139d7a7e1814e7f8858612182226e09b8a713829202784e603080ce177a09212883b6071904a413904640c9086433862638da0da01897f25d6846e81997ca0d486ee1bc80ee100840623288b22f488a1033dfe201a80020019f260249f86713804e0a480c214c80861219d7a37a8c320188fba82484a20ce40c3139804e75e809e053858608889ae2948a4a072a1a6412a0a240c805a5c6409333285ca856a64e7f0ab4d01ac0067c98d1a78c40070249fe200184b21279c4ea509ea1001c0920139d7a0008006713a94278c856a993827e91e85d282d8c3282480620ed97fe5d6812a5fa8a325fe4007024804e75e80a608880d60a482822eba0a2016800605d80e1001c09201380d60a482822eba0a232c9d7a7f885920298002088902a41191160019e32361a64e174a0920ed87aa0738f9626b8ddd001c04e75e80a67f8859240aa1b611786e240d910640b912603584520008e52a53866281983521b980061d8a04277f8f1e86aa16a01aa0d5001c66232584b20139d7a16480a6000a6de1afa0d681086e611790a642b90b2437910640e86361d680063c79e3a79a4093830809214c9e32030827e7139fe283084b611482222e6a0a2142a191030dfe20139d7a08880cd024dfe20139d7a83082220249c4e030827e033cd5682d40c37f8804e75e9e7642c905216480a60008222744814a08b81c626b83b682485d237a8fba30c40930359fe201382820a4815a12d82222e6a0a2262a4fd013c09209d85326d4809209e9c4e09d9d12013853215a9fe200082226e19b8e83480ce03180c27c980e705d80b5030c5c606a40b712c80a216590a1024c0c230c806282d9fe2121800225a8e1a3aba0d28308cb232480b634e87ca07681e607b85ae96782de02440b7030a0b60008c32018896a3aba0c27f88e1a83484866e19b8e24088fe0a580b603989824038fb2a1581461ef40b7030a0b60008c32018896a3aba0c22408296000806225a8eae8308c92022a6123e48272713808a01884860008f7e408aace77f8b5e0d180b616b84960d940c3030a0b60338eae8309fe2386a0d232c8c320188fd212180026e180e68688cfa02a81d207ba5de14c8d5278c41d32e1865e73faab1039dfe234b85e28199f2612b8895030e0b60338eae8309fe2386a0d28288c320188fd212180026e19b8e27887ca07981ee16b80c23d68f4e2cb831a3008856b2f99ed030c0c22f640cf30c8002032c06225a40c300088ba22d9c4e830827235084fa15a40b707781ee07489422bc8c21014cc6225540037f880b6713800282880ca82d88ba030805a039805208880ce75e81ea713a0a282d88ba0168df68308e66139a8ca17286727e141eb37da8e215e86760c040fb40e90d618940cf03280b603980521788e66183a56ea539e31032c00282880b6713805229980fa30ca0c22309fe2139806262640c3000a0a202d9c4e03980c275e868603e8c328308e5616f9fe1000c0b671381ea8309fe2139846a039805200082226e19b8e81982b600880ce03283220b89ea21949e310b8e1a696082e287a4323819846a02d9c4e03984220148a66afa8c3201883e6a5c42b702282b6a4984923998c2629988650adc08a108a19278c815a01187c60db9022939aace155a14a2998b5e2af8e9619082b61d18e66334832107ac0b671380e601484aa3488c323f49fe21a2a8e281984de1b581ea01885711b5c0b603e82911a8c04605684151a2c0fa1a1c0b633380e519dc4de819460f14ca56e0a240b703980b6014860e299827e03e8c3215a806201eaae615b866e8358c4e1448cf9183c60e3998676a50856919dc60e399800206de94206d460f03980b6014a8caa4985ca14c9e320218da610f4503138a06511ac0528648569039df2611aa0c20399c4e7f8850275e827209e8b9614c450337d8222b06446b7c980e6713800211a9e32ace856911adf26039a942713422b12ba065039db72014800208a80e6227846a828a1a615a84c3370a4e68df44ab000a1a6a5d856911acdf60888b4222ea0c203ea0b508ac05a015a0a28649ea1039c0a20148df608880e640f919e08aa0c22d084aa130846a8289ea231b8096835a996895422b0888c32393a0d23529fe1014c05208a41b7ace9e31014c502014a0c103ece5a30c405303e9c4e01485327f88002335850a19d9d7a0a28a6630ca1a606d860d19ddb5226a8e668998a562b140fb01485327f88df608884ee13e9f26830ac1a75e9b5209e8e65014dfe237d8222140a0c20149c4e09c84ee75eac1a7c94053140a0c237d8222014a0a22d086767c94053140800237d8222869889e2999a7e39980fa8309fe2126ac1a7c9a18a7e1867216180521899dfe434a6de47482163044677140a0c27f8867609d8c3275e8e5616f4677016850283088c27f8849a37d822239b8e668629f8619c80fb03e9d7919cc5860c0450313c9f26a509c4e7f8849a37d8222463a0d23938c3108ac5028309e32)) (q (ReplayFast.packedGroup 6 0x9b69dfe19886c28109b221b990a64378419017c00679d90a642d90de467a02e835a6de9b69dfe19886c281086e6106404f7f8804e094823a744940275e404f00f8002530403f7f8800600f9c4e81984e2a50a0c100fc6767f840077a8803e013805e0019c4e02b856a1268f7a20da0c1017c03e15a9e327f8800201785c67c99402713825e4638e1683680623a7405f7a8800200f804e15aa742828806e78c9fe26e19b8e089ab020e1a26661289aa95384127c986ba713825e02d404f7a8a06601384c67f8404f00f804e713a06602980ae7a880020179dfe121806678c806a01d86b2103a0d6322a0a2240a85201fa5462ac820a0c6836501dc04e713803e4209f260599ea277f8066029a0b6000908e425a1b6416908616ca092173aadaac880760d5856901dc3aa77f829a0b4801a101826a7f8406b78c9ea20179dfe019803e0139c4e81980a602ba0b635e8002830a11a31d8ca687c8312425909e1b7905a4678cee22788b6828807e326886a951820a2a583420a682d5017e06601aa0c2024908e78c804e713807600f80a602b90820829f260a682aa81086e67f88462429805e4378c15024c06a830804e713803e81980a682da1b678c90827c980920c48e1a7f8409301da06600f80921b1a0427d59fe1024c0ae1218716024406b00f804e713a066029a0b67a88cd631d8ca6383805e427919e33a8cee144806a835405f7a8840e017940274440a702b9ea247d869a1219dfe01d82aa024c20a0d59c9501ac89e22daca2828404f7f8803e78c80020139f26446a26626a404f00f856a7a884ca82d8266015800235288ba828808a980403f7a89fe200f9c4e01584ca0139fe275e817682d8e1a08d809e16880fa038404f75e9fe200f9c4e08d9ea21328056027856a78c815a000804e0d080e240b90920aea0a28198c8a103869a94b9dfd013dd7a7f8803e713823600081762ed403f15a80720008949001c4d28194003024800201384fe013803e02480068349fe2029827e386a0b5013c092126800201a9f2500fc0027c9809212680c1000c50e02f803e0139d7a7f8800683485a2000990d02fc04e75e80be713809e024849a00f9fe2001a0d216884860888e1a38580c682da0da13c9ea278c856a81980560568bae018a0a20d48c8a56f80e2967902e39c9092103866227691f502fc09200184f613b80c6029409300f804e75e9fe2001a0d21688002024a0c2031850261c40937f880927c9822a02f9c4e00f804e75e9fe2001a0d2168800261c8e1a82d827e030c06a15a40bf0139d7a00f9fe2001a0d2168800212c9872385a0da018833d024c03e0009b866e38cbe12381a606a802230a852678c403f001a0d27f884860139d7a00f9ea278c856a0248e1a38580c682da0da09f806271384ca02f80c27c985c282483b65d6a24698984a1030c03e7a8856a001a0d27f88092386a0b609f9c4e015822203940bf00f9ea20018092031856a8349fe2386a0b62eba0a2322827e71384ca0139d7a027822213f9ea2015846e8198352038902e424840e8f691f61a6a4d677f409300f80927a880a671380560139d7a027849a7f8800683485a208880bd029de3215a815a121804e00081222778c3270e80620fa409300f9ea2001a0d27f8804e75e8002024a0c213380a682d89b2633a15e27b98be6318a1e25540a77a89fe21338006834856a0139d7a168822209f80c1024c09202940c3713809e01580bf119a065029c00230c806262b409300f9e327a89fe20139d7a000849e1329f2671385c2a3da0928918c3201880bd00fdfe200f9f2608a806b0139d7a0299fe2001a0d2a2a90b240e806a38680c6030a94ea508091030e0b608884fa8199c4e0248bae828805aa294093013828101ac04e75e8006834a8aa86d90ce7f885a2088862500fc002033814601a809262f88ea83080c27139c6a00f98ad030c8c2864a0a1024c09201388a501ac092033814614c85c203084f201a40c30138006857853275ea0d200098ce26ca0b629780c270c8c41051dfe2001a0d20009b866e38e16031a0da15184f232588ea2da8f523d3852248540cf001a0d27f88002126814638680c682d88ea24280cd051c49a7f8800205188ea3b2414702485321709fe203080cf19d9c4d030c486013800201e812612888020fa40937f88efe83085020018efe031a0c20139d7a7f8a0d2168800208880920309c4e3b5a0a2869a192262846e82da066007d5de231801d030c00209f84ee82d98be86488b682840930018efe031a0c28349fe20139d7a000a15e01aa192633a0a226c8ed682d827e713406b2278006031a0c20139d7a7f8a0d21688002088812a11b9c4e81995de007c01e1d0a3ea189401f8798c11001c0026e19b8e0019f2601a809206a854613c85ca4798532021a51a30c8b6a6e19b8e3d48f4e0079215024e0c201a80067c98cca7f8804e75e80020248532030827e3669fc282d8c3289185de38e806202fa091030c06a0008006) (ReplayFast.packedGroup 6 0x51e42c797c80750adc5927ca40af00080aeb0142b375285b6788429f1c7882e311406f143806e5bb429b1438aad0a1c3861faa48e0824077143828601da8fd0a1c50e67542671438895094dfda70688ba7f541732309d0d050c50e642801a5a8407b01c807a15a40db036889e30182666cc9c1a09481420cd8f022dc9fba05c84d601e9e49099c89e33584b613384e279e86323589f01094cc066cc9c1a0508b720c79fba12f8a0a7ba4077143807508dc50e0c2422f8e6822e15a8d9608d824f1e2804908dc50e08d8d22a5d8cd6093822e365967a5ba96e606b842e029913a96996f2b1a882e7668b8a1ab91d9093cd2608dc4861828e6108bc4863e18a76a7b422b7628562768420f82b9c5622ea0bd082c50e0f341f7143880628b8fc1024dc1a0889fde0008e667f98a6609da1a67569fd6027805a23080929c98e91077c56a077853107ac50e07a99ee07d872507ac56a25381e907dc56a0df81e607ac95a052a79602d41e714396ea00699ed077c296a508b95076c50e3f4878a3ff88d1074c526074856a8e2a2261a041d33ffa74d073c50eb2f41c714387c9069c50e30f418f1438ae500ec532005803a05f41771439b6900ec50e15a803a8648c9e110853a2fa8ec6269900e2cc8d5d00ec03a14c41171438c8500ec50e0698176357803a6b981163b78436327853a3b1900e39789a62688bc221a88f2150aa121cc818d069cf7e0454177143811600e853a3b18b324034117005817d00ec53200e8be27da83a62848b06143847500ec01605fa4aa14c8bea284a6da01e8c9e14e803a26981163b8866a0c141171438eaa39f900e1f99715005d13e1438016071817668981da14381c605d9a2600599ee2558fd2680a87a14381161e496f65fe837a069990a94c8316858999d069cfd2b02417714381c633e850e005848605d81a62da844905dc50e00581a607486122da81761438016074861204587925be96ea5a881ce35e81a63f496eea1e850e3be9656070aa6a45a931a432a16254196ce9f99679076c1a62da8175074c3e20748fd2a66850e006913a1e297a9074c50e0718cf9073c50e07180163f4a59633e41c714382ea0718fe201441c714380163f48ff2143913a0ba839267b89564ef80160698fd25fe931a3218b6e049a5ee6678316071990a1e5a53207d9a01071c50e0cba5866fba6b28d841a714381c60698612006828614381c633e41cb1438cf9069c50e071913a3f48612072850e25581c668999d63368fd2ac7871e06981ce38b8f86800a1827fe41cf1439a1267b81c6184895644e819214399d667b839a31641a71439a123f481ce071861225599ee30099d60698d7a37f8fbe2c881d29858c5a3a282be0b1835a57ea86288241d314381c6184839e44e41cf14399ee07186122f7895668999d63368b523009a0224b88760739a121c78ea1073c50e071861244e8fd2072e32e1e2994d071c1a6272850e0698432069a59a3f48b7205d9ada966ac0a37983b28da8efa6cf82b2b198f8d06aca165ba41a7143801505dc4860da41631438969053c50e4c6414b25785761599fd5040dd3a73d856204040a705290620299ed5052c04a029a021051c3fe255409318c80920f584ea03140fb195866a29383ad039c55e1598001030c0c20009dba14d9dc5033df6e14d9fb9031c0c60a79c25031c54a1589c01030c69217640bf1da9c2502bcf2a02b40b702d80be0589d0902fc57636240b7000a00a1579d29024c092152852e7f140af743856621840a7158853d024df461589f7101dd9d600696e501bc01a680406b0f3880a32140679d184222f284a1018cc8617b93bd017da3e0c1404f37196c100fc64a0dd401f02b87faa648531001c64a0d2400330c80620199fe2007800683480026d49e31000c0068349b5200f8002001a0d230c8e569c685322629cc27c981527f885e68249f8616089d22538486013867a713820e0d5404f00f80068349fe22f3825e713403f3069fe1007c23a75e400701d805e0009fe201a8006168858a1678e0a75e9f861c1a091001c06a013a0b67f88e1a017803e0018d7a000801e01b406b017804e82d803e0018d7a0008e6639aa94213ca94e713a192744993a093a0a1007c04e82d8e1a017803e001800253384ee13c846e713a066007a0c1017c04e82d803e7c99fe23868076017918e713405f7c980767f88596013a0b6386800635e800201ea9428308e6681994de01fa09201a805e75e406b01a85ce14c407f165859901ac06a00140777f8804e306406f52f9cce537404f013850e7139fe209780670008755013c54e001804e14c806601ac00201ea601019c04e001807a7f8803e00080667c984ee29caa863c2834222788fa830a0668288c72a2d91d6441856e77084161b886621d7406775e9fe27e1803e32b9e8242990ba145404f0019fe2a50a0c2329804e13ba0667c98066835a02e472a1b61639f5682487668104067001807aa50a0c281984ee7c98596329a6de))) (q (q (ReplayFast.packedGroup 6 0x64241a314396a1055c50e595414314397f9047c50e562410b143999d034dbd61418265025c2a6b05406b042806a6d9856a296a4aa3288096b18886901ac10a01a8386053406b042806a04782660509e3212181566d480d1055c142042898a01a811e1218baa022870278c8bb22ee8e6606882720e288da22b8c3a8e6a57a47c40d32ea808a1c09e320558bb2361a18a0e285420dd9bd6034a35608485aa92641a3042898a01a8486055838a10a411f143810a01a8142055898a02284862ea811e4c6874e0f08529047de320228702048811e34aa49a2bc8b663e4aca29794143042815602281420df850e864a4aa4c68122193414305581a104cc50e050410b14381d604c89860429ae625e8bc104cc132077850e3218132075a4aa025841e081a38aa10ac629b7893e8678942ae98209081e192075c13215a41439b78e4504dc216072406b143899201a413304c8da2042ca86042a19d04cc50e26089926b98bc1026c50e3b0a99a06b856aa7b89c60f3405314381e60a78075010c50e06a931a32197fa59581327f382060268fd2099813601d8b460fc91aa47081425fd8b662f9aa225f280420148ffe072a5fe3a2942631540432f98b660818fd201d83f246a8a1e010a83a072404301d8a1e0108205050c2ce93a41371438c864c68132026826659581aa0818fd27f3a6825f28136014819227581425fd4193048a59e95e8d75050c50e2f997fa07287363bbab9aa064137143a6822db81224c3a4c22999bf2275971e222a3d20b797f504cc50e59597fa321931a06a81d6050826604c824e0a881361438a660498b6e3028a025fc888255989160b9808a1df819274742a31438ad24c6424f14381d659580521978135050c50e07596565fe8c864c681aa18eabf23a392965598b362e18141075c50e5fe8c864c681aa01d81d6072824e0998122967863a95e82be4a5a4ea3f480163f698064919c665fc41d7075a30200541d7143931a0bb81aa5fe8076287965632181d68c08051093c50e4c68ad214380760728ce612681aa5fe8a1e5958c864c6929608786fa5fc824e075a4ea01483960e68a56742a0b2a5da099093c50e087929607281aa5fe807628796563218fd2005913a3f68a560e6980689bab1e99d9c660358e7a83a413714397fa4c68ad24a58b365958bd232181aa2db812697b97ca050826604c824e072873e3bb82a2005913a04d839a335ace23cf42a314381262dba5ee5f28b3684a91aa470ac7a90280523358135093e57a90541431438bd2afc8e8e559805200597f29f4892e0ba91a504cc50e59597fa2f4813205081c9075c50e4a5a12a46aa42a2cd8076087a4ea0afa59e0998ce296488dd026c50e59597fa321931a06a9fce0818fd2026896a075865e0a881325f280768e0a29e3388b460fc80d60af91aa93aa42a5fd88de20aa85d026c50e59582063f4849a2f48ffe3fa81ca0bf98063baa6ba5fd8be6026a3ce3358ce604d8075026c50e4c38a0228797f201da482049809a393a48622f41d71439656081896a19781d504cc50e32181324c641d7143896a3f4849a59597fa2f4931a07282fe4038cdeb1788521c897c9050c50e4c68c860498b6e12697fa3f4a5ee5f2810eb07896a19795d504dca665a241331438132050965504cc50e049a38204c82a2667413314381268e0801a0a897c9010c50e2f4801a3f48d72064804209982a218697ca58e83268d98075010c50e3f48122967a57a0af8d7601d83f293a91a65fd9146adfa85d002c50e04881362dcaa2296781aa3ff896a0bd8fe63f481420b4800a5bd81325b38ef209391a28a3851a0758faa5bb96a235e81f284fa2260a0400b1438fe60b4a59e0af81aa3ff896a0bd8fd20f882e2680a4fa01d850e35c800a0648c5a0108ad268442e32f7892e146914251e42d3143a89d0a8c50e3f981420a8a90614381aa0a88bde1b88ffe25a82f63f98fd205082e21e485a61e783025fc892e35f861a0b48e410c0c7763f48a4201d8ce20fc91ae4828e490bdc50e3008a2a28193be2909a010b8c50e3bc81aa0a88bde3ff896a3f482e224b8d7e3ea924a0bad14651e42e314382a205082e25fc83e268042e31438ef206a82a23ff896a3f4848629080763388d72064920239242a314386e23ff896a3f98fd205081aa4b296f65c0965604c8a2a3bc824e46891ae146920a5bb8a4201d8ce2392424f1438a2a4b28fd29f683f22b7807674c8a425bb414314381aaaaf8c5233f8266093848601381421cb8ffe1fc850e314aabe0c78c062dc8b7e21b85ba8fda2a61f882a230084567c2424f1218929050c50e314aabe0c781aa2dc82060508126909888600581a60bd84561e19ef9050c50e5bd8c5233f80762ae970205080165be83f246891568a396da0758f6d050c50e2ae97025bd80762878486314aabe0c78b72969822e0caab1e5bc845605087865bb882e7cd8d8e25babbaa2f41ab14381aa67b4207093850e08142d71438fd28cb89bd0b4d152) (ReplayFast.packedGroup 6 0xb018352086834a8fd825b0f38391090c00214c815209081fa29988f605881566d480d9090c56a869a19e2f8806a92a815200ea03a053800f2ae800d07ec296054c3b607e825e05483b508fc5363899f81055c42a7f98e268314093a0b800202485360559c09065dc1a1109fdd055df822309f79054c246737413f70685666ee413b142801d03ddbf67149c4642a9bc5036c28231e83b501cc07238c8e027f940737f68e0682e406301880725ce9c1901cc4de1319be1018dc2e79e84ca7ee401f007813e0188486099815601c80da09c827e03d810e03f813a0548e4ea328242a54857d054ce667f99d7ea3882b504ecd7a399a8e2a5399ba0ac849e1689d4d043c31e0e040ff0e581a1036c26618c80620078266a539e321368e5a06540730078266055848604f800201ca94e10fa192036827e049807610b85360c4815a00f40db0998072a53863101cc01e09981560189e3205681b229880720658062099801e0559e3205681b2298807204f84860e38fd209c837604989660db8f5232381caa7d80aa17a810d01cde320908d6a3994067364848a2309e95007c13e045831e301815201c82660ed806212180228d280da0d59e2a406a7462db8a5a01980fe3938d229af88ee9328b560078fb61fbac4e8e240ff82c826a7f740674068a5a3358e6617880fe01940db0c782660ed8382041807608f8e5a04e80da33981c908fc23e10c9fd908fc26a08f9d59054c3b601881523968239054c632099402300881520e0413f04f820908ec43609841bb210855a06dc8ba7a5413f099815604f4197129a56e0a44157018807a02184da1299e32396a56eb23413f0558196a99848601881b2940815a78c8db2a5384460bd8c2605383822c18b262ca83363a0813e09f8a66395807617c83f2108413f5c7891204f4197864808a92b9e31055c062082819a0678a62053806a73f837e099848678c89420f1940206584a504edfde08e9d7503fc4e212f9ee9019e0627ee84b67c0406303f80660828116018831e04e8372851413b0c7813a9a38baa051caba0c2413b01c8c06054835678a901a9d188ee2438dda0bb8b5503fc26601983b6051862200080fe01c820a05583fa0f78142018831e04e81060e083569d182ae7f785e637e9fe504ec0660ed8002099814603f820a05583de0fe8142301807204e4157000826601983b605180fe01c86223f481b60558c060a98a3a06e813b01d813a2ae901a33882129a39b7a2dc845a90b41bb0c782ea01c80d605e81060e081ba0549a4209b905646ba12a5bc82de88e41b701983aa0454147051836218a86f503fc3b618887a67f78dfa06d85e27f94067058806603f41b7389825903fc002099863209f82ad019c162099800201980fe06d8f5a0f483f6129814e8e0a056a4243f747988ea0fd8e0671484b27ca43d3099814e8e0a5aea42a94e12941b703f80660998fd207280aa06d8f928838cbe010897612941b702a8bea01041132db814d03fc06603f80663d4814e0588266121a94218681b61ad8966792819a1a7803e10240ff35080bb049814d019c066acc81ca35080ba01c827203f9c3a1a840bba53806609980ba2c182121298cbe1fda20eb0aa42e0f140bb09981120f48b2a02e84a50f4c26604480664ab9e32129a56e02e83d21c48fb632d41136b89aae1329b3102ecc0648583368919529019c4863d38f5a301806609c9c3aa5081b636880ba2a240673d48f5a95ca94e0999e321298dd695b8cbe1f4806687e9bce04440671b786d2020876601944432309fd5098dfda0989c1910dc26a0979c4510cc23a75c442f7f69fde22d9fd510ace0637e9fdd108dbf67c688c27c8441b24686a601d438370e8381105c8ba01d441302184463b68f910bce26604542870a181150b1c9fa28882c50a8c1620a882f200683e2b3680410c4df7a7df88ba22d9c0a7e0a94278c42f33c481620bc80762ae81560638fd2b36919a3ef9c6606a96f235e8db60b842f3899ac3605342a32d28bee0588aba053acda01081aa0f882a23bb83160bc8076b36ac1d0bcd19a5bc8fea0bc9172b389aed0bcd19a5bc8a82461a33e21c82e20bc8ba61ff403736facda466840e8ee831299d92a297a803614e425709580b5018c50e018440f143847d102c50e7f344071438a3d013c50e0134403143865d0ffc50e10243f314384550fac50e25c43e7143884d0f3c50eb0b43c314391d9062c50e06243b714387550ecc50e27043af14396c10e9c50e2914397143a8d50e4c50e5fb437b14389bd0dac50e217436714386150d6c50e67b434b14387290cfc50e601433b143a90d0b0c50e0b0410f143810d0cbc50e6b0432b143a9150c9c50ea60432314387c10c6c50e1c7421f143821d0c2c50e4d84303143a93d02ac50e02a42ff143a9690bdc50e6b942ef143a1510bac50e4b242e314396ed0b3c50e68042a714396f50a8c50e5b3429f14396e9093c50e5564217143994d084c50e403420714398fd075c50e)) (q (ReplayFast.packedGroup 6 0xa6e8fd23a28ec6a7981ca0338b32993852605381fe1bf889a3f3ab162cf887a3b9981e3cc82be2aa40cf78c856a05681b28e28ec68a28fd203340f303880d603c9e3215a815a88986de00580a63688ec63df81ca084818e47a804103cc56a36882f68e28eda3ae80f225f8a5ea79811503cde328a28bea368848673f8996246899a2b08d5e32c8ad60c240e378c80d600c8486038806a8a2a38a0258eda3ae80fa01d8d6629680f217e8d5d03ec8c222e848a3968841038de3215a815ab1880d600c81ae06c808a02580e22998a5601d88c21228e5a3e18e8a0c680520f080ef0f88041038c0d600c856a78c815a06c808a025a2261b681ae121884222e807618fa6ea246882214790e28f58266035814e8ab83a60f28ac9037e38a88986dd033c212029409f1218e5a20884162104097794856279485527ad407f23188b6716854a70340672c98b06864862d001c11a001406309183b5015c36a0d68a060b3404b021971e06c403300c83b61e9813e012808600ca601012c0320ed8d920979e3204f807e8629fe601980320ae9fd6792815a3649ad6368800206ba2d694b898e1f59dc6756809e012819612284da20e8e91012c062019813e00c81ae025807e32f8d926b58da278c898e8b587d6756809e056a52e771894e0009e4a31f80560ae9fd6259869ab2b8c0e426889e44b8c82a8ca1263d48049025ce5a012407f12984fe09940734b78209019c03208e83b500cc066058813e00c8066012809600080720ab8cb201fa976022a49a11ea389025c06600c8222000848604f804a007849a03e819e05880720ab8d2e3478302025a38a2fa80ce1c083fe3ec80de14d8e322109f7ea7a8eba2e040df2279fda6cc9c1a23880ee7f5902e4499c75033c0960ce829a047409704f800200c806603e81620ab80720d080de8b080ce9939e321a380fe02586be1e040cf03e80de0008032019804a04f801e05882ae3478072121a2ee0438e5204e80e20d480cd04ecd5a8f2830e9f7410f78ca18a13f40df0008032019816201c80de78ca6de03f40fb04f803201980fa01240ff00080e2030834e03340fb0078002058834a01c82ae0ff80920da8d1227c81b2993808678c40930009fda2108536a0b9f7d019c03204f806601a913a03e820e029809201d40fb00c806601a841a04f801e9ba807d019c03204f806603e8e6a3998d2a00740fb03e9e3200c80dd03ec06600c813e024a50686440e370685367024093106a6eaa53406700c8076024a1a6019913a083409301d813e364884203888c6a5d848900cc03244e8a62299813e1308066020c0a6a0b87dd00cc032000816205580fa35c809204f804a04ea18a08f80ce706814e0d4816a086403304f8bae02480020588d72020810e00c81b203f82fa927aa56101a32d043c13e024898e012814605340ff08681b205689b5020c00204f80860678082364821a38f83461569dc5024c13e09d8002121804a3f4801e0248a5e2db8192a99803205881ca35c80aa0e4810e0208aa5024c13e000804a01d809204e80fe26281620658156862823d03fc04a0248076000813e05880faa0ba1a608f8195024c13e2eb848600780923689ad678c815a17d819e263897e1c08bc20dc8b8e8e28526860a9ba11c40fb78c800204f848a0558e1e389a18a04e9fed03dcdca06c40e3364800206e8251024c066058813e394866200784f2019807e024827612682220008d6e35c80f67f59d5a7ba9fba016809e0d480e240a902e40da1b64499106a2a883e7f989463c78f521d7aa321b986be7ec40f7325813e39480660008e0603d80ce81a89462e08f523d39acd03dc13e007806602483520008e0614d813e394866200784f20198092126822203d9f7a7e29ee2016894602880e23c786c903dc6060008d7204f801e019807e09d8fd205680f614982062e38f528e240f705684f23258e52021848614783ba03ea16a0b08cba0d782da06caa422a2409304f80021219c1a36485363948c9670281623818092714407f0198076000825201f9c4638c816101fc00201d8252156807e06d884101fc13e01d8002094853601f806600784863948c9603d809201c40f70198161024c9469938d5a03e407f7de88ba7df406737d807604f801e12682220008066298841a0948e4e15685360c480926f89c5213c837e70b80f66fd859601f9c3e17380fd024c00215680761268222054849a088a0a67a584f24639f19019cdf601d813e007849a08880020198e5a393825215685360c4809205ca09a8299e9635384f28169f1a16594f201f9e0a27f8a0e8229d6e173991d05cc49a054c8ba016a0ba21084f28179f1e02885961194093156a82e6f8406701d813e000841a0658e561568092019413f054800204f8242098807607e913a05f826aaf981ea3968172741426b09a803a8e2426b00081520588d7207e826229a834a03681ee09641f36d4a5f207c8d5d098c1520a5815229981620008d720548a66297813e) (ReplayFast.packedGroup 6 0x3e3801a365814e0768122007401b0008012067a6da02e884206784862d681c5004c532397800200b8c063e4803600e80120e18bc23579c328ad8235004c0023e4803600e816200b801205f856a2ae801a08480b63b18f4a3d58a6a12084b900dc02e3018532397856a00081de0df8a5670ca89900bc56a05380023e4a6de967866d008e6de05d40171b0a6d9002cf92000cbea00080460108ba6005853227e8b960a3800a05840172fa800200d8be69608046012807a010841e27e81b2005807604a8126019802205340172fa802e3df8036a0b8002011889e00681620058135012c9fa00c891a01d804ea0b807e0f540470108be62fa80369608002a50804601d804a013c03201388ba02f876a1e6404f01680e615d9ffd012e94227e8049011c036a5080422f98bea960800227e8ba6011a6ea894816207280568b38089011c036a508c960108be62faa58200089fa004a94e111817e14c828a0238f7e07c82ca10340432f98bea00d800227e83b606b8042a508255010c3b6010807627ea5820828b6e244888207d404328d8a260d6403700089fa0048bea2e98ba22e7856a029803e78c81ae3df8c5eace82920028682032401b01d81ce2888359002c0566d481ee0b183e5000c00a05e856a2f98bea00280e6006817a0048baa05f80363df807aa50818a09e817a960841e000814a0f9960e0eea68ea0882c9000e58205e886231a8002807804e0e78eb27ed867e39d83ee3a98f72444878d00dc036002817a004817e3df85322f98bea960841e00c855e15da01e01081620138eb20239fb6036867e0e781660ebac0605781aa0a9824e3418046072404f157857605e82ca77283a25bc404305e8032157806202f4037002817a004817e3df8bea0068016072817a004817e396818a07a800215783ed006c00a05e80b5002cbea006800a00d8bea06b8be62ea827e09da68e8b6829a00c8bea00b8f7e010a82e0318346030404300c8d921ad803e0d1804e1aa8229002cbea0068012002808100dc052024400b006803601d8bea06b80120289e3206a8042053818e07280160028162099a94e5c240372fa801a2f9803602680a305680f6053409b0049e329608112010814e06381ca95e87da191a94ead24053210a82e03585627e6403702e81ad00bc012020401b2f98bea15aa5820168052058801a73b834a35c81e6096401b00b8be62fa856a960805a014816202d80122f180a200696f20a782a6033a12a01d91a6294914690082e1006cbe60268bea2f9856a960805a014802e05880a2000878a186826618180122ce8f7e14c853a00d8eb200681d6085831a10ea45a24d8211006c01a03b40a335c81a9016dce27498562741405300581ca2f9802e02d8a660048bea01480aa087402f004817e0ed8be62fa8f7e15a80b6082810296080ae29f80de038802e099805a2428106a4e9cea3099cda3ca84be0729cae1c28491016cb6e959a2fa325abee111402f7389cde2db889e0d0849a04b9bb6959805a13c9cda0d7802e72b86961af80a273580ea1b98665038c366158812e00c40df73b861e1fc40af3df81020058e5a07280ae3739d0102bc0de15880ad037dcea3ca9cd9035c70e7e640cf004a4ea33d82be3a28035026caa22ba40372f98bea15aa5820b240173ff80163b18012029a9ea05f40173ff8f85004cfd200d8f8a005a28a004809a44e8f86a668ec2ab38d9601da9ea1e280965bc882e0a7401300580363f48f86a66853215a822ea01ac3e349801208c8525026c01600d80ce9698fd208b8d960ed913a1e2a28a06b81a206296f20a7809a1808076ac7882e73840cf005a30200dc0360ca913a0e780ce3f482d60eca28a0cb80de0b380d60ed811608282f206b8186069831e01d83262dba6ae18087860c89cad035c03603380de0b380d644e832a0e680163f482d60ec81ca8a2832e4918076b07a50629983ea08d8bf61d4832617f9fbd037c0360de80d60ca913a0e780ce0058fd20b584868a280de2e28a560cc814eb07ab1e0c68d9e7489ff60bfa82e1b340df00d837a0ca913a0e7839a1218fd28a283b6045820a06b81a60e1a68e19283262e486020b99c7d035c0360de8fd23678f8627e803612180160b5a6763ae8e6a7698e6e0c18b820928d85033c03607280d60ca40370058df607280de0a88016ad88df60378aba8ed8fd28a282a60d6814204281d63bb83161e580ce35e8dbe0b381c2233907641f8cf245880369c440cf005919a2ba8fd239a8f862958a663a280ce0b340df00596ae04540d73f6801a0b4833d033d28a01d40479a78b72815804502cdc3a053408b058801602a840100fc56a0228d9278c815a8f194024fcab3a12180b200f814d01cde3215a815a06ba52e2f88071022c0d600c856ab1880e202280760338096230848a0378eba3b18b8e2048d41037de3215a815a03740cf130a5c28e2408b0389e3215a815ab188da212182f603c882a022894a06c81622978bea8a2a38a2608842))))) (q (ReplayFast.packedGroup 4 0x5b8005002c01615a8c9e0024017005815a004800e8f14017004807a0054013007801a003802200482124a68209008c00e0a1401f0038115006c0023e340130008f8e004800e00781ae06f801e006801212180023e4a9ea3278eba10491c6340805d007c01200c803e365878a368800e0ed81ae04582a601aa132a79806e8b58a1a210401b004800e000801a3e4803e78c9ad605681d201c8ab26db401b004801a02180170038226005401b004800e06f40130008f9215a8132003c012003801a78c8086a99801778c84860008f920058d45006c002004815a003a82e06c8dca6b58da2053823606083bd003c01a00f801e00380228e2401f006803e004819a121940225d89de04880b1006c012067819a121a38a9b68da2007827e50083ba006401f004819e009a38a9b69ad636884860078a8a0008f8e00a82922f281e20348d5e22b8f522658c3a9d3806a11e402b004819e0668026121801e2a282760ee802a05340270009e321758f91007ca92009801206784868e2a6da6b5801e1509849007c01206780022a4a38a9b69ad608083da3e388420068032364a6c60a485c6173851e0e280d21de97321098f520aa865a0258dba027a23a071401b0048002) (ReplayFast.packedGroup 1 0x5856a004800a01e844e0bd84463978532121800e000820a)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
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
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z264:=zu 5 0 [1,13,21] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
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
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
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
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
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
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z674:=zu 13 0 [12,15,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z730:=zu 14 0 [15,10,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z802:=zl 15 0 [14,11,7,31,47] (by decide)
  have Z803:=zl 15 0 [13,11,7,31,47] (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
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
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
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
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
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
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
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
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1366:=zu 26 0 [27,30,10] (by decide)
  have Z1367:=zu 26 0 [27,30,58] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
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
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1857:=zu 35 0 [43,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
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
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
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
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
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
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2747:=zu 53 0 [55,49,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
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
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2961:=zu 57 0 [59,49,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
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
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3196:=zu 61 1 [63,57,45] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3292:=zu 63 1 [62,61,55] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3301:=zu 63 1 [61,59,55] (by decide)
  intro h16 h22 h32 h78 h88 h92 h93 h94 h112 h118 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u125 := (R u126 (R u109 (R u93 (zu 60 1 [61,44,28] (by decide)) 93) 109) 126)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33526 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R u126 (zu 63 1 [61,59,31] (by decide)) 126),(R (zp false [23,33,54] [] 0 0 (by decide)) u88 88),bk1.1.1.1.1.2.1⟩,⟨(R (R u16 Z798 16) u32 32),(zp true [37,55] [32] 0 1 (by decide)),(R (R u16 Z798 16) u32 32),(R (R u16 Z798 16) u32 32)⟩,⟨(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(R (zp true [14,31,59] [] 0 0 (by decide)) u32 32),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z175,(zb 27 2 (by decide)),(zp false [39,51,63] [] 0 0 (by decide)),Z175⟩,⟨(R (R Z1037 u88 88) u92 92),(R (zp true [7,31,38] [] 0 0 (by decide)) u32 32),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1879,(R (zp true [22,31,38] [] 0 0 (by decide)) u32 32),Z1879,Z1879⟩,⟨Z2661,(R (R (zp false [5,27,53] [] 0 0 (by decide)) u92 92) u118 118),Z2661,Z2661⟩⟩,⟨⟨Z344,(zb 55 1 (by decide)),Z344,Z344⟩,⟨(R u22 Z1204 22),(R (zp true [11,31,59] [] 0 0 (by decide)) u32 32),(R u22 Z1204 22),(R u22 Z1204 22)⟩,⟨Z2051,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u32 32) u112 112),Z2051,Z2051⟩,⟨Z2843,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),Z2843,Z2843⟩⟩,⟨⟨Z509,(zp true [14,25] [32] 0 1 (by decide)),Z509,Z509⟩,⟨Z1383,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u32 32) u78 78),Z1383,Z1383⟩,⟨bk107.2.1.1.1.1,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk107.2.2.2.1.2.1,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 5 2 (by decide)),(R (R (zp false [24,29,53] [] 0 0 (by decide)) u94 94) u118 118),bk65.1.2.1.1.1⟩,⟨(R Z931 u86 86),(R (zp true [7,11,31] [] 0 0 (by decide)) u32 32),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1768,(zp true [14,41,55] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z192,(zb 37 0 (by decide)),Z192,Z192⟩,⟨(R u22 Z1102 22),(zp true [7,59,62] [] 0 0 (by decide)),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [25,31,35] [] 0 0 (by decide)) u32 32),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2679,(zp false [5,54,63] [] 0 0 (by decide)),Z2679,Z2679⟩⟩,⟨⟨Z363,(zb 62 0 (by decide)),Z363,Z363⟩,⟨Z1283,(zp true [11,59,62] [] 0 0 (by decide)),Z1283,Z1283⟩,⟨Z2076,(zp true [35,38,55] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨Z2864,(zp false [17,20,54] [] 0 0 (by decide)),Z2864,Z2864⟩⟩,⟨⟨Z565,(zp true [14,62] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1423,(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),Z1423,Z1423⟩,⟨bk43.2.1.2.1.1,(R (zp false [23,39] [40] 1 0 (by decide)) u88 88),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3077,(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),Z3077,Z3077⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 14 4 (by decide)),(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),bk65.1.2.2.1.2.1⟩,⟨Z980,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z980,Z980⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [19,25,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R u22 Z261 22),(zb 41 5 (by decide)),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1150,(zp true [11,14,25] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1976,(zp true [25,55,59] [] 0 0 (by decide)),Z1976,Z1976⟩,⟨Z2796,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),Z2796,Z2796⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(zp true [11,14] [32] 0 1 (by decide)),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1315,(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),Z1315,Z1315⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [25,47] [16] 1 0 (by decide)) u112 112),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R (R (R u93 Z1517 93) u94 94) u125 125),(R (zp true [14,22,31] [] 0 0 (by decide)) u32 32),(R (R (R u93 Z1517 93) u94 94) u125 125),(R (R (R u93 Z1517 93) u94 94) u125 125)⟩,⟨bk45.2.1.1.1.1,(R (R (zp false [29,53] [40] 0 0 (by decide)) u94 94) u118 118),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R u126 (R (R Z3205 u118 118) u125 125) 126),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R u126 (R (R Z3205 u118 118) u125 125) 126),(R u126 (R (R Z3205 u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 22 3 (by decide)),(R (R (zp false [29,51,53] [] 0 0 (by decide)) u94 94) u118 118),bk65.2.1.1.2.1.2⟩,⟨Z999,(R (zp true [7,19,31] [] 0 0 (by decide)) u32 32),Z999,Z999⟩,⟨Z1853,(R (zp true [19,37,47] [] 0 0 (by decide)) u112 112),Z1853,Z1853⟩,⟨bk113.2.1.1.2.2.1,(zp false [5,18,54] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z320,(zb 48 3 (by decide)),Z320,Z320⟩,⟨Z1185,(zp true [11,22,41] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z2021,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),Z2021,Z2021⟩,⟨Z2822,(zp false [9,20,57] [] 0 0 (by decide)),Z2822,Z2822⟩⟩,⟨⟨Z471,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z471,Z471⟩,⟨Z1342,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u32 32) u78 78),Z1342,Z1342⟩,⟨Z2199,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z2199,Z2199⟩,⟨(R u126 Z2984 126),(zp false [17,39,63] [] 0 0 (by decide)),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z764,(R (R (zp true [31,47] [32] 0 0 (by decide)) u32 32) u112 112),Z764,Z764⟩,⟨Z1604,(zp true [14,25,59] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨(R (R u109 Z2328 109) u125 125),(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R Z3260 u125 125),(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 0 1 (by decide)),(R (R (zp false [23,51,53] [] 0 0 (by decide)) u88 88) u118 118),bk65.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(zp true [14,35,55] [] 0 0 (by decide)),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [3,20,53] [] 0 0 (by decide)) u118 118),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z179,(zb 29 5 (by decide)),Z179,Z179⟩,⟨Z1042,(R (zp true [7,31,59] [] 0 0 (by decide)) u32 32),Z1042,Z1042⟩,⟨Z1884,(R (zp true [22,31,59] [] 0 0 (by decide)) u32 32),Z1884,Z1884⟩,⟨Z2666,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u94 94) u118 118),Z2666,Z2666⟩⟩,⟨⟨Z349,(zb 55 4 (by decide)),Z349,Z349⟩,⟨Z1211,(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),Z1211,Z1211⟩,⟨Z2055,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u32 32) u112 112),Z2055,Z2055⟩,⟨Z2847,(R (zp false [9,53,57] [] 0 0 (by decide)) u118 118),Z2847,Z2847⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [14,31] [32] 0 1 (by decide)) u32 32),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1404,(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),Z1404,Z1404⟩,⟨bk107.1.2.2.1.1,(zp false [18,63] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [18,27,53] [] 0 0 (by decide)) u92 92) u118 118),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 6 4 (by decide)),(R (zp false [24,53,57] [] 0 0 (by decide)) u118 118),bk1.1.2.1.2.2.1⟩,⟨Z936,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),Z936,Z936⟩,⟨Z1774,(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),Z1774,Z1774⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 37 4 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u22 Z1106 22),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1955,(R (zp true [25,31,55] [] 0 0 (by decide)) u32 32),Z1955,Z1955⟩,⟨bk49.2.2.1.2.1,(R (zp false [6,18,53] [] 0 0 (by decide)) u118 118),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z367 16),(zb 62 3 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u93 Z1292 93),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2082,(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),Z2082,Z2082⟩,⟨Z2872,(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1433,(zp true [14,19,25] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp false [23,53] [46] 0 1 (by decide)) u88 88) u118 118),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3089,(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),Z3089,Z3089⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 17 1 (by decide)),(R (R (zp false [29,30,53] [] 0 0 (by decide)) u94 94) u118 118),bk65.1.2.2.2.1.1⟩,⟨Z986,(zp true [7,14,25] [] 0 0 (by decide)),Z986,Z986⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,9,63] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R u22 Z267 22),(zb 42 4 (by decide)),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1154,(zp true [11,14,37] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1987,(R (zp true [26,31,37] [] 0 0 (by decide)) u32 32),Z1987,Z1987⟩,⟨Z2809,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z2809,Z2809⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (zp true [11,31] [32] 0 1 (by decide)) u32 32),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1319,(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),Z1319,Z1319⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [47,55,59] [] 0 0 (by decide)) u112 112),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2956,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z2956,Z2956⟩⟩,⟨⟨(R u16 Z674 16),(zp true [26,37] [32] 0 1 (by decide)),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1572,(zp true [14,22,41] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk45.1.2.1.2.1,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R u126 (R (R (R Z3209 u94 94) u118 118) u125 125) 126),(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),(R u126 (R (R (R Z3209 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3209 u94 94) u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨Z139,(zb 23 2 (by decide)),(R (R (zp false [29,53,54] [] 0 0 (by decide)) u94 94) u118 118),Z139⟩,⟨Z1003,(zp true [7,22,26] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1859,(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),Z1859,Z1859⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,20,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z328,(zb 51 2 (by decide)),Z328,Z328⟩,⟨Z1189,(R (zp true [11,26,31] [] 0 0 (by decide)) u32 32),Z1189,Z1189⟩,⟨Z2032,(R (zp true [31,35,41] [] 0 0 (by decide)) u32 32),Z2032,Z2032⟩,⟨Z2830,(R (zp false [9,23,63] [] 0 0 (by decide)) u88 88),Z2830,Z2830⟩⟩,⟨⟨Z480,(R (R (zp true [13,31] [32] 0 1 (by decide)) u32 32) u78 78),Z480,Z480⟩,⟨(R (R Z1355 u92 92) u94 94),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2204,(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),Z2204,Z2204⟩,⟨Z2988,(R (zp false [17,53,57] [] 0 0 (by decide)) u118 118),Z2988,Z2988⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [31,55] [32] 0 0 (by decide)) u32 32),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1608,(zp true [14,26,38] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [3,9,53] [] 0 0 (by decide)) u118 118),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3264,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u88 88) u94 94),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(m.conC 5 (by decide)),(R (R (zp false [23,53,63] [] 0 0 (by decide)) u88 88) u118 118),bk65.1.1.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [14,37,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u49 Z2505 49),(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z184,(m.conC 11 (by decide)),Z184,Z184⟩,⟨(R u93 Z1088 93),(zp true [7,37,59] [] 0 0 (by decide)),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1888,(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),Z1888,Z1888⟩,⟨Z2671,(zp false [5,33,39] [] 0 0 (by decide)),Z2671,Z2671⟩⟩,⟨⟨Z353,(zb 59 1 (by decide)),Z353,Z353⟩,⟨Z1220,(zp true [11,41,55] [] 0 0 (by decide)),Z1220,Z1220⟩,⟨Z2061,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u32 32) u112 112),Z2061,Z2061⟩,⟨Z2852,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2852,Z2852⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [14,41] [16] 1 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1410 u92 92),(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [20,53] [40] 1 0 (by decide)) u118 118),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3063,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z3063,Z3063⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 13 1 (by decide)),(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),bk1.1.2.2.1.1⟩,⟨Z958,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z958,Z958⟩,⟨Z1779,(zp true [14,59,62] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨(R u113 Z2521 113),(R (zp false [3,39,53] [] 0 0 (by decide)) u118 118),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 38 3 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u22 Z1110 22),(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1964,(zp true [25,35,55] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R (R Z2731 u118 118) u125 125),(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R (R Z2731 u118 118) u125 125),(R (R Z2731 u118 118) u125 125)⟩⟩,⟨⟨(R u16 Z371 16),(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1307,(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),Z1307,Z1307⟩,⟨Z2091,(R (zp true [37,47,59] [] 0 0 (by decide)) u112 112),Z2091,Z2091⟩,⟨(R (R Z2888 u88 88) u118 118),(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),(R (R Z2888 u88 88) u118 118),(R (R Z2888 u88 88) u118 118)⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [22,31] [32] 0 1 (by decide)) u32 32),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1439 u32 32),(zp true [14,19,37] [] 0 0 (by decide)),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [24,53] [40] 1 0 (by decide)) u118 118),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R Z3100 u92 92),(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 18 0 (by decide)),(R (R (zp false [29,33,53] [] 0 0 (by decide)) u94 94) u118 118),bk1.2.1.2.1.1⟩,⟨Z991,(zp true [7,14,37] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1838,(R (zp true [19,31,38] [] 0 0 (by decide)) u32 32),Z1838,Z1838⟩,⟨bk113.1.2.1.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(zb 47 0 (by decide)),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1158,(zp true [11,14,55] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨(R Z1993 u118 118),(R (zp true [26,31,55] [] 0 0 (by decide)) u32 32),(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨Z2813,(R (zp false [9,17,53] [] 0 0 (by decide)) u118 118),Z2813,Z2813⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1323,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u32 32) u78 78),Z1323,Z1323⟩,⟨Z2177,(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),Z2177,Z2177⟩,⟨Z2966,(R (R (zp false [17,29,53] [] 0 0 (by decide)) u94 94) u118 118),Z2966,Z2966⟩⟩,⟨⟨Z688,(R (zp true [31,37] [16] 1 0 (by decide)) u32 32),Z688,Z688⟩,⟨Z1592,(zp true [14,22,62] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk109.1.2.2.2.2.1,(zp false [39,54] [40] 1 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3234,(R (zp false [20,53,54] [] 0 0 (by decide)) u118 118),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z162,(zb 24 3 (by decide)),(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),Z162⟩,⟨Z1007,(zp true [7,22,59] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1866,(zp true [19,55,59] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨Z2647,(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),Z2647,Z2647⟩⟩,⟨⟨Z332,(zb 53 1 (by decide)),Z332,Z332⟩,⟨Z1193,(zp true [11,26,59] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z2041,(R (zp true [31,35,62] [] 0 0 (by decide)) u32 32),Z2041,Z2041⟩,⟨Z2835,(R (zp false [9,24,53] [] 0 0 (by decide)) u118 118),Z2835,Z2835⟩⟩,⟨⟨Z495,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),Z495,Z495⟩,⟨Z1360,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1360,Z1360⟩,⟨bk43.2.1.1.1.1,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2996,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z2996,Z2996⟩⟩,⟨⟨(R u16 Z781 16),(R (zp true [31,62] [16] 1 0 (by decide)) u32 32),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1612 93),(zp true [14,26,59] [] 0 0 (by decide)),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨bk109.2.1.2.2.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3281,(R (R (R (zp false [23,29,53] [] 0 0 (by decide)) u88 88) u94 94) u118 118),Z3281,Z3281⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 3 2 (by decide)),(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.2.1⟩,⟨Z907,(zp true [7,11,14] [] 0 0 (by decide)),Z907,Z907⟩,⟨Z1743,(zp true [14,38,55] [] 0 0 (by decide)),Z1743,Z1743⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z188,(zb 33 5 (by decide)),Z188,Z188⟩,⟨(R u22 Z1098 22),(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨bk45.1.2.1.1.2.1,(R (zp true [22,47,59] [] 0 0 (by decide)) u112 112),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨Z2675,(zp false [5,51,63] [] 0 0 (by decide)),Z2675,Z2675⟩⟩,⟨⟨(R u16 Z358 16),(zb 59 4 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1275 u29 29),(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2066,(R (zp true [31,55,62] [] 0 0 (by decide)) u32 32),Z2066,Z2066⟩,⟨Z2856,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),Z2856,Z2856⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [14,55] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1416,(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),Z1416,Z1416⟩,⟨Z2242,(R (R (zp false [23,29] [40] 1 0 (by decide)) u88 88) u94 94),Z2242,Z2242⟩,⟨Z3073,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),Z3073,Z3073⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 14 0 (by decide)),(R (R (zp false [27,29,63] [] 0 0 (by decide)) u92 92) u94 94),bk65.1.2.1.2.1.2⟩,⟨Z968,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Z968,Z968⟩,⟨Z1784,(zp true [19,22,55] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [5,6,53] [] 0 0 (by decide)) u118 118),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 41 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u22 Z1114 22),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1968,(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),Z1968,Z1968⟩,⟨(R u22 Z2750 22),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z380,(R (zp true [7,31] [16] 1 0 (by decide)) u32 32),Z380,Z380⟩,⟨Z1311,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z1311,Z1311⟩,⟨Z2098,(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),Z2098,Z2098⟩,⟨Z2893,(zp false [17,24,39] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(zp true [22,55] [32] 0 1 (by decide)),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u93 Z1509 93),(zp true [14,19,59] [] 0 0 (by decide)),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨bk107.2.2.1.1.1,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R Z3104 u92 92),(R (R (zp false [20,27,53] [] 0 0 (by decide)) u92 92) u118 118),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 18 4 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.2.2⟩,⟨Z995,(zp true [7,14,55] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1847,(R (zp true [19,31,59] [] 0 0 (by decide)) u32 32),Z1847,Z1847⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(zb 47 4 (by decide)),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1166,(R (zp true [11,19,47] [] 0 0 (by decide)) u112 112),Z1166,Z1166⟩,⟨Z2006,(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),Z2006,Z2006⟩,⟨Z2818,(zp false [9,20,24] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1327,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u112 112),Z1327,Z1327⟩,⟨Z2195,(zp false [3,63] [40] 1 0 (by decide)),Z2195,Z2195⟩,⟨Z2976,(R (zp false [17,30,53] [] 0 0 (by decide)) u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u16 Z730 16),(R (zp true [31,41] [16] 1 0 (by decide)) u32 32),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨(R u93 Z1600 93),(zp true [14,25,37] [] 0 0 (by decide)),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨bk109.2.1.1.1.2,(zp false [3,5,9] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3242,(R (R (zp false [23,24,29] [] 0 0 (by decide)) u88 88) u94 94),Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z167,(zb 26 2 (by decide)),(zp false [33,51,63] [] 0 0 (by decide)),Z167⟩,⟨Z1019,(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),Z1019,Z1019⟩,⟨Z1874,(R (zp true [22,26,31] [] 0 0 (by decide)) u32 32),Z1874,Z1874⟩,⟨Z2653,(R (zp false [5,23,54] [] 0 0 (by decide)) u88 88),Z2653,Z2653⟩⟩,⟨⟨Z336,(zb 54 2 (by decide)),Z336,Z336⟩,⟨(R Z1197 u88 88),(R (zp true [11,31,38] [] 0 0 (by decide)) u32 32),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2047,(R (zp true [31,37,55] [] 0 0 (by decide)) u32 32),Z2047,Z2047⟩,⟨Z2839,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z2839,Z2839⟩⟩,⟨⟨Z505,(zp true [14,19] [16] 1 0 (by decide)),Z505,Z505⟩,⟨Z1367,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u32 32) u78 78),Z1367,Z1367⟩,⟨(R u43 Z2225 43),(R (zp false [17,53] [40] 1 0 (by decide)) u118 118),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk43.2.2.2.2.2.1,(R (R (zp false [18,23,53] [] 0 0 (by decide)) u88 88) u118 118),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z788 16),(zp true [35,41] [32] 0 1 (by decide)),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1616,(R (zp true [14,31,38] [] 0 0 (by decide)) u32 32),Z1616,Z1616⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3295,(R (R (zp false [23,30,53] [] 0 0 (by decide)) u88 88) u118 118),Z3295,Z3295⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R u126 (zu 63 1 [61,55,31] (by decide)) 126),(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),bk1.1.1.1.2.2.1⟩,⟨(R (R u16 Z802 16) u32 32),(zp true [37,62] [32] 0 1 (by decide)),(R (R u16 Z802 16) u32 32),(R (R u16 Z802 16) u32 32)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),(R (zp true [14,31,62] [] 0 0 (by decide)) u32 32),(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z176,(zb 27 3 (by decide)),(R (zp false [39,53,54] [] 0 0 (by decide)) u118 118),Z176⟩,⟨(R Z1038 u88 88),(R (zp true [7,31,41] [] 0 0 (by decide)) u32 32),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1880,(R (zp true [22,31,41] [] 0 0 (by decide)) u32 32),Z1880,Z1880⟩,⟨Z2663,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),Z2663,Z2663⟩⟩,⟨⟨Z346,(zb 55 2 (by decide)),Z346,Z346⟩,⟨(R u22 Z1205 22),(R (zp true [11,31,62] [] 0 0 (by decide)) u32 32),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2052,(R (zp true [31,38,55] [] 0 0 (by decide)) u32 32),Z2052,Z2052⟩,⟨Z2844,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),Z2844,Z2844⟩⟩,⟨⟨(R Z510 u78 78),(zp true [14,26] [16] 1 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1385,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1385,Z1385⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk107.2.2.2.1.1,(R (zp false [18,27,33] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 6 0 (by decide)),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),(R u65 Z34 65)⟩,⟨(R Z932 u86 86),(zp true [7,11,37] [] 0 0 (by decide)),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1770,(zp true [14,41,59] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk113.1.1.2.1.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z193,(zb 37 1 (by decide)),Z193,Z193⟩,⟨(R u22 Z1103 22),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [25,31,38] [] 0 0 (by decide)) u32 32),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2680,(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),Z2680,Z2680⟩⟩,⟨⟨(R u16 Z364 16),(m.conC 6 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1284,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1284,Z1284⟩,⟨Z2078,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),Z2078,Z2078⟩,⟨Z2865,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2865,Z2865⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [19,31] [16] 1 0 (by decide)) u32 32),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1427,(R (zp true [13,55,59] [] 0 0 (by decide)) u78 78),Z1427,Z1427⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [23,51] [40] 1 0 (by decide)) u88 88),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3078,(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z3078,Z3078⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 15 3 (by decide)),(R (R (zp false [27,53,57] [] 0 0 (by decide)) u92 92) u118 118),bk65.1.2.1.2.2.2⟩,⟨Z983,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z983,Z983⟩,⟨bk107.1.1.2.2.1.2,(zp true [19,25,55] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z262,(zb 42 0 (by decide)),Z262,Z262⟩,⟨Z1151,(zp true [11,14,26] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1980,(zp true [25,55,62] [] 0 0 (by decide)),Z1980,Z1980⟩,⟨Z2797,(R (zp false [6,53,54] [] 0 0 (by decide)) u118 118),Z2797,Z2797⟩⟩,⟨⟨(R Z401 u80 80),(zp true [11,22] [32] 0 1 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1316,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z1316,Z1316⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [41,55,59] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R Z2942 u125 125),(R (R (zp false [17,27,53] [] 0 0 (by decide)) u92 92) u118 118),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (zp true [25,47] [32] 0 1 (by decide)) u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R u93 Z1518 93) u125 125),(zp true [14,22,35] [] 0 0 (by decide)),(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,⟨bk45.1.2.2.1.2.1,(R (R (zp false [29,53] [40] 1 0 (by decide)) u94 94) u118 118),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨(R u126 (R (R (R Z3206 u94 94) u118 118) u125 125) 126),(R (R (zp false [20,29,53] [] 0 0 (by decide)) u94 94) u118 118),(R u126 (R (R (R Z3206 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3206 u94 94) u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 22 4 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.2.1⟩,⟨Z1000,(zp true [7,19,37] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1856,(zp true [19,37,55] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.1.1.2.1,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z321,(zb 48 4 (by decide)),Z321,Z321⟩,⟨Z1186,(R (zp true [11,22,47] [] 0 0 (by decide)) u112 112),Z1186,Z1186⟩,⟨Z2022,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z2022,Z2022⟩,⟨Z2823,(R (R (zp false [9,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z2823,Z2823⟩⟩,⟨⟨Z472,(R (R (zp true [13,31] [16] 0 0 (by decide)) u32 32) u78 78),Z472,Z472⟩,⟨Z1343,(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),Z1343,Z1343⟩,⟨Z2201,(zp false [9,54] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨(R u126 Z2985 126),(R (zp false [17,51,53] [] 0 0 (by decide)) u118 118),(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨(R Z772 u80 80),(R (R (zp true [31,47] [32] 0 1 (by decide)) u32 32) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1605,(zp true [14,25,62] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨Z2329,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z2329,Z2329⟩,⟨(R Z3261 u125 125),(R (R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92) u118 118),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 2 (by decide)),(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),bk65.1.1.1.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),(zp true [14,35,59] [] 0 0 (by decide)),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94)⟩,⟨bk49.1.1.1.2.2.1,(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z180,(zb 30 0 (by decide)),Z180,Z180⟩,⟨(R Z1068 u29 29),(R (zp true [7,31,62] [] 0 0 (by decide)) u32 32),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1885,(R (zp true [22,31,62] [] 0 0 (by decide)) u32 32),Z1885,Z1885⟩,⟨Z2667,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),Z2667,Z2667⟩⟩,⟨⟨Z350,(zb 57 5 (by decide)),Z350,Z350⟩,⟨(R u22 Z1213 22),(zp true [11,37,55] [] 0 0 (by decide)),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2057,(R (zp true [31,41,55] [] 0 0 (by decide)) u32 32),Z2057,Z2057⟩,⟨Z2849,(zp false [9,54,63] [] 0 0 (by decide)),Z2849,Z2849⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [14,35] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1407 u92 92),(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 7 3 (by decide)),(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94),bk1.1.2.1.1.2.2⟩,⟨Z941,(zp true [7,11,55] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1775,(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),Z1775,Z1775⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 38 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u22 Z1107 22),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1956,(R (zp true [25,31,59] [] 0 0 (by decide)) u32 32),Z1956,Z1956⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u16 Z368 16),(zb 62 4 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u93 Z1293 93),(R (R (zp true [13,14,31] [] 0 0 (by decide)) u32 32) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2085,(zp true [37,38,55] [] 0 0 (by decide)),Z2085,Z2085⟩,⟨Z2874,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),Z2874,Z2874⟩⟩,⟨⟨Z593,(zp true [19,55] [32] 0 1 (by decide)),Z593,Z593⟩,⟨(R Z1434 u32 32),(zp true [14,19,26] [] 0 0 (by decide)),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [23,54] [40] 1 0 (by decide)) u88 88),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3090,(R (R (zp false [20,23,53] [] 0 0 (by decide)) u88 88) u118 118),Z3090,Z3090⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 17 3 (by decide)),(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.1⟩,⟨Z988,(zp true [7,14,26] [] 0 0 (by decide)),Z988,Z988⟩,⟨bk107.1.2.1.1.1,(zp true [19,26,62] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.1.2.1.2.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z269,(zb 44 0 (by decide)),Z269,Z269⟩,⟨Z1155,(zp true [11,14,38] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨(R Z1990 u118 118),(R (zp true [26,31,38] [] 0 0 (by decide)) u32 32),(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨Z2810,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z2810,Z2810⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(zp true [11,35] [32] 0 1 (by decide)),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1320,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1320,Z1320⟩,⟨Z2155,(R (zp true [47,55,62] [] 0 0 (by decide)) u112 112),Z2155,Z2155⟩,⟨Z2960,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z2960,Z2960⟩⟩,⟨⟨(R u16 Z682 16),(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1589,(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),Z1589,Z1589⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3211,(R (zp false [20,33,53] [] 0 0 (by decide)) u118 118),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,(zb 23 4 (by decide)),(R (R (zp false [29,53,57] [] 0 0 (by decide)) u94 94) u118 118),Z141⟩,⟨Z1004,(R (zp true [7,22,31] [] 0 0 (by decide)) u32 32),Z1004,Z1004⟩,⟨Z1861,(R (zp true [19,47,55] [] 0 0 (by decide)) u112 112),Z1861,Z1861⟩,⟨Z2628,(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z329,(zb 51 3 (by decide)),Z329,Z329⟩,⟨Z1190,(zp true [11,26,41] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z2034,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u32 32) u112 112),Z2034,Z2034⟩,⟨Z2831,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z2831,Z2831⟩⟩,⟨⟨Z483,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),Z483,Z483⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2205,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z2205,Z2205⟩,⟨(R u126 Z2989 126),(R (zp false [17,53,63] [] 0 0 (by decide)) u118 118),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z776,(R (zp true [31,55] [32] 0 1 (by decide)) u32 32),Z776,Z776⟩,⟨(R u93 Z1609 93),(zp true [14,26,41] [] 0 0 (by decide)),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨bk45.2.1.2.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3269,(R (R (zp false [23,29,33] [] 0 0 (by decide)) u88 88) u94 94),Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(m.conC 10 (by decide)),(R (zp false [23,54,57] [] 0 0 (by decide)) u88 88),bk65.1.1.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [55,62] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [14,37,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.1.2.1,(R (R (zp false [3,23,53] [] 0 0 (by decide)) u88 88) u118 118),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z185,(zb 33 1 (by decide)),Z185,Z185⟩,⟨(R Z1091 u86 86),(zp true [7,38,59] [] 0 0 (by decide)),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1889,(zp true [22,38,55] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2672,(R (zp false [5,33,53] [] 0 0 (by decide)) u118 118),Z2672,Z2672⟩⟩,⟨⟨Z354,(zb 59 2 (by decide)),Z354,Z354⟩,⟨(R Z1226 u32 32),(zp true [11,41,59] [] 0 0 (by decide)),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨Z2062,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u32 32) u112 112),Z2062,Z2062⟩,⟨Z2853,(zp false [17,18,39] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [14,41] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1411 u92 92),(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3065,(R (R (zp false [18,29,53] [] 0 0 (by decide)) u94 94) u118 118),Z3065,Z3065⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 13 2 (by decide)),(R (R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94) u118 118),bk1.1.2.2.1.2.2⟩,⟨Z959,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z959,Z959⟩,⟨Z1780,(zp true [19,22,26] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨Z2522,(zp false [5,6,18] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 38 4 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u22 Z1111 22),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1965,(zp true [25,35,59] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨Z2737,(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),Z2737,Z2737⟩⟩,⟨⟨Z372,(zp true [7,14] [16] 1 0 (by decide)),Z372,Z372⟩,⟨Z1308,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1308,Z1308⟩,⟨Z2094,(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),Z2094,Z2094⟩,⟨(R (R Z2889 u88 88) u118 118),(R (zp false [17,23,63] [] 0 0 (by decide)) u88 88),(R (R Z2889 u88 88) u118 118),(R (R Z2889 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(zp true [22,35] [32] 0 1 (by decide)),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u93 Z1503 93),(zp true [14,19,38] [] 0 0 (by decide)),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk107.2.1.2.1.1,(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R Z3101 u92 92),(R (zp false [20,24,53] [] 0 0 (by decide)) u118 118),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 18 1 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),bk1.2.1.1.2.1.2⟩,⟨Z992,(zp true [7,14,38] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1841,(R (zp true [19,31,41] [] 0 0 (by decide)) u32 32),Z1841,Z1841⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [5,17,53] [] 0 0 (by decide)) u118 118),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R Z295 u78 78),(zb 47 1 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1160,(zp true [11,14,59] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨(R Z1994 u118 118),(R (zp true [26,31,59] [] 0 0 (by decide)) u32 32),(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨Z2815,(zp false [9,17,57] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [11,55] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1324,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1324,Z1324⟩,⟨Z2178,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Z2178,Z2178⟩,⟨(R Z2968 u62 62),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z696,(R (zp true [31,37] [32] 0 1 (by decide)) u32 32),Z696,Z696⟩,⟨(R (R Z1594 u29 29) u32 32),(zp true [14,25,26] [] 0 0 (by decide)),(R (R Z1594 u29 29) u32 32),(R (R Z1594 u29 29) u32 32)⟩,⟨bk109.1.2.2.2.1,(R (zp false [53,54] [40] 1 0 (by decide)) u118 118),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3235,(R (zp false [20,53,57] [] 0 0 (by decide)) u118 118),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z164,(zb 25 1 (by decide)),(zp false [30,39,63] [] 0 0 (by decide)),Z164⟩,⟨Z1008,(R (zp true [7,25,31] [] 0 0 (by decide)) u32 32),Z1008,Z1008⟩,⟨Z1869,(zp true [19,55,62] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨Z2648,(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),Z2648,Z2648⟩⟩,⟨⟨Z333,(zb 53 5 (by decide)),Z333,Z333⟩,⟨Z1194,(zp true [11,26,62] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z2043,(R (zp true [31,37,38] [] 0 0 (by decide)) u32 32),Z2043,Z2043⟩,⟨Z2836,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2836,Z2836⟩⟩,⟨⟨Z499,(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),Z499,Z499⟩,⟨Z1362,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u32 32) u78 78),Z1362,Z1362⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2999,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z782 16),(R (zp true [31,62] [32] 0 1 (by decide)) u32 32),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1613 93),(zp true [14,26,62] [] 0 0 (by decide)),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(zp false [3,17,51] [] 0 0 (by decide)),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,⟨(R u126 Z3291 126),(R (R (zp false [23,29,54] [] 0 0 (by decide)) u88 88) u94 94),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 3 3 (by decide)),(R (R (zp false [24,27,53] [] 0 0 (by decide)) u92 92) u118 118),bk65.1.1.2.2.1.1⟩,⟨Z923,(zp true [7,11,19] [] 0 0 (by decide)),Z923,Z923⟩,⟨Z1754,(zp true [14,38,59] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.1.1.1.2.1,(R (R (zp false [3,27,53] [] 0 0 (by decide)) u92 92) u118 118),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z189,(zb 35 1 (by decide)),Z189,Z189⟩,⟨(R u22 Z1099 22),(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨bk109.1.1.2.1.1,(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2676,(R (zp false [5,53,54] [] 0 0 (by decide)) u118 118),Z2676,Z2676⟩⟩,⟨⟨Z359,(m.conC 0 (by decide)),Z359,Z359⟩,⟨Z1278,(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),Z1278,Z1278⟩,⟨Z2067,(R (zp true [31,59,62] [] 0 0 (by decide)) u32 32),Z2067,Z2067⟩,⟨Z2858,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z2858,Z2858⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [14,59] [16] 1 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1417,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1417,Z1417⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp false [23,29] [46] 0 1 (by decide)) u88 88) u94 94),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3074,(zp false [18,33,39] [] 0 0 (by decide)),Z3074,Z3074⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 14 1 (by decide)),(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),bk65.1.2.1.2.2.1⟩,⟨Z969,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),Z969,Z969⟩,⟨bk43.1.1.2.1.2.2,(zp true [19,22,62] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.1.2.1,(zp false [5,6,54] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z244,(zb 41 1 (by decide)),Z244,Z244⟩,⟨(R u22 Z1115 22),(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1969,(R (zp true [25,47,55] [] 0 0 (by decide)) u112 112),Z1969,Z1969⟩,⟨(R Z2755 u62 62),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z383,(R (zp true [7,31] [32] 0 1 (by decide)) u32 32),Z383,Z383⟩,⟨Z1312,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1312,Z1312⟩,⟨(R Z2099 u112 112),(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨bk49.2.2.2.1.1,(zp false [17,24,57] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z618,(zp true [22,62] [32] 0 1 (by decide)),Z618,Z618⟩,⟨(R (R (R u93 Z1514 93) u94 94) u125 125),(zp true [14,19,62] [] 0 0 (by decide)),(R (R (R u93 Z1514 93) u94 94) u125 125),(R (R (R u93 Z1514 93) u94 94) u125 125)⟩,⟨(R Z2294 u112 112),(R (R (zp false [27,53] [40] 1 0 (by decide)) u92 92) u118 118),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨bk45.2.2.2.2.2.2,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 18 5 (by decide)),(R (R (zp false [29,39,53] [] 0 0 (by decide)) u94 94) u118 118),bk65.2.1.2.1.1⟩,⟨Z996,(zp true [7,14,59] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1849,(R (zp true [19,31,62] [] 0 0 (by decide)) u32 32),Z1849,Z1849⟩,⟨bk113.2.1.2.2.1,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(m.conC 10 (by decide)),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1167,(zp true [11,19,55] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z2017,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),Z2017,Z2017⟩,⟨Z2819,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z2819,Z2819⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1328,(R (zp true [13,22,55] [] 0 0 (by decide)) u78 78),Z1328,Z1328⟩,⟨Z2196,(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),Z2196,Z2196⟩,⟨(R u126 Z2978 126),(R (zp false [17,33,53] [] 0 0 (by decide)) u118 118),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [31,41] [32] 0 1 (by decide)) u32 32),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u93 Z1601 93),(zp true [14,25,38] [] 0 0 (by decide)),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3244,(R (R (zp false [23,24,53] [] 0 0 (by decide)) u88 88) u118 118),Z3244,Z3244⟩⟩⟩,⟨⟨⟨Z172,(zb 26 4 (by decide)),(R (zp false [33,53,57] [] 0 0 (by decide)) u118 118),Z172⟩,⟨Z1025,(zp true [7,26,59] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1875,(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),Z1875,Z1875⟩,⟨Z2654,(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),Z2654,Z2654⟩⟩,⟨⟨Z340,(m.conC 3 (by decide)),Z340,Z340⟩,⟨(R Z1198 u88 88),(R (zp true [11,31,41] [] 0 0 (by decide)) u32 32),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2048,(R (zp true [31,37,59] [] 0 0 (by decide)) u32 32),Z2048,Z2048⟩,⟨Z2840,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),Z2840,Z2840⟩⟩,⟨⟨(R Z506 u78 78),(zp true [14,19] [32] 0 1 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1378,(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u32 32) u78 78) u112 112),Z1378,Z1378⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [17,53] [46] 0 1 (by decide)) u118 118),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [18,23,54] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z790 16),(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1617,(R (zp true [14,31,41] [] 0 0 (by decide)) u32 32),Z1617,Z1617⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3297,(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),Z3297,Z3297⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zu 63 1 [59,55,31] (by decide)),(R (R (zp false [23,39,53] [] 0 0 (by decide)) u88 88) u118 118),(R u1 Z18 1)⟩,⟨(R (R u16 Z803 16) u32 32),(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),(R (R u16 Z803 16) u32 32),(R (R u16 Z803 16) u32 32)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(zp true [14,35,38] [] 0 0 (by decide)),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u16 Z2455 16),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z177,(zb 29 2 (by decide)),(zp false [39,54,63] [] 0 0 (by decide)),Z177⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u32 32) u112 112),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1882,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u32 32) u112 112),Z1882,Z1882⟩,⟨Z2664,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),Z2664,Z2664⟩⟩,⟨⟨Z347,(zb 55 3 (by decide)),Z347,Z347⟩,⟨Z1207,(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),Z1207,Z1207⟩,⟨Z2053,(R (zp true [31,38,59] [] 0 0 (by decide)) u32 32),Z2053,Z2053⟩,⟨Z2845,(zp false [9,30,54] [] 0 0 (by decide)),Z2845,Z2845⟩⟩,⟨⟨(R Z511 u78 78),(zp true [14,26] [32] 0 1 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1386,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1386,Z1386⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [18,53] [40] 0 0 (by decide)) u118 118),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨Z35,(zb 6 2 (by decide)),(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),Z35⟩,⟨Z933,(zp true [7,11,38] [] 0 0 (by decide)),Z933,Z933⟩,⟨Z1771,(zp true [14,41,62] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk113.1.2.1.1.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 37 2 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u22 Z1104 22),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1939,(R (zp true [25,31,41] [] 0 0 (by decide)) u32 32),Z1939,Z1939⟩,⟨Z2681,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2681,Z2681⟩⟩,⟨⟨Z365,(zb 62 1 (by decide)),Z365,Z365⟩,⟨(R u93 Z1286 93),(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2079,(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),Z2079,Z2079⟩,⟨Z2866,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z2866,Z2866⟩⟩,⟨⟨(R u16 Z577 16),(R (zp true [19,31] [32] 0 1 (by decide)) u32 32),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1428,(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),Z1428,Z1428⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3079,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z3079,Z3079⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 15 4 (by decide)),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.1⟩,⟨Z984,(zp true [7,14,19] [] 0 0 (by decide)),Z984,Z984⟩,⟨bk107.1.1.2.2.1.1,(zp true [19,25,59] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,9,30] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R u22 Z263 22),(zb 42 1 (by decide)),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1152,(R (zp true [11,14,31] [] 0 0 (by decide)) u32 32),Z1152,Z1152⟩,⟨Z1982,(zp true [25,59,62] [] 0 0 (by decide)),Z1982,Z1982⟩,⟨Z2801,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R Z402 u88 88),(zp true [11,26] [32] 0 1 (by decide)),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1317,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1317,Z1317⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [41,55,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2946,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (zp true [26,31] [16] 1 0 (by decide)) u32 32),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u22 Z1536 22),(zp true [14,22,37] [] 0 0 (by decide)),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨bk45.1.2.1.2.2.2,(R (R (zp false [29,53] [46] 0 0 (by decide)) u94 94) u118 118),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨(R u126 (R (R Z3207 u94 94) u125 125) 126),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R u126 (R (R Z3207 u94 94) u125 125) 126),(R u126 (R (R Z3207 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 22 5 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),bk65.2.1.1.1.2.1⟩,⟨Z1001,(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),Z1001,Z1001⟩,⟨Z1857,(R (zp true [19,38,47] [] 0 0 (by decide)) u112 112),Z1857,Z1857⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z323,(zb 51 0 (by decide)),Z323,Z323⟩,⟨Z1187,(R (zp true [11,25,31] [] 0 0 (by decide)) u32 32),Z1187,Z1187⟩,⟨Z2026,(R (zp true [31,35,37] [] 0 0 (by decide)) u32 32),Z2026,Z2026⟩,⟨Z2827,(R (R (zp false [9,23,53] [] 0 0 (by decide)) u88 88) u118 118),Z2827,Z2827⟩⟩,⟨⟨Z475,(R (R (zp true [13,31] [16] 1 0 (by decide)) u32 32) u78 78),Z475,Z475⟩,⟨Z1353,(R (zp true [13,25,55] [] 0 0 (by decide)) u78 78),Z1353,Z1353⟩,⟨Z2202,(zp false [9,63] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨Z2986,(zp false [17,51,57] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [31,55] [16] 0 0 (by decide)) u32 32),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1606,(R (zp true [14,26,31] [] 0 0 (by decide)) u32 32),Z1606,Z1606⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,9,20] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3262,(R (R (zp false [23,27,54] [] 0 0 (by decide)) u88 88) u92 92),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(m.conC 3 (by decide)),(R (R (zp false [23,53,54] [] 0 0 (by decide)) u88 88) u118 118),bk65.1.1.1.1.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [14,35,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.1.2.1.2.1,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z181,(zb 30 3 (by decide)),Z181,Z181⟩,⟨(R u93 Z1082 93),(zp true [7,35,37] [] 0 0 (by decide)),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1886,(R (zp true [22,35,47] [] 0 0 (by decide)) u112 112),Z1886,Z1886⟩,⟨Z2669,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),Z2669,Z2669⟩⟩,⟨⟨Z351,(m.conC 2 (by decide)),Z351,Z351⟩,⟨(R u22 Z1214 22),(zp true [11,38,41] [] 0 0 (by decide)),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2058,(R (zp true [31,41,59] [] 0 0 (by decide)) u32 32),Z2058,Z2058⟩,⟨Z2850,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z2850,Z2850⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [14,37] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1408 u92 92),(R (zp true [13,37,55] [] 0 0 (by decide)) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3047,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z3047,Z3047⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 9 3 (by decide)),(R (R (zp false [27,29,33] [] 0 0 (by decide)) u92 92) u94 94),bk1.1.2.1.2.1.1⟩,⟨Z945,(zp true [7,11,59] [] 0 0 (by decide)),Z945,Z945⟩,⟨Z1777,(zp true [14,55,59] [] 0 0 (by decide)),Z1777,Z1777⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [3,33,53] [] 0 0 (by decide)) u118 118),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 38 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u22 Z1108 22),(R (R (zp true [11,13,31] [] 0 0 (by decide)) u32 32) u78 78),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1959,(R (zp true [25,31,62] [] 0 0 (by decide)) u32 32),Z1959,Z1959⟩,⟨bk113.2.2.1.2.2.1,(R (R (zp false [6,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z369,(zb 62 5 (by decide)),Z369,Z369⟩,⟨(R u93 Z1299 93),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2087,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),Z2087,Z2087⟩,⟨Z2883,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z2883,Z2883⟩⟩,⟨⟨Z606,(zp true [22,26] [32] 0 1 (by decide)),Z606,Z606⟩,⟨(R Z1435 u32 32),(R (zp true [14,19,31] [] 0 0 (by decide)) u32 32),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨bk43.2.2.1.1.1,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3095,(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),Z3095,Z3095⟩⟩⟩,⟨⟨⟨Z87,(zb 17 4 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z87⟩,⟨Z989,(R (zp true [7,14,31] [] 0 0 (by decide)) u32 32),Z989,Z989⟩,⟨Z1833,(R (zp true [19,31,35] [] 0 0 (by decide)) u32 32),Z1833,Z1833⟩,⟨bk113.2.1.1.1.1,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z277,(zb 44 1 (by decide)),Z277,Z277⟩,⟨Z1156,(zp true [11,14,41] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z1991,(R (zp true [26,31,41] [] 0 0 (by decide)) u32 32),Z1991,Z1991⟩,⟨Z2811,(zp false [9,17,33] [] 0 0 (by decide)),Z2811,Z2811⟩⟩,⟨⟨Z406,(zp true [11,37] [32] 0 1 (by decide)),Z406,Z406⟩,⟨Z1321,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1321,Z1321⟩,⟨Z2175,(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),Z2175,Z2175⟩,⟨Z2961,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u16 Z683 16),(R (zp true [31,35] [16] 1 0 (by decide)) u32 32),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1590,(zp true [14,22,55] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨(R u45 Z2312 45),(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3220,(R (zp false [20,39,53] [] 0 0 (by decide)) u118 118),Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z160,(zb 24 0 (by decide)),(R (R (zp false [29,53,63] [] 0 0 (by decide)) u94 94) u118 118),Z160⟩,⟨Z1005,(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),Z1005,Z1005⟩,⟨Z1862,(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),Z1862,Z1862⟩,⟨Z2645,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2645,Z2645⟩⟩,⟨⟨Z330,(zb 51 4 (by decide)),Z330,Z330⟩,⟨Z1191,(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),Z1191,Z1191⟩,⟨Z2035,(R (zp true [31,35,55] [] 0 0 (by decide)) u32 32),Z2035,Z2035⟩,⟨Z2833,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),Z2833,Z2833⟩⟩,⟨⟨Z488,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),Z488,Z488⟩,⟨(R Z1358 u94 94),(R (zp true [13,26,55] [] 0 0 (by decide)) u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2206,(R (zp false [17,27] [40] 0 0 (by decide)) u92 92),Z2206,Z2206⟩,⟨(R u126 Z2990 126),(zp false [17,54,63] [] 0 0 (by decide)),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u16 Z778 16),(R (zp true [31,59] [16] 1 0 (by decide)) u32 32),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1610 93),(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3270,(R (R (zp false [23,29,39] [] 0 0 (by decide)) u88 88) u94 94),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 3 0 (by decide)),(R (zp false [23,54,63] [] 0 0 (by decide)) u88 88),bk65.1.1.1.2.2.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [59,62] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1731,(zp true [14,37,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [3,23,54] [] 0 0 (by decide)) u88 88),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z186,(zb 33 2 (by decide)),Z186,Z186⟩,⟨(R u22 Z1096 22),(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1890,(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),Z1890,Z1890⟩,⟨Z2673,(R (zp false [5,39,53] [] 0 0 (by decide)) u118 118),Z2673,Z2673⟩⟩,⟨⟨(R u16 Z355 16),(m.conC 8 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1254,(zp true [11,41,62] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2063,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u32 32) u112 112),Z2063,Z2063⟩,⟨Z2854,(zp false [17,18,51] [] 0 0 (by decide)),Z2854,Z2854⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1412,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1412,Z1412⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3067,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z3067,Z3067⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 13 3 (by decide)),(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),bk1.1.2.2.2.1.1⟩,⟨Z960,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨Z1781,(R (zp true [19,22,31] [] 0 0 (by decide)) u32 32),Z1781,Z1781⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 38 5 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u22 Z1112 22),(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1966,(R (zp true [25,37,47] [] 0 0 (by decide)) u112 112),Z1966,Z1966⟩,⟨Z2746,(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),Z2746,Z2746⟩⟩,⟨⟨(R u16 Z373 16),(zp true [7,14] [32] 0 1 (by decide)),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1309,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1309,Z1309⟩,⟨(R Z2096 u112 112),(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R (R Z2890 u88 88) u118 118),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),(R (R Z2890 u88 88) u118 118),(R (R Z2890 u88 88) u118 118)⟩⟩,⟨⟨(R Z615 u92 92),(zp true [22,37] [32] 0 1 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1504 93),(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨bk107.2.1.1.2.2.2,(R (R (zp false [27,29] [46] 0 1 (by decide)) u92 92) u94 94),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R Z3102 u92 92),(zp false [20,24,57] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 18 2 (by decide)),(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),bk1.2.1.1.1.2.2⟩,⟨Z993,(zp true [7,14,41] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1843,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u112 112),Z1843,Z1843⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,17,54] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R Z296 u86 86),(zb 47 2 (by decide)),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1161,(zp true [11,14,62] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨(R Z1995 u118 118),(R (zp true [26,31,62] [] 0 0 (by decide)) u32 32),(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨Z2816,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),Z2816,Z2816⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [11,59] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1325,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1325,Z1325⟩,⟨Z2179,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z2179,Z2179⟩,⟨(R u126 Z2973 126),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z724,(R (zp true [31,38] [16] 1 0 (by decide)) u32 32),Z724,Z724⟩,⟨(R (R Z1596 u29 29) u32 32),(R (zp true [14,25,31] [] 0 0 (by decide)) u32 32),(R (R Z1596 u29 29) u32 32),(R (R Z1596 u29 29) u32 32)⟩,⟨bk109.1.2.2.1.2,(R (zp false [53,54] [46] 0 1 (by decide)) u118 118),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3236,(R (zp false [20,53,63] [] 0 0 (by decide)) u118 118),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z165,(zb 25 5 (by decide)),(zp false [33,39,51] [] 0 0 (by decide)),Z165⟩,⟨Z1009,(R (zp true [7,25,47] [] 0 0 (by decide)) u112 112),Z1009,Z1009⟩,⟨Z1870,(R (zp true [22,25,31] [] 0 0 (by decide)) u32 32),Z1870,Z1870⟩,⟨Z2650,(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),Z2650,Z2650⟩⟩,⟨⟨Z334,(zb 54 0 (by decide)),Z334,Z334⟩,⟨(R Z1195 u88 88),(R (zp true [11,31,35] [] 0 0 (by decide)) u32 32),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2044,(R (zp true [31,37,41] [] 0 0 (by decide)) u32 32),Z2044,Z2044⟩,⟨Z2837,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Z2837,Z2837⟩⟩,⟨⟨Z500,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),Z500,Z500⟩,⟨Z1365,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u32 32) u78 78),Z1365,Z1365⟩,⟨bk43.1.2.1.2.2.1,(zp false [17,39] [40] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk43.2.2.2.2.1.2,(R (R (zp false [18,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z784 16),(zp true [35,37] [32] 0 1 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1614 93),(R (zp true [14,31,35] [] 0 0 (by decide)) u32 32),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u126 bk109.2.1.2.1.2 126),(R (zp false [3,17,53] [] 0 0 (by decide)) u118 118),(R u126 bk109.2.1.2.1.2 126),(R u126 bk109.2.1.2.1.2 126)⟩,⟨(R u126 Z3292 126),(R (R (zp false [23,29,57] [] 0 0 (by decide)) u88 88) u94 94),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 3 4 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.1.2⟩,⟨Z924,(zp true [7,11,25] [] 0 0 (by decide)),Z924,Z924⟩,⟨Z1755,(zp true [14,38,62] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z190,(zb 35 2 (by decide)),Z190,Z190⟩,⟨(R u22 Z1100 22),(zp true [7,55,59] [] 0 0 (by decide)),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨bk109.1.1.2.2.1,(R (zp true [25,26,31] [] 0 0 (by decide)) u32 32),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2677,(R (zp false [5,53,57] [] 0 0 (by decide)) u118 118),Z2677,Z2677⟩⟩,⟨⟨(R u16 Z361 16),(m.conC 1 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1279 u29 29),(zp true [11,55,59] [] 0 0 (by decide)),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2069,(zp true [35,37,38] [] 0 0 (by decide)),Z2069,Z2069⟩,⟨Z2859,(zp false [17,20,51] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [14,59] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1421,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1421,Z1421⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3075,(R (zp false [18,51,53] [] 0 0 (by decide)) u118 118),Z3075,Z3075⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 14 2 (by decide)),(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),bk65.1.2.1.1.2.2⟩,⟨Z970,(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z970,Z970⟩,⟨bk43.1.1.2.2.1.2,(R (zp true [19,25,31] [] 0 0 (by decide)) u32 32),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,9,18] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z247,(zb 41 2 (by decide)),Z247,Z247⟩,⟨Z1148,(zp true [11,14,19] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1970,(R (zp true [25,47,59] [] 0 0 (by decide)) u112 112),Z1970,Z1970⟩,⟨Z2787,(R (R (zp false [6,29,53] [] 0 0 (by decide)) u94 94) u118 118),Z2787,Z2787⟩⟩,⟨⟨Z386,(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),Z386,Z386⟩,⟨Z1313,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u32 32) u78 78),Z1313,Z1313⟩,⟨(R Z2100 u112 112),(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨bk113.2.2.2.1.2.2,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [25,31] [16] 1 0 (by decide)) u32 32),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R (R (R u93 Z1515 93) u94 94) u125 125),(zp true [14,22,25] [] 0 0 (by decide)),(R (R (R u93 Z1515 93) u94 94) u125 125),(R (R (R u93 Z1515 93) u94 94) u125 125)⟩,⟨bk45.1.2.2.2.2.1,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨bk45.2.2.2.2.2.1,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 20 1 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.2.1⟩,⟨Z997,(zp true [7,14,62] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1850,(R (zp true [19,35,47] [] 0 0 (by decide)) u112 112),Z1850,Z1850⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,18,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z300,(zb 48 1 (by decide)),Z300,Z300⟩,⟨Z1173,(zp true [11,19,59] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨Z2018,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z2018,Z2018⟩,⟨Z2820,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z2820,Z2820⟩⟩,⟨⟨Z455,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),Z455,Z455⟩,⟨Z1333,(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),Z1333,Z1333⟩,⟨Z2197,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z2197,Z2197⟩,⟨(R u126 Z2979 126),(zp false [17,39,51] [] 0 0 (by decide)),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z750,(R (R (zp true [31,47] [16] 0 0 (by decide)) u32 32) u112 112),Z750,Z750⟩,⟨(R u93 Z1602 93),(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3246,(R (R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92) u94 94),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z173,(zb 26 5 (by decide)),(R (zp false [39,51,53] [] 0 0 (by decide)) u118 118),Z173⟩,⟨Z1031,(R (zp true [7,31,35] [] 0 0 (by decide)) u32 32),Z1031,Z1031⟩,⟨Z1876,(R (zp true [22,31,35] [] 0 0 (by decide)) u32 32),Z1876,Z1876⟩,⟨Z2659,(R (zp false [5,23,63] [] 0 0 (by decide)) u88 88),Z2659,Z2659⟩⟩,⟨⟨Z341,(zb 54 5 (by decide)),Z341,Z341⟩,⟨(R Z1199 u88 88),(R (R (zp true [11,31,47] [] 0 0 (by decide)) u32 32) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2049,(R (zp true [31,37,62] [] 0 0 (by decide)) u32 32),Z2049,Z2049⟩,⟨Z2841,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R Z507 u78 78),(zp true [14,22] [32] 0 1 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1381,(R (R (zp true [13,31,55] [] 0 0 (by decide)) u32 32) u78 78),Z1381,Z1381⟩,⟨bk107.1.2.2.2.2.2,(zp false [17,63] [40] 1 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [18,23,63] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z792 16),(zp true [37,38] [32] 0 1 (by decide)),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1618,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u32 32) u112 112),Z1618,Z1618⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,18,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3299,(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),Z3299,Z3299⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (zl 63 1 [62,59,55,47,31] (by decide)) u112 112),(R (zp false [23,39,54] [] 0 0 (by decide)) u88 88),bk65.1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [41,47] [16] 1 0 (by decide)) u112 112),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R (R (R Z1675 u80 80) u88 88) u94 94),(zp true [14,35,41] [] 0 0 (by decide)),(R (R (R Z1675 u80 80) u88 88) u94 94),(R (R (R Z1675 u80 80) u88 88) u94 94)⟩,⟨Z2456,(zp false [3,20,33] [] 0 0 (by decide)),Z2456,Z2456⟩⟩,⟨⟨Z178,(zb 29 4 (by decide)),(R (zp false [51,53,54] [] 0 0 (by decide)) u118 118),Z178⟩,⟨(R (R Z1041 u88 88) u92 92),(R (zp true [7,31,55] [] 0 0 (by decide)) u32 32),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1883,(R (zp true [22,31,55] [] 0 0 (by decide)) u32 32),Z1883,Z1883⟩,⟨Z2665,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),Z2665,Z2665⟩⟩,⟨⟨Z348,(m.conC 9 (by decide)),Z348,Z348⟩,⟨Z1208,(zp true [11,37,41] [] 0 0 (by decide)),Z1208,Z1208⟩,⟨Z2054,(R (zp true [31,38,62] [] 0 0 (by decide)) u32 32),Z2054,Z2054⟩,⟨Z2846,(zp false [9,51,63] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨Z512,(R (zp true [14,31] [16] 1 0 (by decide)) u32 32),Z512,Z512⟩,⟨Z1403,(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),Z1403,Z1403⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [18,53] [40] 1 0 (by decide)) u118 118),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 6 3 (by decide)),(zp false [24,51,57] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨(R Z934 u86 86),(zp true [7,11,41] [] 0 0 (by decide)),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1772,(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),Z1772,Z1772⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [3,29,53] [] 0 0 (by decide)) u94 94) u118 118),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 37 3 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u22 Z1105 22),(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1943,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u32 32) u112 112),Z1943,Z1943⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z366,(zb 62 2 (by decide)),Z366,Z366⟩,⟨(R u93 Z1287 93),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2081,(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),Z2081,Z2081⟩,⟨Z2871,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z579,(R (zp true [19,47] [16] 1 0 (by decide)) u112 112),Z579,Z579⟩,⟨Z1429,(zp true [14,19,22] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp false [23,53] [40] 1 0 (by decide)) u88 88) u118 118),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3083,(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),Z3083,Z3083⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 17 0 (by decide)),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.2.2⟩,⟨Z985,(zp true [7,14,22] [] 0 0 (by decide)),Z985,Z985⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [19,26,31] [] 0 0 (by decide)) u32 32),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [5,9,53] [] 0 0 (by decide)) u118 118),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R u22 Z264 22),(zb 42 2 (by decide)),(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z1153,(zp true [11,14,35] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1984,(R (zp true [26,31,35] [] 0 0 (by decide)) u32 32),Z1984,Z1984⟩,⟨Z2807,(zp false [9,17,24] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (zp true [11,31] [16] 1 0 (by decide)) u32 32),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1318,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u112 112),Z1318,Z1318⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [41,59,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2949,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),Z2949,Z2949⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (zp true [26,31] [32] 0 1 (by decide)) u32 32),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1542 u29 29) u32 32) u62 62),(zp true [14,22,38] [] 0 0 (by decide)),(R (R (R Z1542 u29 29) u32 32) u62 62),(R (R (R Z1542 u29 29) u32 32) u62 62)⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp false [29,53] [46] 0 1 (by decide)) u94 94) u118 118),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R u126 (R (R (R Z3208 u94 94) u118 118) u125 125) 126),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R u126 (R (R (R Z3208 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3208 u94 94) u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 23 0 (by decide)),(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),bk65.2.1.1.1.2.2⟩,⟨Z1002,(zp true [7,19,55] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1858,(zp true [19,38,55] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [5,20,53] [] 0 0 (by decide)) u118 118),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z325,(zb 51 1 (by decide)),Z325,Z325⟩,⟨Z1188,(R (zp true [11,25,47] [] 0 0 (by decide)) u112 112),Z1188,Z1188⟩,⟨Z2029,(R (zp true [31,35,38] [] 0 0 (by decide)) u32 32),Z2029,Z2029⟩,⟨Z2828,(R (zp false [9,23,54] [] 0 0 (by decide)) u88 88),Z2828,Z2828⟩⟩,⟨⟨Z478,(R (R (zp true [13,31] [32] 0 0 (by decide)) u32 32) u78 78),Z478,Z478⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R (zp true [13,26,31] [] 0 0 (by decide)) u32 32) u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2203,(zp false [17,18] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨Z2987,(R (zp false [17,53,54] [] 0 0 (by decide)) u118 118),Z2987,Z2987⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [31,55] [16] 1 0 (by decide)) u32 32),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1607,(zp true [14,26,35] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨bk45.2.2.1.1.1,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R Z3263 u125 125),(R (R (zp false [23,27,63] [] 0 0 (by decide)) u88 88) u92 92),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 0 4 (by decide)),(R (R (zp false [23,53,57] [] 0 0 (by decide)) u88 88) u118 118),bk65.1.1.1.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [47,62] [16] 1 0 (by decide)) u112 112),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [14,37,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z182,(m.conC 5 (by decide)),Z182,Z182⟩,⟨(R u93 Z1083 93),(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1887,(R (zp true [22,37,47] [] 0 0 (by decide)) u112 112),Z1887,Z1887⟩,⟨Z2670,(R (zp false [5,29,63] [] 0 0 (by decide)) u94 94),Z2670,Z2670⟩⟩,⟨⟨Z352,(zb 59 0 (by decide)),Z352,Z352⟩,⟨(R u22 Z1217 22),(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2060,(R (zp true [31,41,62] [] 0 0 (by decide)) u32 32),Z2060,Z2060⟩,⟨Z2851,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z2851,Z2851⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [14,38] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1409 u92 92),(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3052,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z3052,Z3052⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 13 0 (by decide)),(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),bk1.1.2.1.2.2.2⟩,⟨Z957,(zp true [7,11,62] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1778,(zp true [14,55,62] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.1.1.1.1.1,(zp false [3,33,63] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 38 2 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u22 Z1109 22),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1962,(R (zp true [25,35,47] [] 0 0 (by decide)) u112 112),Z1962,Z1962⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [6,23,53] [] 0 0 (by decide)) u88 88) u118 118),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u16 Z370 16),(zp true [7,11] [32] 0 1 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1304,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),Z1304,Z1304⟩,⟨Z2088,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),Z2088,Z2088⟩,⟨(R Z2887 u118 118),(R (R (zp false [17,23,53] [] 0 0 (by decide)) u88 88) u118 118),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [22,31] [16] 1 0 (by decide)) u32 32),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1437,(zp true [14,19,35] [] 0 0 (by decide)),Z1437,Z1437⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [23,63] [40] 1 0 (by decide)) u88 88),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3099,(R (zp false [20,23,63] [] 0 0 (by decide)) u88 88),Z3099,Z3099⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 17 5 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.2.2⟩,⟨Z990,(zp true [7,14,35] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1837,(R (zp true [19,31,37] [] 0 0 (by decide)) u32 32),Z1837,Z1837⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z286,(m.conC 4 (by decide)),Z286,Z286⟩,⟨Z1157,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),Z1157,Z1157⟩,⟨(R Z1992 u118 118),(R (R (zp true [26,31,47] [] 0 0 (by decide)) u32 32) u112 112),(R Z1992 u118 118),(R Z1992 u118 118)⟩,⟨Z2812,(zp false [9,17,39] [] 0 0 (by decide)),Z2812,Z2812⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,38] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1322,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1322,Z1322⟩,⟨Z2176,(zp false [3,17] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨Z2962,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z2962,Z2962⟩⟩,⟨⟨(R u16 Z685 16),(R (zp true [31,35] [32] 0 1 (by decide)) u32 32),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1591,(zp true [14,22,59] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [39,53] [40] 1 0 (by decide)) u118 118),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3232,(R (zp false [20,51,53] [] 0 0 (by decide)) u118 118),Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z161,(zb 24 1 (by decide)),(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),Z161⟩,⟨Z1006,(zp true [7,22,55] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1863,(R (zp true [19,47,62] [] 0 0 (by decide)) u112 112),Z1863,Z1863⟩,⟨Z2646,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z2646,Z2646⟩⟩,⟨⟨Z331,(zb 51 5 (by decide)),Z331,Z331⟩,⟨Z1192,(zp true [11,26,55] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z2038,(R (zp true [31,35,59] [] 0 0 (by decide)) u32 32),Z2038,Z2038⟩,⟨Z2834,(zp false [9,24,39] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨Z489,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),Z489,Z489⟩,⟨(R (R Z1359 u92 92) u94 94),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u126 Z2991 126),(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u16 Z779 16),(R (zp true [31,59] [32] 0 1 (by decide)) u32 32),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1611 93),(zp true [14,26,55] [] 0 0 (by decide)),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk45.2.1.2.1.1,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3272,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u88 88) u94 94),Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 3 1 (by decide)),(R (R (zp false [24,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk65.1.1.2.1.1⟩,⟨(R u22 Z894 22),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1742,(zp true [14,38,41] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.1.1.2.2.2,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z187,(zb 33 4 (by decide)),Z187,Z187⟩,⟨(R u22 Z1097 22),(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨bk45.1.1.2.2.1,(R (zp true [22,47,55] [] 0 0 (by decide)) u112 112),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2674,(R (zp false [5,51,53] [] 0 0 (by decide)) u118 118),Z2674,Z2674⟩⟩,⟨⟨Z356,(zb 59 3 (by decide)),Z356,Z356⟩,⟨Z1257,(R (zp true [11,47,55] [] 0 0 (by decide)) u112 112),Z1257,Z1257⟩,⟨Z2064,(R (zp true [31,55,59] [] 0 0 (by decide)) u32 32),Z2064,Z2064⟩,⟨Z2855,(zp false [17,18,63] [] 0 0 (by decide)),Z2855,Z2855⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [14,55] [16] 1 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1415,(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),Z1415,Z1415⟩,⟨(R u107 Z2241 107),(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3070,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),Z3070,Z3070⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 13 5 (by decide)),(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),bk1.1.2.1.1.2.1⟩,⟨Z967,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u32 32) u78 78),Z967,Z967⟩,⟨Z1782,(R (zp true [19,22,47] [] 0 0 (by decide)) u112 112),Z1782,Z1782⟩,⟨bk49.1.2.2.1.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 39 4 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u22 Z1113 22),(R (zp true [11,13,55] [] 0 0 (by decide)) u78 78),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1967,(R (zp true [25,38,47] [] 0 0 (by decide)) u112 112),Z1967,Z1967⟩,⟨(R u22 Z2747 22),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R u22 Z2747 22),(R u22 Z2747 22)⟩⟩,⟨⟨Z376,(zp true [7,22] [32] 0 1 (by decide)),Z376,Z376⟩,⟨Z1310,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z1310,Z1310⟩,⟨(R Z2097 u112 112),(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R (R Z2892 u88 88) u118 118),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R (R Z2892 u88 88) u118 118),(R (R Z2892 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u93 Z1506 93),(zp true [14,19,55] [] 0 0 (by decide)),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [27,51] [40] 0 0 (by decide)) u92 92),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R Z3103 u92 92),(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 18 3 (by decide)),(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.2.2⟩,⟨Z994,(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),Z994,Z994⟩,⟨Z1844,(R (zp true [19,31,55] [] 0 0 (by decide)) u32 32),Z1844,Z1844⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(zb 47 3 (by decide)),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1164,(R (zp true [11,19,31] [] 0 0 (by decide)) u32 32),Z1164,Z1164⟩,⟨Z1996,(R (zp true [26,35,47] [] 0 0 (by decide)) u112 112),Z1996,Z1996⟩,⟨Z2817,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),Z2817,Z2817⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(zp true [11,62] [32] 0 1 (by decide)),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨Z1326,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1326,Z1326⟩,⟨Z2180,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z2180,Z2180⟩,⟨Z2975,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),Z2975,Z2975⟩⟩,⟨⟨(R u16 Z729 16),(R (zp true [31,38] [32] 0 1 (by decide)) u32 32),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1599 93),(zp true [14,25,35] [] 0 0 (by decide)),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨bk109.2.1.1.2.1,(zp false [3,5,6] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3237,(zp false [20,54,63] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z166,(zb 26 0 (by decide)),(zp false [33,39,63] [] 0 0 (by decide)),Z166⟩,⟨Z1018,(R (zp true [7,26,31] [] 0 0 (by decide)) u32 32),Z1018,Z1018⟩,⟨Z1873,(R (zp true [22,25,47] [] 0 0 (by decide)) u112 112),Z1873,Z1873⟩,⟨Z2651,(R (R (zp false [5,23,53] [] 0 0 (by decide)) u88 88) u118 118),Z2651,Z2651⟩⟩,⟨⟨Z335,(zb 54 1 (by decide)),Z335,Z335⟩,⟨(R Z1196 u88 88),(R (zp true [11,31,37] [] 0 0 (by decide)) u32 32),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2046,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u112 112),Z2046,Z2046⟩,⟨Z2838,(R (R (zp false [9,27,53] [] 0 0 (by decide)) u92 92) u118 118),Z2838,Z2838⟩⟩,⟨⟨Z501,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z501,Z501⟩,⟨Z1366,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u32 32) u78 78),Z1366,Z1366⟩,⟨bk43.2.1.1.2.1.2,(zp false [17,51] [46] 0 1 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z786 16),(zp true [35,38] [32] 0 1 (by decide)),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1615,(R (zp true [14,31,37] [] 0 0 (by decide)) u32 32),Z1615,Z1615⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨(R u126 Z3294 126),(R (R (zp false [23,29,63] [] 0 0 (by decide)) u88 88) u94 94),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 3 5 (by decide)),(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.2.2⟩,⟨(R Z930 u86 86),(zp true [7,11,26] [] 0 0 (by decide)),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1756,(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),Z1756,Z1756⟩,⟨bk113.1.1.2.2.1,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z191,(zb 35 3 (by decide)),Z191,Z191⟩,⟨(R u22 Z1101 22),(zp true [7,55,62] [] 0 0 (by decide)),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨bk109.1.1.2.1.2,(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2678,(R (zp false [5,53,63] [] 0 0 (by decide)) u118 118),Z2678,Z2678⟩⟩,⟨⟨(R u16 Z362 16),(m.conC 7 (by decide)),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u93 Z1281 93),(zp true [11,55,62] [] 0 0 (by decide)),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2072,(zp true [35,37,55] [] 0 0 (by decide)),Z2072,Z2072⟩,⟨Z2860,(R (zp false [17,20,53] [] 0 0 (by decide)) u118 118),Z2860,Z2860⟩⟩,⟨⟨Z559,(zp true [14,62] [16] 1 0 (by decide)),Z559,Z559⟩,⟨Z1422,(R (R (zp true [13,47,55] [] 0 0 (by decide)) u78 78) u112 112),Z1422,Z1422⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3076,(R (zp false [18,53,54] [] 0 0 (by decide)) u118 118),Z3076,Z3076⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 14 3 (by decide)),(R (R (zp false [27,51,53] [] 0 0 (by decide)) u92 92) u118 118),bk65.1.2.1.2.1.1⟩,⟨Z979,(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),Z979,Z979⟩,⟨bk43.1.1.2.2.1.1,(zp true [19,25,35] [] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R u22 Z255 22),(zb 41 3 (by decide)),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1149,(zp true [11,14,22] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1973,(R (zp true [25,47,62] [] 0 0 (by decide)) u112 112),Z1973,Z1973⟩,⟨Z2795,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z2795,Z2795⟩⟩,⟨⟨Z392,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z392,Z392⟩,⟨Z1314,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1314,Z1314⟩,⟨(R Z2101 u112 112),(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [25,31] [32] 0 1 (by decide)) u32 32),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R (R (R u93 Z1516 93) u94 94) u125 125),(zp true [14,22,26] [] 0 0 (by decide)),(R (R (R u93 Z1516 93) u94 94) u125 125),(R (R (R u93 Z1516 93) u94 94) u125 125)⟩,⟨bk45.1.2.2.2.1,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u126 Z3196 126),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 22 2 (by decide)),(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.1⟩,⟨Z998,(zp true [7,19,22] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1852,(zp true [19,35,55] [] 0 0 (by decide)),Z1852,Z1852⟩,⟨bk113.2.1.2.1.1,(R (zp false [5,18,53] [] 0 0 (by decide)) u118 118),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z310,(zb 48 2 (by decide)),Z310,Z310⟩,⟨Z1174,(R (zp true [11,22,31] [] 0 0 (by decide)) u32 32),Z1174,Z1174⟩,⟨Z2020,(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),Z2020,Z2020⟩,⟨Z2821,(R (zp false [9,20,53] [] 0 0 (by decide)) u118 118),Z2821,Z2821⟩⟩,⟨⟨Z459,(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),Z459,Z459⟩,⟨Z1341,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1341,Z1341⟩,⟨Z2198,(R (zp false [5,53] [40] 1 0 (by decide)) u118 118),Z2198,Z2198⟩,⟨(R u126 Z2983 126),(R (zp false [17,39,53] [] 0 0 (by decide)) u118 118),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z761,(R (R (zp true [31,47] [16] 1 0 (by decide)) u32 32) u112 112),Z761,Z761⟩,⟨Z1603,(zp true [14,25,55] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk109.1.2.1.1.2,(R (zp false [3,5,53] [] 0 0 (by decide)) u118 118),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R Z3258 u125 125),(R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨Z174,(zb 27 0 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),Z174⟩,⟨(R (R Z1036 u88 88) u92 92),(R (zp true [7,31,37] [] 0 0 (by decide)) u32 32),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1877,(R (zp true [22,31,37] [] 0 0 (by decide)) u32 32),Z1877,Z1877⟩,⟨Z2660,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2660,Z2660⟩⟩,⟨⟨Z343,(zb 55 0 (by decide)),Z343,Z343⟩,⟨(R u22 Z1202 22),(R (zp true [11,31,55] [] 0 0 (by decide)) u32 32),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2050,(R (zp true [31,38,41] [] 0 0 (by decide)) u32 32),Z2050,Z2050⟩,⟨Z2842,(R (R (zp false [9,29,53] [] 0 0 (by decide)) u94 94) u118 118),Z2842,Z2842⟩⟩,⟨⟨(R Z508 u78 78),(zp true [14,25] [16] 1 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1382,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u32 32) u78 78),Z1382,Z1382⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [18,23] [40] 1 0 (by decide)) u88 88),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z795 16),(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1623,(R (zp true [14,31,55] [] 0 0 (by decide)) u32 32),Z1623,Z1623⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [3,18,53] [] 0 0 (by decide)) u118 118),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R u126 Z3301 126),(R (R (zp false [23,33,53] [] 0 0 (by decide)) u88 88) u118 118),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
