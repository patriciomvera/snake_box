import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s32411 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 140753326932028) (lf 57349)) (node (lf 8560118009301034123400) (lf 13825064976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912455598217) (lf 9371873831031705026614) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 7010555459613533536270) (lf 1925227) (lf 1925227))) (node (node (lf 43432789811215) (lf 3449251) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174817457) (lf 9371765728147973521432) (lf 16174817457) (lf 16174817457)) (node (lf 15101206729) (lf 1080980466855444564) (lf 15101206729) (lf 15101206729)) (node (lf 13577312604388730732592) (lf 97867272781874) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 88520954912905) (lf 548908) (lf 88520954912905) (lf 88520954912905)) (node (lf 1531963) (lf 100066832859176) (lf 1531963) (lf 1531963)) (node (lf 778333) (lf 950356289807319082) (lf 778333) (lf 778333)) (node (lf 8523833403) (lf 7674701308757696561188) (lf 8523833403) (lf 8523833403))) (node (node (lf 10773348923200854310916) (lf 1008913531800387648) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1441187619047702576) (lf 131949449314348) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8929278100447367282850) (lf 7674512142180183867400) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244303) (lf 9002839867066505691184) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416805) (lf 1080966172666970128) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695947) (lf 8855337977568157040698) (lf 1695947) (lf 1695947)) (node (lf 1639370194860933164) (lf 8707628896098669903892) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10035389090457605750792) (lf 13086588944) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8929061901273685835922) (lf 1008889887468552216) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311307415701) (lf 116008006680590) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419117745) (lf 882809991307231294) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3959676955) (lf 139651063988268) (lf 3959676955) (lf 3959676955)) (node (lf 1126002723126591642) (lf 864783495485456424) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056403) (lf 1004403883784994864) (lf 2056403) (lf 2056403)) (node (lf 17181917420) (lf 8707655927592038826022) (lf 17181917420) (lf 17181917420))) (node (node (lf 12282290311) (lf 1144030866671910996) (lf 12282290311) (lf 12282290311)) (node (lf 1153027620231053472) (lf 123157785346106) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15906676933) (lf 6494001586253917896712) (lf 15906676933) (lf 15906676933)) (node (lf 3440927) (lf 8560226095687728234544) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 13355835527) (lf 13355835527)) (node (lf 11476983951) (lf 86871619387416) (lf 11476983951) (lf 11476983951)) (node (lf 100948774286038799349235726) (lf 7600959383852160712768) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503584177088541573198) (lf 1044925284241702948) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1243039678253408260) (lf 10939990040) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 101717107859607) (lf 86869472018462) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827033) (lf 116012436684880) (lf 1827033) (lf 1827033)) (node (lf 66528306045013) (lf 6494001601647080685604) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10551960982613777367054) (lf 16107462768) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216705567) (lf 15033172012) (lf 69823216705567) (lf 69823216705567)) (node (lf 12986944728738600517712) (lf 140752455073840) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881518900173848766) (lf 792726996932493354) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 26940786647049) (lf 756691601501437968) (lf 26940786647049) (lf 26940786647049)) (node (lf 15369674949) (lf 139651399532616) (lf 15369674949) (lf 15369674949)) (node (lf 15638257831) (lf 7674674271766769500168) (lf 15638257831) (lf 15638257831)) (node (lf 3162411) (lf 882806686598266936) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79791760605869320014209030) (lf 3211631) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 35737416605737) (lf 100065759117336) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750412361) (lf 1144019866925072448) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911055) (lf 882798996190953514) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671546503) (lf 10940039198) (lf 10671546503) (lf 10671546503)) (node (lf 35737953443865) (lf 7084387480700872769566) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973385289) (lf 116009483075620) (lf 5973385289) (lf 5973385289)) (node (lf 17114783975) (lf 7674638258362913259556) (lf 17114783975) (lf 17114783975))) (node (node (lf 15100813465) (lf 1144021519950659638) (lf 15100813465) (lf 15100813465)) (node (lf 140200551866551) (lf 1008908577555300396) (lf 140200551866551) (lf 140200551866551)) (node (lf 106994141370981130044981282) (lf 950373883335802942) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3252619) (lf 1062942977796046890) (lf 3252619) (lf 3252619))) (node (node (lf 128105521160359) (lf 92367030124560) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874311) (lf 7379535399074901999670) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751456828358694338600) (lf 9002947931467330224136) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359031) (lf 936856480001851452) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 90119) (lf 3260741) (lf 8707800055974254477374) (lf 90119)) (node (lf 10994736881380184383522) (lf 983056) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 119311039013001) (lf 1008906380142968886) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040960235) (lf 1044913185855340558) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961593097067841052678) (lf 3187075) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 11289668611578869858322) (lf 8264979098121896673304) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1080987069898670280) (lf 1144046255204139120) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419363561) (lf 855785095008075832) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 119309428007061) (lf 102265520603180) (lf 119309428007061) (lf 119309428007061)) (node (lf 33539064487963) (lf 113260972589096) (lf 33539064487963) (lf 33539064487963)) (node (lf 761883) (lf 116009885728810) (lf 761883) (lf 761883)) (node (lf 2056379) (lf 8707745998485074772004) (lf 2056379) (lf 2056379))) (node (node (lf 125355601207458) (lf 954873085252239432) (lf 125355601207458) (lf 125355601207458)) (node (lf 106115691389089) (lf 105565330604086) (lf 106115691389089) (lf 106115691389089)) (node (lf 7047258181) (lf 87970057519112) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 936845484885508144) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630814725) (lf 3473751) (lf 4630814725) (lf 4630814725)) (node (lf 11068532865974057410602) (lf 954868679756480528) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1712331) (lf 8265069188806141919290) (lf 1712331) (lf 1712331)) (node (lf 1941739) (lf 936830091722719252) (lf 1941739) (lf 1941739))) (node (node (lf 3422724115) (lf 107214866432016) (lf 3422724115) (lf 3422724115)) (node (lf 34638441930791) (lf 7084306415907579953182) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098997070630109332) (lf 950352989795991572) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9445818464106941382832) (lf 140750240350270) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10671579283) (lf 13087752250) (lf 10671579283) (lf 10671579283)) (node (lf 1423172670715281452) (lf 900812292504485928) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 2056347) (lf 950367285326413872) (lf 2056347) (lf 2056347)) (node (lf 14093884496544902529118) (lf 8707691956389057855526) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1384489) (lf 131954482544752) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 109964048269376) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 8707610875103090622472) (lf 15369543845) (lf 15369543845)) (node (lf 3178789) (lf 8707908134668730171440) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122313) (lf 3342691) (lf 1122313) (lf 1122313)) (node (lf 16040419471) (lf 8855193843688383250456) (lf 16040419471) (lf 16040419471)) (node (lf 114912858300615) (lf 900825486644019264) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194347) (lf 765703206855852070) (lf 16175194347) (lf 16175194347))) (node (node (lf 116558434312338) (lf 837759151089598488) (lf 116558434312338) (lf 116558434312338)) (node (lf 9076653869361651925158) (lf 105563719991326) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728711) (lf 129757338665068) (lf 1728711) (lf 1728711)) (node (lf 16443547861) (lf 8560036937906308562980) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191075032088930599054) (lf 1335416) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691405495) (lf 837769590141796396) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401457315920) (lf 116011630624828) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17249067201) (lf 8560081977201117233194) (lf 17249067201) (lf 17249067201))) (node (node (lf 57727112224777) (lf 864777994168942608) (lf 57727112224777) (lf 57727112224777)) (node (lf 6912860231) (lf 13825409102) (lf 6912860231) (lf 6912860231)) (node (lf 15503777959) (lf 882780298319200264) (lf 15503777959) (lf 15503777959)) (node (lf 3326251) (lf 1071957873766400056) (lf 3326251) (lf 3326251)))) (node (node (node (lf 110512261111943) (lf 3441009) (lf 110512261111943) (lf 110512261111943)) (node (lf 62126769446957) (lf 113259898847256) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750412305) (lf 8265096218100487585864) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856946281) (lf 1071950180540858410) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1253401) (lf 878304192522305566) (lf 1253401) (lf 1253401)) (node (lf 11511056563710617518104) (lf 7600923336363444011038) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 8120967257) (lf 950367284521107492) (lf 8120967257) (lf 8120967257)) (node (lf 66528440393785) (lf 828752495416639524) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 303139) (lf 954870335869190202) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 1080973869248479276) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 140750642372676) (lf 1876163) (lf 1876163)) (node (lf 3318163) (lf 7674728333653995716650) (lf 3318163) (lf 3318163))) (node (node (lf 128104984289445) (lf 102258474057744) (lf 128104984289445) (lf 128104984289445)) (node (lf 57730333745221) (lf 837769594302578742) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789404841) (lf 801728704132038670) (lf 132506789404841) (lf 132506789404841)) (node (lf 3277113) (lf 1098986069003108412) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375433) (lf 8707800059272789360708) (lf 77978150488493595035746308)) (node (lf 128655344099490) (lf 900819985864507408) (lf 128655344099490) (lf 128655344099490)) (node (lf 7969930299079227113608) (lf 1144014369366933558) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846282987) (lf 8560226076996030562318) (lf 16846282987) (lf 16846282987))) (node (node (lf 13892837519) (lf 3383707) (lf 13892837519) (lf 13892837519)) (node (lf 102816619585683) (lf 8855337958876459368472) (lf 102816619585683) (lf 102816619585683)) (node (lf 1990867) (lf 950373879711924232) (lf 1990867) (lf 1990867)) (node (lf 141303419363505) (lf 104464342564924) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7969714099905612644488) (lf 116561319460908) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015911211163) (lf 11275272232) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007691) (lf 950373881993625642) (lf 1007691) (lf 1007691)) (node (lf 16846315707) (lf 1153035864822644772) (lf 16846315707) (lf 16846315707))) (node (node (lf 10847144912192706764834) (lf 109964249989192) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 141300197744801) (lf 123157516910646) (lf 141300197744801) (lf 141300197744801)) (node (lf 7852564549) (lf 140748226887688) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 1098975073886765104) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (node (lf 16040468651) (lf 1080973869248479248) (lf 16040468651) (lf 16040468651)) (node (lf 15906513093) (lf 8855392020763685584954) (lf 15906513093) (lf 15906513093)) (node (lf 1941733) (lf 7674701299961603538964) (lf 1941733) (lf 1941733))) (node (node (lf 12013723795) (lf 123158389325840) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 10603560990) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974937) (lf 116009886548010) (lf 974937) (lf 974937)) (node (lf 7986896947) (lf 1071971071261786192) (lf 7986896947) (lf 7986896947))) (node (node (lf 1319067) (lf 13423370312) (lf 1319067) (lf 1319067)) (node (lf 35738356244535) (lf 927833890268758056) (lf 35738356244535) (lf 35738356244535)) (node (lf 778319) (lf 1044951123838697520) (lf 778319) (lf 778319)) (node (lf 115457101795695841518534718) (lf 1044926379994873894) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 57727112241189) (lf 139646433427523) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663171) (lf 131954281152576) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 792708305234821128) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 9003074054247129382960) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40133852209157) (lf 3309929) (lf 40133852209157) (lf 40133852209157)) (node (lf 16040583311) (lf 837753097467297816) (lf 16040583311) (lf 16040583311)) (node (lf 131405532717199) (lf 8855365002464456196160) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735759) (lf 855775199403425830) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2080563219) (lf 1008913529116033048) (lf 2080563219) (lf 2080563219)) (node (lf 9076653868811560468630) (lf 123155906297886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023647) (lf 17181597856) (lf 2023647) (lf 2023647)) (node (lf 8523817079) (lf 7010528450110397169700) (lf 8523817079) (lf 8523817079))) (node (node (lf 8191210140077751713934) (lf 17047249022) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575607) (lf 1008906378532012076) (lf 12953575607) (lf 12953575607)) (node (lf 1013431976446263456) (lf 129756532932668) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 17248952513) (lf 1153018273038991402) (lf 17248952513) (lf 17248952513))) (node (node (lf 97318121824421) (lf 1144001175226662928) (lf 97318121824421) (lf 97318121824421)) (node (lf 15503794375) (lf 139652204838996) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642341) (lf 1071931485487333384) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211569) (lf 1153035866164822072) (lf 3211569) (lf 3211569)))) (node (node (node (lf 109962438189190) (lf 3178869) (lf 109962438189190) (lf 109962438189190)) (node (lf 62125695639569) (lf 10201530392) (lf 62125695639569) (lf 62125695639569)) (node (lf 62127843385361) (lf 9372026963314640552008) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856913457) (lf 828759099197292592) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10330573011789929414664) (lf 1008913529518686238) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115288719513) (lf 900806794946347038) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120901657) (lf 1062972118612672548) (lf 8120901657) (lf 8120901657)) (node (lf 13872496543863466164280) (lf 8707691955289546227748) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1351843) (lf 102265521111098) (lf 1351843) (lf 1351843)) (node (lf 9371810785588751548574) (lf 113257751363628) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1892547) (lf 1099008066416705644) (lf 1892547) (lf 1892547)) (node (lf 3514795) (lf 8707908131370195288106) (lf 3514795) (lf 3514795))) (node (node (lf 101716705222793) (lf 123151745122320) (lf 101716705222793) (lf 101716705222793)) (node (lf 99135754527527676485877828) (lf 9371810780636921724982) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108474212521) (lf 1044923084010487822) (lf 128108474212521) (lf 128108474212521)) (node (lf 3277117) (lf 1071971067906097212) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1335443) (lf 3440975) (lf 8781713142954398154832) (lf 1335443)) (node (lf 33538124898341) (lf 100063611633680) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443753096) (lf 864793391090106426) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15772246187) (lf 738671706776043540) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398543) (lf 3539327) (lf 44533509398543) (lf 44533509398543)) (node (lf 837769598262853778) (lf 9371873814539030609944) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102762974726248130400632900) (lf 950352989393338382) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057660081) (lf 129753110380604) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7969822190145161560200) (lf 8053424163) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 855786745484361882) (lf 837761897721184296) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827019) (lf 1098994318964588586) (lf 1827019) (lf 1827019)) (node (lf 16846332141) (lf 765703200144965670) (lf 16846332141) (lf 16846332141))) (node (node (lf 12282306727) (lf 1008922877850550356) (lf 12282306727) (lf 12282306727)) (node (lf 141300197630113) (lf 105565599039546) (lf 141300197630113) (lf 141300197630113)) (node (lf 16443580645) (lf 7231862342004387381256) (lf 16443580645) (lf 16443580645)) (node (lf 3473689) (lf 1153025970023153712) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 10134560903) (lf 10134560903)) (node (lf 12819243151) (lf 116556286296080) (lf 12819243151) (lf 12819243151)) (node (lf 129756332376260) (lf 1008908579166224442) (lf 129756332376260) (lf 129756332376260)) (node (lf 69826438324303) (lf 828752502127525924) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46730922074131) (lf 878288798956634136) (lf 46730922074131) (lf 46730922074131)) (node (lf 101717107957927) (lf 927828389891768350) (lf 101717107957927) (lf 101717107957927)) (node (lf 581655) (lf 14161281084) (lf 581655) (lf 581655)) (node (lf 16846315699) (lf 140753058922600) (lf 16846315699) (lf 16846315699))) (node (node (lf 1302559) (lf 14228676692) (lf 1302559) (lf 1302559)) (node (lf 69823350956087) (lf 12885426220) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827023) (lf 1071972721602969648) (lf 1827023) (lf 1827023)) (node (lf 141304358887615) (lf 140748628918310) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 31338833174537) (lf 819738698689216528) (lf 31338833174537) (lf 31338833174537)) (node (lf 11953940565910645915652) (lf 116561655005256) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6912794663) (lf 8707655911099364409352) (lf 6912794663) (lf 6912794663)) (node (lf 3227943) (lf 1062947375842558002) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40134926082057) (lf 3244397) (lf 40134926082057) (lf 40134926082057)) (node (lf 1071961176731369614) (lf 1008889885857513496) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8781650092566125297806) (lf 954868682172563520) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718443) (lf 801734202898137130) (lf 17114718443) (lf 17114718443))) (node (node (lf 10268893319) (lf 1144021517937393688) (lf 10268893319) (lf 10268893319)) (node (lf 66524816023607) (lf 6863008537417445982238) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023575) (lf 1004396186398179364) (lf 2023575) (lf 2023575)) (node (lf 8523800679) (lf 6789194542823244169252) (lf 8523800679) (lf 8523800679))) (node (node (lf 106113677910169) (lf 927841584031383587) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114341567) (lf 864793387331960876) (lf 17114341567) (lf 17114341567)) (node (lf 876645) (lf 17180549180) (lf 876645) (lf 876645)) (node (lf 3162371) (lf 855777391849996330) (lf 3162371) (lf 3162371))) (node (node (lf 101716705222823) (lf 900812289282998288) (lf 101716705222823) (lf 101716705222823)) (node (lf 8486430125394151096454) (lf 16107110512) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129453998121) (lf 7674728314962298044424) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162419) (lf 1044939574134423612) (lf 3162419) (lf 3162419)))) (node (node (node (lf 5033287691) (lf 3252619) (lf 5033287691) (lf 5033287691)) (node (lf 11216124826914660876304) (lf 7600878297068635340824) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 15101206735) (lf 9371900865823608832078) (lf 15101206735) (lf 15101206735)) (node (lf 62129722499121) (lf 936845490254381104) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10330573028832560971784) (lf 11275624488) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105565532897448) (lf 9372026940224896368670) (lf 105565532897448) (lf 105565532897448)) (node (lf 15101272265) (lf 950356289538883622) (lf 15101272265) (lf 15101272265)) (node (lf 13872496542763149099064) (lf 1044925280483246116) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10773096719422698307588) (lf 900825489529700416) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 35738356228145) (lf 1144030862041055276) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925283) (lf 639585917903945736) (lf 1925283) (lf 1925283)) (node (lf 3227913) (lf 828759092486406192) (lf 3227913) (lf 3227913))) (node (node (lf 6789194545579406164104) (lf 12214255632) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595147973) (lf 7822347328837284118582) (lf 128106595147973) (lf 128106595147973)) (node (lf 8855486620552901755048) (lf 7674584203072756809742) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440961) (lf 1099005860212703292) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 140753461166140) (lf 90117)) (node (lf 8560118009301034107016) (lf 14227767312) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107668906181) (lf 8855392018564662329398) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 8707655914397899292686) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961376916589078724614) (lf 3473785) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 132504104607913) (lf 7379535382582227583000) (lf 132504104607913) (lf 132504104607913)) (node (lf 16174948553) (lf 9372026969911710318676) (lf 16174948553) (lf 16174948553)) (node (lf 132507192107241) (lf 855781796473192498) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 101715631349909) (lf 1597484) (lf 101715631349909) (lf 101715631349909)) (node (lf 34638710399027) (lf 102265856147496) (lf 34638710399027) (lf 34638710399027)) (node (lf 761939) (lf 1004399485335765034) (lf 761939) (lf 761939)) (node (lf 2089211) (lf 8707718976887310499876) (lf 2089211) (lf 2089211))) (node (node (lf 11275640994) (lf 1080971125838446656) (lf 11275640994) (lf 11275640994)) (node (lf 1441187619047669808) (lf 1144046255204073516) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876069) (lf 738678308946083848) (lf 1876069) (lf 1876069)) (node (lf 3293455) (lf 1153022671488221232) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 4630585349) (lf 4630585349)) (node (lf 59927477755949) (lf 1144016568389681168) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925323) (lf 900822188109135930) (lf 1925323) (lf 1925323)) (node (lf 1639371844329701420) (lf 792714902304587796) (lf 1639371844329701420) (lf 1639371844329701420))) (node (node (lf 1225023082331250696) (lf 1335312) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 1499191) (lf 1080947481506611224) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 950373880114577422) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818464107210014896) (lf 936853186835775550) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1302683) (lf 12215148598) (lf 1302683) (lf 1302683)) (node (lf 9224227823600260169882) (lf 7600959370658021179432) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728667) (lf 116010288382000) (lf 1728667) (lf 1728667)) (node (lf 16779215084) (lf 801731997163995174) (lf 16779215084) (lf 16779215084))) (node (node (lf 15503646887) (lf 1080987068958376032) (lf 15503646887) (lf 15503646887)) (node (lf 9445602264933327044768) (lf 131953878499386) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15906676901) (lf 747672308961034248) (lf 15906676901) (lf 15906676901)) (node (lf 3473695) (lf 8707800048277673082928) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 11208417415) (lf 11208417415)) (node (lf 16040419495) (lf 7379409281792660979736) (lf 16040419495) (lf 16040419495)) (node (lf 100949364644900102929465358) (lf 7822320312737077985344) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503584177088541540430) (lf 1062939682751217700) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 10268876947) (lf 13087473688) (lf 10268876947) (lf 10268876947)) (node (lf 135802102669479) (lf 1144001175226777630) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777863) (lf 122609506451536) (lf 1777863) (lf 1777863)) (node (lf 1675403390463279188) (lf 6789149506826970382372) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 86441664369572064459407374) (lf 16107044931) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216672799) (lf 16107044908) (lf 69823216672799) (lf 69823216672799)) (node (lf 12986944728738600517712) (lf 116010825252920) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9408965512754617893054) (lf 7010555475006696325162) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 57727649128485) (lf 86864371630096) (lf 57727649128485) (lf 57727649128485)) (node (lf 1026937276696404162) (lf 116562057658446) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040911047) (lf 8707691939896383438856) (lf 16040911047) (lf 16040911047)) (node (lf 3195179) (lf 936849882932019256) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79791760605869320014209028) (lf 3285391) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 26941055115281) (lf 102264782405656) (lf 26941055115281) (lf 26941055115281)) (node (lf 62127843434569) (lf 7822347338732888768584) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718415) (lf 936842191719497770) (lf 17114718415) (lf 17114718415))) (node (node (lf 12282224791) (lf 13087522846) (lf 12282224791) (lf 12282224791)) (node (lf 66524816023593) (lf 7379535385880762466334) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120901717) (lf 90166329311268) (lf 8120901717) (lf 8120901717)) (node (lf 17114783927) (lf 8560081973902582349860) (lf 17114783927) (lf 17114783927))) (node (node (lf 15101075617) (lf 878307492936286266) (lf 15101075617) (lf 15101075617)) (node (lf 12819325087) (lf 1080966172666970156) (lf 12819325087) (lf 12819325087)) (node (lf 1892581) (lf 140751649882174) (lf 1892581) (lf 1892581)) (node (lf 3260675) (lf 1098971775351881770) (lf 3260675) (lf 3260675))) (node (node (lf 128104447402121) (lf 1144006672784883728) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259986953) (lf 7600896327959819272246) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487591464) (lf 1153035862943596552) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3424567) (lf 1044942872669356092) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155655) (lf 3293509) (lf 8781587032269226901566) (lf 155655)) (node (lf 10994736873683535806474) (lf 17046683664) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128107132035209) (lf 9371954895824997842998) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846266603) (lf 1062927584633257998) (lf 16846266603) (lf 16846266603))) (node (node (lf 9961593097067773902854) (lf 3219847) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11289920815357227327522) (lf 837753101628162072) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 696403) (lf 950352988990685192) (lf 696403) (lf 696403)) (node (lf 132507192074449) (lf 1044936279357980728) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 101715631349897) (lf 107214866432044) (lf 101715631349897) (lf 101715631349897)) (node (lf 67624059232307) (lf 116559507521576) (lf 67624059232307) (lf 67624059232307)) (node (lf 680011) (lf 122606955495466) (lf 680011) (lf 680011)) (node (lf 17114816755) (lf 8560226089090658467876) (lf 17114816755) (lf 17114816755))) (node (node (lf 15302172834) (lf 1008916280780783688) (lf 15302172834) (lf 15302172834)) (node (lf 141300197744825) (lf 109963377180726) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258149) (lf 855771899257929736) (lf 7047258149) (lf 7047258149)) (node (lf 3178773) (lf 1044931877553012784) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1105927) (lf 3490135) (lf 1105927) (lf 1105927)) (node (lf 11879669927) (lf 1008911876090232848) (lf 11879669927) (lf 11879669927)) (node (lf 15906463941) (lf 8855364999165921312826) (lf 15906463941) (lf 15906463941)) (node (lf 16175177957) (lf 1044916484390223892) (lf 16175177957) (lf 16175177957))) (node (node (lf 3422740499) (lf 105564055535632) (lf 3422740499) (lf 3422740499)) (node (lf 31339772698647) (lf 7379454321087469649950) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098995421161226388) (lf 950356288330924052) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445818463007429755056) (lf 1062957274937262148) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12550660251) (lf 12886237248) (lf 12550660251) (lf 12550660251)) (node (lf 173727132655674) (lf 9371846801737359360040) (lf 173727132655674) (lf 173727132655674)) (node (lf 1126021966727823514) (lf 1004410480854859824) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 14093884496544902398014) (lf 855775192826740774) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 26940786663461) (lf 1144046259834699888) (lf 26940786663461) (lf 26940786663461)) (node (lf 581699) (lf 113262583201856) (lf 581699) (lf 581699)) (node (lf 9003074085041038983332) (lf 765686707470549000) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195173) (lf 8781695110963702595632) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13745036271623) (lf 3178857) (lf 13745036271623) (lf 13745036271623)) (node (lf 12819161231) (lf 756688308335345688) (lf 12819161231) (lf 12819161231)) (node (lf 131405666967755) (lf 9371846814931498893376) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735783) (lf 792724804620124198) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1237015) (lf 878304192119652376) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 109961766567966) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023635) (lf 130856044986478) (lf 2023635) (lf 2023635)) (node (lf 134706416615636) (lf 6494019616045590200356) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 8191210140627843104918) (lf 983107) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575611) (lf 900819985864507436) (lf 12953575611) (lf 12953575611)) (node (lf 141302345441441) (lf 116012436029500) (lf 141302345441441) (lf 141302345441441)) (node (lf 141304358904001) (lf 8707655929791062081578) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 31339370061833) (lf 900806791724777488) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302181895) (lf 139651802185806) (lf 5302181895) (lf 5302181895)) (node (lf 9076870068535266164902) (lf 936823494652952584) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391789) (lf 140749836877880) (lf 3391789) (lf 3391789)))) (node (node (node (lf 110512261243017) (lf 3457393) (lf 110512261243017) (lf 110512261243017)) (node (lf 62125695672337) (lf 116558433779736) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843434513) (lf 8855392028460266979400) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856946257) (lf 1098971778305130538) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 31337759301641) (lf 878307491057238046) (lf 31337759301641) (lf 31337759301641)) (node (lf 11511308769138242404392) (lf 8855301933377975222302) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 6510288921) (lf 950373881590972452) (lf 6510288921) (lf 6510288921)) (node (lf 66528440295481) (lf 7010591500505180471332) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 319523) (lf 1008913531397734458) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 109959216431148) (lf 17114325175) (lf 17114325175)) (node (lf 1876131) (lf 1071979320820219984) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 8560226092389193351210) (lf 3350935) (lf 3350935))) (node (node (lf 101716168319113) (lf 109955994976272) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166948361) (lf 9371783759039157452854) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108608430249) (lf 828750301896310798) (lf 128108608430249) (lf 128108608430249)) (node (lf 3178813) (lf 140750642249788) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1204359) (lf 3424585) (lf 8707908152260916215888) (lf 1204359)) (node (lf 26941055131685) (lf 927841584031383568) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560226109437932765320) (lf 7379562422871689527354) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 8707800029585975410702) (lf 16040943819) (lf 16040943819))) (node (node (lf 113260302033030) (lf 3441023) (lf 113260302033030) (lf 113260302033030)) (node (lf 133603213631667) (lf 900803496411463704) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728659) (lf 936823495659749384) (lf 1728659) (lf 1728659)) (node (lf 141303419347177) (lf 107762877497404) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7969822190145161576596) (lf 123156241842220) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 138001528610987) (lf 139649252048936) (lf 138001528610987) (lf 138001528610987)) (node (lf 614427) (lf 1044951123436044330) (lf 614427) (lf 614427)) (node (lf 16846250171) (lf 8707908128071660404772) (lf 16846250171) (lf 16846250171))) (node (node (lf 10847144904496058220550) (lf 1144024267454660680) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 106115288670369) (lf 131953610063926) (lf 106115288670369) (lf 106115288670369)) (node (lf 7852564517) (lf 6125057697579801018376) (lf 7852564517) (lf 7852564517)) (node (lf 3375385) (lf 140749300006960) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617434119) (lf 3375457) (lf 2617434119) (lf 2617434119)) (node (lf 12819243175) (lf 109959216431120) (lf 12819243175) (lf 12819243175)) (node (lf 1712325) (lf 954865383637680186) (lf 1712325) (lf 1712325)) (node (lf 1957999) (lf 747687708834709540) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 131954482479120) (lf 12013756563) (lf 12013756563)) (node (lf 93696104703966975552176150) (lf 819741997224263710) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 729111) (lf 116010289201200) (lf 729111) (lf 729111)) (node (lf 16577896691) (lf 140751448309840) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269909) (lf 13825761358) (lf 1269909) (lf 1269909)) (node (lf 35738356244511) (lf 954855488033030184) (lf 35738356244511) (lf 35738356244511)) (node (lf 1040479) (lf 1044957720908464176) (lf 1040479) (lf 1040479)) (node (lf 141304358985975) (lf 1062940778772791334) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 31339370061863) (lf 139651063988344) (lf 31339370061863) (lf 31339370061863)) (node (lf 1613893) (lf 12885884992) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 7231916385199915925512) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 1153051258790969392) (lf 3326245) (lf 3326245)))) (node (node (node (lf 22541666230281) (lf 3342697) (lf 22541666230281) (lf 22541666230281)) (node (lf 855780697633505422) (lf 900803493190008856) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 131405532684431) (lf 927847084408291392) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114734831) (lf 1044926383753330726) (lf 17114734831) (lf 17114734831))) (node (node (lf 3691241495) (lf 1080971123154092056) (lf 3691241495) (lf 3691241495)) (node (lf 1515577) (lf 131951999451166) (lf 1515577) (lf 1515577)) (node (lf 1826967) (lf 17181179999) (lf 1826967) (lf 1826967)) (node (lf 8121147447) (lf 7674611236765148987428) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805829785) (lf 878304194132918326) (lf 10805829785) (lf 10805829785)) (node (lf 106115691372703) (lf 1080963973643681836) (lf 106115691372703) (lf 106115691372703)) (node (lf 1153045214564909216) (lf 129749620613180) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17248821441) (lf 8707664936990316838954) (lf 17248821441) (lf 17248821441))) (node (node (lf 101716168335525) (lf 11274616848) (lf 101716168335525) (lf 101716168335525)) (node (lf 13490512007) (lf 131956428636256) (lf 13490512007) (lf 13490512007)) (node (lf 62129454227529) (lf 1098953083654209544) (lf 62129454227529) (lf 62129454227529)) (node (lf 3244337) (lf 8707908139066776682552) (lf 3244337) (lf 3244337)))) (node (node (node (lf 900812294652502150) (lf 3195253) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 62126769446929) (lf 139648178307096) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192721) (lf 1144024264971583560) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856716849) (lf 96767761154096) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10330573028832560988180) (lf 1080971123556745246) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 101717107875993) (lf 927828392710619166) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101272277) (lf 140751649669156) (lf 15101272277) (lf 15101272277)) (node (lf 13872496543863466033208) (lf 855774093315112996) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1368227) (lf 102262634995770) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 1008922871206674476) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 140753327874156) (lf 1892515) (lf 1892515)) (node (lf 3547567) (lf 9003074050948594499626) (lf 3547567) (lf 3547567))) (node (node (lf 128105521225897) (lf 131948911886352) (lf 128105521225897) (lf 128105521225897)) (node (lf 99135164195684672269221896) (lf 7822320307239519846454) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789159081) (lf 1062937482520002574) (lf 132506789159081) (lf 132506789159081)) (node (lf 3277119) (lf 140751447654460) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1597587) (lf 3457359) (lf 1153051260938453072) (lf 1597587)) (node (lf 59926403964965) (lf 1144014369366392848) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 9371810782835944980538) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 747678906030800916) (lf 1941613) (lf 1941613))) (node (node (lf 44533509398537) (lf 107212584452112) (lf 44533509398537) (lf 44533509398537)) (node (lf 1089973376620322978) (lf 8265096191712208519192) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102762089264516544363790356) (lf 950356287928270862) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419314385) (lf 130852622024764) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1269787) (lf 10939727916) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078634) (lf 7379562412976084877352) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056415) (lf 140751649718314) (lf 2056415) (lf 2056415)) (node (lf 17248985325) (lf 6789194543922755797030) (lf 17248985325) (lf 17248985325))) (node (node (lf 11342766215) (lf 1080980471888609364) (lf 11342766215) (lf 11342766215)) (node (lf 869299194036617376) (lf 109963645616186) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15638241477) (lf 7674584199774221926408) (lf 15638241477) (lf 15638241477)) (node (lf 3490073) (lf 7674728336952530599984) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 11208302727) (lf 11208302727)) (node (lf 16040583345) (lf 1144037459110920208) (lf 16040583345) (lf 16040583345)) (node (lf 1695823) (lf 1080966173204283450) (lf 1695823) (lf 1695823)) (node (lf 69826438291535) (lf 90170691387428) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46730922074117) (lf 878294296514854936) (lf 46730922074117) (lf 46730922074117)) (node (lf 101717107957911) (lf 954849988058644510) (lf 101717107957911) (lf 101717107957911)) (node (lf 974871) (lf 14966587452) (lf 974871) (lf 974871)) (node (lf 9224480056519836713138) (lf 1071986464424575084) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960965571011592206) (lf 15033720928) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823350956063) (lf 13422362668) (lf 69823350956063) (lf 69823350956063)) (node (lf 2089183) (lf 1071979318672736304) (lf 2089183) (lf 2089183)) (node (lf 9445881521099734106334) (lf 8707800042780114944038) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 57728185999399) (lf 900803493189845008) (lf 57728185999399) (lf 57728185999399)) (node (lf 14295834821) (lf 123158724870216) (lf 14295834821) (lf 14295834821)) (node (lf 16040927463) (lf 801715504489578504) (lf 16040927463) (lf 16040927463)) (node (lf 3260711) (lf 140749434224690) (lf 3260711) (lf 3260711)))) (node (node (node (lf 79790579942186610048679940) (lf 3309933) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1071961176731336846) (lf 1080947480969183256) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8781650092566125265038) (lf 8855446067257749012544) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943823) (lf 828755800662409258) (lf 16040943823) (lf 16040943823))) (node (node (lf 12282175639) (lf 878294296917508126) (lf 12282175639) (lf 12282175639)) (node (lf 31339772715033) (lf 7084369466302363254814) (lf 31339772715033) (lf 31339772715033)) (node (lf 9076798002143725928598) (lf 950356289404665892) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523800631) (lf 792723698397610020) (lf 8523800631) (lf 8523800631))) (node (node (lf 123705863954585) (lf 927841584031490102) (lf 123705863954585) (lf 123705863954585)) (node (lf 140200686117023) (lf 900822184887795756) (lf 140200686117023) (lf 140200686117023)) (node (lf 876647) (lf 17181597756) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 882798990016872490) (lf 3187075) (lf 3187075))) (node (node (lf 97318121824393) (lf 927833887449874448) (lf 97318121824393) (lf 97318121824393)) (node (lf 1646665) (lf 139654083887216) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 8560226073697495678984) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195187) (lf 1062953972912341052) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1171471) (lf 3375481) (lf 1171471) (lf 1171471)) (node (lf 11216124835161333628944) (lf 7822239225953552613400) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 16174948559) (lf 1080977168320561230) (lf 16174948559) (lf 16174948559)) (node (lf 62129454063665) (lf 1044931881311469616) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 101715094462613) (lf 1144021519011135528) (lf 101715094462613) (lf 101715094462613)) (node (lf 105565532897432) (lf 11274649640) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101272217) (lf 116009617293350) (lf 15101272217) (lf 15101272217)) (node (lf 2056315) (lf 1062939679261163556) (lf 2056315) (lf 2056315))) (node (node (lf 10773348923201055662114) (lf 900827140743299136) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 35738222010417) (lf 1080987063388209196) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990851) (lf 7674485120582419595272) (lf 1990851) (lf 1990851)) (node (lf 3293449) (lf 7674674293757002055728) (lf 3293449) (lf 3293449))) (node (node (lf 8560118009301034123428) (lf 12482723856) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035271) (lf 8265069186607118663734) (lf 128107132035271) (lf 128107132035271)) (node (lf 1049465172316979368) (lf 747675607495917582) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3473729) (lf 140753058463804) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 140753863868476) (lf 155653)) (node (lf 1400875) (lf 15033171984) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 954863184614424630) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 882783596854083598) (lf 7315742763) (lf 7315742763))) (node (node (lf 9961593089371192508422) (lf 3506553) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 131954281685160) (lf 7600896311467144855576) (lf 131954281685160) (lf 131954281685160)) (node (lf 16175079633) (lf 1144030862041350228) (lf 16175079633) (lf 16175079633)) (node (lf 141303419363565) (lf 140749435043890) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 119307817394325) (lf 100066497314860) (lf 119307817394325) (lf 119307817394325)) (node (lf 34638710399019) (lf 105564391079976) (lf 34638710399019) (lf 34638710399019)) (node (lf 761931) (lf 950357389318963242) (lf 761931) (lf 761931)) (node (lf 2056435) (lf 7674728330355460833316) (lf 2056435) (lf 2056435))) (node (node (lf 125355601207458) (lf 107215269593152) (lf 125355601207458) (lf 125355601207458)) (node (lf 1441187618913452080) (lf 139646433427500) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315726437) (lf 765699906710355976) (lf 7315726437) (lf 7315726437)) (node (lf 3375377) (lf 855780690384879664) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483200005) (lf 3408215) (lf 2483200005) (lf 2483200005)) (node (lf 59927477723173) (lf 900825483422728208) (lf 59927477723173) (lf 59927477723173)) (node (lf 15772278987) (lf 9371846811632964010042) (lf 15772278987) (lf 15772278987)) (node (lf 16175177963) (lf 8707655917696434176020) (lf 16175177963) (lf 16175177963))) (node (node (lf 1204243) (lf 1597456) (lf 1204243) (lf 1204243)) (node (lf 34638441930803) (lf 1143997876692516888) (lf 34638441930803) (lf 34638441930803)) (node (lf 1098997070630109380) (lf 1004417075643023374) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8892402629997261095088) (lf 1044939577892864062) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1269907) (lf 13087719478) (lf 1269907) (lf 1269907)) (node (lf 35738222026797) (lf 8265042157312772997160) (lf 35738222026797) (lf 35738222026797)) (node (lf 2056395) (lf 122607358148656) (lf 2056395) (lf 2056395)) (node (lf 17181868268) (lf 828753594928267302) (lf 17181868268) (lf 17181868268))) (node (node (lf 127005875298439) (lf 123158389522528) (lf 127005875298439) (lf 127005875298439)) (node (lf 1153027619828400288) (lf 12483231802) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 16443547845) (lf 7674593206973476683784) (lf 16443547845) (lf 16443547845)) (node (lf 3490079) (lf 8781587024572645507120) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3228003) (lf 13356032135) (lf 13356032135)) (node (lf 12819193999) (lf 711652312061558808) (lf 12819193999) (lf 12819193999)) (node (lf 100949364644900102929432590) (lf 8265042170506912530496) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735787) (lf 1071946882005975076) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14295408787) (lf 819744752580083736) (lf 14295408787) (lf 14295408787)) (node (lf 135801968418983) (lf 100066161770526) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023641) (lf 127557510103144) (lf 2023641) (lf 2023641)) (node (lf 1675405039932047444) (lf 747687702123823140) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 105014166282383) (lf 16107724912) (lf 105014166282383) (lf 105014166282383)) (node (lf 11732417495893935570974) (lf 983084) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1585320401457348696) (lf 950373882933149752) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17249067249) (lf 7231916403891613597738) (lf 17249067249) (lf 17249067249))) (node (node (lf 31338833158153) (lf 10603446288) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630279) (lf 123159127523406) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 1153022668803866632) (lf 16040911015) (lf 16040911015)) (node (lf 3244331) (lf 1044936275599523896) (lf 3244331) (lf 3244331)))) (node (node (node (lf 92919001325703) (lf 3342703) (lf 92919001325703) (lf 92919001325703)) (node (lf 62125695672361) (lf 105563317338136) (lf 62125695672361) (lf 62125695672361)) (node (lf 44535523123217) (lf 8855365006862502707272) (lf 44535523123217) (lf 44535523123217)) (node (lf 9372026984762366017742) (lf 1044928582776586282) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12282159239) (lf 819744752982736926) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023577) (lf 8855274911780210950174) (lf 66524816023577) (lf 66524816023577)) (node (lf 5973385241) (lf 122606552842276) (lf 5973385241) (lf 5973385241)) (node (lf 16577781943) (lf 8707655926492527198244) (lf 16577781943) (lf 16577781943))) (node (node (lf 123708011454617) (lf 900822190994817082) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325179) (lf 102262634922028) (lf 17114325179) (lf 17114325179)) (node (lf 1925349) (lf 1004417079266902084) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 140748897353770) (lf 3285391) (lf 3285391))) (node (node (lf 101716705222821) (lf 360464) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729796874309) (lf 7822257256844736544822) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205353373736) (lf 1153049057083326472) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3506487) (lf 1062957271447273532) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 1153035866567475262) (lf 155659)) (node (lf 10994736881380117200906) (lf 837769590141796368) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107668906121) (lf 1080963974181027894) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726091) (lf 1071934784022216718) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671480967) (lf 3416479) (lf 10671480967) (lf 10671480967)) (node (lf 11289920813158002606098) (lf 9371783742546483036184) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1745107) (lf 116007604027400) (lf 1745107) (lf 1745107)) (node (lf 132507192074417) (lf 1062950677867495480) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 119307817394313) (lf 113260637044780) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638576115755) (lf 123156577386536) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007699) (lf 950363986388828202) (lf 1007699) (lf 1007699)) (node (lf 17114816747) (lf 8707800041680603316260) (lf 17114816747) (lf 17114816747))) (node (node (lf 1368103) (lf 1080973874818842696) (lf 1368103) (lf 1368103)) (node (lf 106115691323553) (lf 113261912113206) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315693637) (lf 936836692550746120) (lf 7315693637) (lf 7315693637)) (node (lf 3195157) (lf 1062946276330930224) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1006706695) (lf 3539287) (lf 1006706695) (lf 1006706695)) (node (lf 12819243179) (lf 1080969471201902608) (lf 12819243179) (lf 12819243179)) (node (lf 1663173) (lf 927843785873408058) (lf 1663173) (lf 1663173)) (node (lf 16175177957) (lf 1062930883168141332) (lf 16175177957) (lf 16175177957))) (node (node (lf 10134659219) (lf 107215269134352) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680295) (lf 8855193846986918133790) (lf 34638307680295) (lf 34638307680295)) (node (lf 778329) (lf 116009483894820) (lf 778329) (lf 778329)) (node (lf 1990771) (lf 1044949473497514064) (lf 1990771) (lf 1990771))) (node (node (lf 12550627475) (lf 13087801408) (lf 12550627475) (lf 12550627475)) (node (lf 173726931304492) (lf 8265069178910537269288) (lf 173726931304492) (lf 173726931304492)) (node (lf 6510321749) (lf 950373882396278832) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544365527102) (lf 882796790993616934) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 31338833174565) (lf 139646433427491) (lf 31338833174565) (lf 31338833174565)) (node (lf 1614019) (lf 116561118134336) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 7674611221371986198536) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 1153049059767681072) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40133315338247) (lf 3211625) (lf 40133315338247) (lf 40133315338247)) (node (lf 16040583335) (lf 10200907800) (lf 16040583335) (lf 16040583335)) (node (lf 114912858300559) (lf 7822347334334842257472) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192058063) (lf 828753601639153702) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2080579607) (lf 878307490654584856) (lf 2080579607) (lf 2080579607)) (node (lf 9076626847213796245654) (lf 113260301500446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728663) (lf 130856850292846) (lf 1728663) (lf 1728663)) (node (lf 2023543) (lf 6789167521225479897124) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140627843104910) (lf 1597560) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115691405471) (lf 927841584031383596) (lf 106115691405471) (lf 106115691405471)) (node (lf 141302345375905) (lf 122609505796156) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304358772929) (lf 8781442906086034505770) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 57728186064937) (lf 1008893184392282128) (lf 57728186064937) (lf 57728186064937)) (node (lf 98531217785703672605851654) (lf 131955623329876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 1044909887320457224) (lf 1908841) (lf 1908841)) (node (lf 3440941) (lf 8707718987882426777656) (lf 3440941) (lf 3440941)))) (node (node (node (lf 92369178402950) (lf 3482023) (lf 92369178402950) (lf 92369178402950)) (node (lf 35737416572945) (lf 123155503644696) (lf 35737416572945) (lf 35737416572945)) (node (lf 62128917192777) (lf 9371900862525073948744) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946225) (lf 140748898172970) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 31337759285257) (lf 900827138461597726) (lf 31337759285257) (lf 31337759285257)) (node (lf 11511308765289750265880) (lf 9371810767442782191646) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8120901705) (lf 1004417077119418404) (lf 8120901705) (lf 8120901705)) (node (lf 66528306077753) (lf 7674674287159932289060) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 352291) (lf 1080971125435793466) (lf 352291) (lf 352291)) (node (lf 140200551833759) (lf 1144024264971190316) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925351) (lf 140751650029648) (lf 1925351) (lf 1925351)) (node (lf 3449251) (lf 8707800044979138199594) (lf 3449251) (lf 3449251))) (node (node (lf 128105521160357) (lf 113254932512784) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259970569) (lf 7600923349557583544374) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388489) (lf 87970460172302) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195197) (lf 1044949469739221052) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 8781695128555888640080) (lf 1335431)) (node (lf 33538393350187) (lf 954863182198259728) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560262138234951729288) (lf 7600923351756606799930) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943787) (lf 8781695092272004923406) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175854089) (lf 3473791) (lf 26939175854089) (lf 26939175854089)) (node (lf 133602945163411) (lf 9371846792941266337816) (lf 133602945163411) (lf 133602945163411)) (node (lf 1744981) (lf 1004417075240370184) (lf 1744981) (lf 1744981)) (node (lf 132507057856689) (lf 114359947362364) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7969822186296669536392) (lf 123158389325868) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 102816351084699) (lf 7084387486198430908456) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007643) (lf 1062965521945559082) (lf 1007643) (lf 1007643)) (node (lf 17249034485) (lf 8781713118765142343716) (lf 17249034485) (lf 17249034485))) (node (node (lf 88859811120682653817520134) (lf 1144024269602144328) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197695665) (lf 12214796342) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778560549) (lf 6493992579054663139336) (lf 6778560549) (lf 6778560549)) (node (lf 3408153) (lf 7674701315354766327856) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 4765048839) (lf 4765048839)) (node (lf 11879637135) (lf 1080977167783411728) (lf 11879637135) (lf 11879637135)) (node (lf 1941713) (lf 9371900854828492554298) (lf 1941713) (lf 1941713)) (node (lf 69826572574827) (lf 765702107344224292) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7748434236364146507923) (lf 13087211536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 837756396002181150) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778263) (lf 122607358967856) (lf 778263) (lf 778263)) (node (lf 16443662515) (lf 1062977066146562152) (lf 16443662515) (lf 16443662515))) (node (node (lf 1319061) (lf 13826023502) (lf 1319061) (lf 1319061)) (node (lf 69823350956091) (lf 12214255660) (lf 69823350956091) (lf 69823350956091)) (node (lf 778271) (lf 1062965522348212272) (lf 778271) (lf 778271)) (node (lf 141304358985967) (lf 1071947978161750054) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 26940786663433) (lf 83565836697616) (lf 26940786663433) (lf 26940786663433)) (node (lf 11953940559313576148996) (lf 139650862661696) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927719) (lf 7674638242969750470664) (lf 7449927719) (lf 7449927719)) (node (lf 3162407) (lf 1153055656837546032) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133852274697) (lf 3178861) (lf 40133852274697) (lf 40133852274697)) (node (lf 1071961176731369638) (lf 927825091356885016) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8781650092566125297862) (lf 9371873836529263165504) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194319) (lf 1062940782262845478) (lf 16175194319) (lf 16175194319))) (node (node (lf 10268893331) (lf 107212585238552) (lf 10268893331) (lf 10268893331)) (node (lf 35737953558569) (lf 10604183582) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023623) (lf 17181696160) (lf 2023623) (lf 2023623)) (node (lf 8523800691) (lf 8707628904894762926116) (lf 8523800691) (lf 8523800691))) (node (node (lf 12953329823) (lf 878307492667850806) (lf 12953329823) (lf 12953329823)) (node (lf 140200686117047) (lf 100063611633708) (lf 140200686117047) (lf 140200686117047)) (node (lf 1153045214564843680) (lf 129757338239036) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141303419248833) (lf 828755793951522858) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 92919941079177) (lf 819747494782369808) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503843527) (lf 15033368672) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642313) (lf 140746615652360) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309873) (lf 1153049060304551992) (lf 3309873) (lf 3309873)))) (node (node (node (lf 109962438312073) (lf 3277173) (lf 109962438312073) (lf 109962438312073)) (node (lf 11215908654132547092496) (lf 6863008534118911098904) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 12396716465226540187664) (lf 8855392031758801862734) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 62129722695761) (lf 855780696961564720) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84628054252196339615170568) (lf 107212987891742) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115288604825) (lf 1008893186003435550) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564368585) (lf 140752454975524) (lf 14564368585) (lf 14564368585)) (node (lf 113643491687329514818043960) (lf 882795691481989156) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1400995) (lf 107214866939962) (lf 1400995) (lf 1400995)) (node (lf 35738356260921) (lf 1080980466318344236) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990891) (lf 140753462091886) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 1153051258388316202) (lf 3178761) (lf 3178761))) (node (node (lf 128104984289417) (lf 8053424144) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485877768) (lf 900819989085880374) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1080992019110461640) (lf 1098966279539032078) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3350935) (lf 1062977062656868412) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 106663500726406) (lf 3539279) (lf 8781713156148537688168) (lf 106663500726406)) (node (lf 59927477723179) (lf 864793387331960848) (lf 59927477723179) (lf 59927477723179)) (node (lf 7181295691) (lf 7600959380553625829434) (lf 7181295691) (lf 7181295691)) (node (lf 13429734148749317144620) (lf 6494019607249497178132) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1225023080250851336) (lf 107212987154448) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1089971177395601554) (lf 954846691940007960) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974726248130400632852) (lf 1004399483456716814) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419314353) (lf 134151156957244) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 2080595987) (lf 8053612588) (lf 2080595987) (lf 2080595987)) (node (lf 1126004372998078618) (lf 8265006128515753967656) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826971) (lf 140752455024682) (lf 1826971) (lf 1826971)) (node (lf 140754267570412) (lf 792724797909237798) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 15503532199) (lf 116559172272212) (lf 15503532199) (lf 15503532199)) (node (lf 1153027620231119024) (lf 113262180548666) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638241445) (lf 8560027915313891016712) (lf 15638241445) (lf 15638241445)) (node (lf 3522841) (lf 8560172052492199690288) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (node (lf 16040468623) (lf 1144046255204073488) (lf 16040468623) (lf 16040468623)) (node (lf 61028331806735) (lf 9372026955618059157562) (lf 61028331806735) (lf 61028331806735)) (node (lf 13503584177088541573222) (lf 855774099891798052) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1243006692703223812) (lf 89620398571544) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 135802102669491) (lf 1008893184392396830) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038938879508502) (lf 116011228725310) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2007157) (lf 140753327358060) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399830) (lf 15033983072) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 34638576148511) (lf 13825065004) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826975) (lf 1098994319367241776) (lf 1826975) (lf 1826975)) (node (lf 9445881521099733975230) (lf 8707908129171172032550) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 57727112241161) (lf 83570936971280) (lf 57727112241161) (lf 57727112241161)) (node (lf 15369576645) (lf 131954818023496) (lf 15369576645) (lf 15369576645)) (node (lf 16577798375) (lf 7674647250169005228040) (lf 16577798375) (lf 16577798375)) (node (lf 3309863) (lf 8707718984583891894322) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79791760605864921497911300) (lf 3342701) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1071961176328683662) (lf 83570937135128) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781650092016033906830) (lf 1080969471739166784) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773452495) (lf 93469226270762) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671546515) (lf 89620801224734) (lf 10671546515) (lf 10671546515)) (node (lf 66524279136297) (lf 819742001653530654) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777753) (lf 1004399484933111844) (lf 1777753) (lf 1777753)) (node (lf 17114783987) (lf 7010555471708161441828) (lf 17114783987) (lf 17114783987))) (node (node (lf 123708011454623) (lf 1008913531129298998) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325111) (lf 927843783054671916) (lf 12819325111) (lf 12819325111)) (node (lf 942183) (lf 17180647484) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 936842186350624810) (lf 3195139) (lf 3195139))) (node (node (lf 128104984289447) (lf 1008898681950502928) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259987013) (lf 17046683768) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487820840) (lf 8707800026287440527368) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3227955) (lf 1071961172301299772) (lf 3227955) (lf 3227955)))) (node (node (node (lf 17043571204107) (lf 3408249) (lf 17043571204107) (lf 17043571204107)) (node (lf 12953460905) (lf 8855256894083166552088) (lf 12953460905) (lf 12953460905)) (node (lf 132505178595529) (lf 1144027563506466894) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510795824) (lf 1062946279820984368) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 88520954929289) (lf 360483) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717040758936) (lf 864783491727196200) (lf 101717040758936) (lf 101717040758936)) (node (lf 14564270233) (lf 122606687060006) (lf 14564270233) (lf 14564270233)) (node (lf 8523833459) (lf 1071946878650122276) (lf 8523833459) (lf 8523833459))) (node (node (lf 88255274378863047984037892) (lf 954868685058244672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11806208975238779568176) (lf 123153356161068) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990819) (lf 1152999579059339272) (lf 1990819) (lf 1990819)) (node (lf 3326217) (lf 8560118009296671146032) (lf 3326217) (lf 3326217))) (node (node (lf 8560081976655523119240) (lf 12885426192) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455614601) (lf 8855364996966898057270) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992019110232232) (lf 6789194530728616263694) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3506497) (lf 1071986461069115452) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 548869) (lf 3227973) (lf 8560226103384309628990) (lf 548869)) (node (lf 10994520700901422022666) (lf 16107044880) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 128107668971721) (lf 9371900852629469298742) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960491) (lf 936826793187835918) (lf 7449960491) (lf 7449960491))) (node (node (lf 9961593097067841052682) (lf 3539321) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1466419) (lf 7822257240352062128152) (lf 1466419) (lf 1466419)) (node (lf 132506252353737) (lf 1144037459111116896) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107185) (lf 101165807665208) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 101715094446217) (lf 107214597963820) (lf 101715094446217) (lf 101715094446217)) (node (lf 33539064487979) (lf 109962437656616) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007709) (lf 950360687853895722) (lf 1007709) (lf 1007709)) (node (lf 2056427) (lf 8560172045895129923620) (lf 2056427) (lf 2056427))) (node (node (lf 125355601207458) (lf 1144021520621748288) (lf 125355601207458) (lf 125355601207458)) (node (lf 106115691389105) (lf 102266795671606) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852597349) (lf 792721504474628104) (lf 7852597349) (lf 7852597349)) (node (lf 3457297) (lf 882802288551755824) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 4630683653) (lf 4630683653)) (node (lf 11068316686594672508964) (lf 927847081589604368) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 15906513099) (lf 7822347331036307374138) (lf 15906513099) (lf 15906513099)) (node (lf 16175177963) (lf 882786895388966932) (lf 16175177963) (lf 16175177963))) (node (node (lf 1543675923) (lf 107214597963792) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796967) (lf 92369580261406) (lf 31339772796967) (lf 31339772796967)) (node (lf 972894631594852500) (lf 1071979316391034894) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9445818464107209818288) (lf 1062953976402378814) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1532059) (lf 12483584058) (lf 1532059) (lf 1532059)) (node (lf 1423172670715281452) (lf 8855337967672552390696) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1663131) (lf 1004407182319927344) (lf 1663131) (lf 1663131)) (node (lf 2089087) (lf 8560118003799113007142) (lf 2089087) (lf 2089087))) (node (node (lf 8486322021408760414342) (lf 1144037463741677664) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1597507) (lf 139650460008506) (lf 1597507) (lf 1597507)) (node (lf 16443547813) (lf 8560036922513145774088) (lf 16443547813) (lf 16443547813)) (node (lf 3522847) (lf 1153035865627951152) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040583339) (lf 92369177608216) (lf 16040583339) (lf 16040583339)) (node (lf 100949364644899552838074382) (lf 8855337980866691924032) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192090831) (lf 140748495519780) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14295441557) (lf 878301993096364056) (lf 14295441557) (lf 14295441557)) (node (lf 7010591510958326464662) (lf 102265185058846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777815) (lf 129756533358700) (lf 1777815) (lf 1777815)) (node (lf 16443662549) (lf 7674593222366639472676) (lf 16443662549) (lf 16443662549))) (node (node (lf 105014031999119) (lf 983075) (lf 105014031999119) (lf 105014031999119)) (node (lf 11732696719620923932726) (lf 17046683692) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1585320401457348688) (lf 122608297689148) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17249067233) (lf 7674638261661448142890) (lf 17249067233) (lf 17249067233))) (node (node (lf 57728185999397) (lf 837756396002066448) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302198343) (lf 131955220676686) (lf 5302198343) (lf 5302198343)) (node (lf 16577781927) (lf 855758700152324104) (lf 16577781927) (lf 16577781927)) (node (lf 3260715) (lf 1062950674377441336) (lf 3260715) (lf 3260715)))) (node (node (node (lf 110511187370119) (lf 3375473) (lf 110511187370119) (lf 110511187370119)) (node (lf 35737416605713) (lf 109961363914776) (lf 35737416605713) (lf 35737416605713)) (node (lf 62128917192783) (lf 927851482454802504) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 1062942981286101034) (lf 1974385) (lf 1974385))) (node (node (lf 6715326495144419672198) (lf 878301993499017246) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 66524279021593) (lf 9371783745845017919518) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510288969) (lf 1004407181514620964) (lf 6510288969) (lf 6510288969)) (node (lf 1144050111280365750) (lf 1153018272636338212) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1008911880453079192) (lf 900827140340645946) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 140200551866527) (lf 1144016568389681196) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990885) (lf 1099000917779185732) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 8707718980185845383210) (lf 3293443) (lf 3293443))) (node (node (lf 97318121808009) (lf 100059182366736) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535120437257) (lf 8855274924974350483510) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404873) (lf 738678309348737038) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211577) (lf 1071964470836232252) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 548883) (lf 3211591) (lf 1153049060707205182) (lf 548883)) (node (lf 15772115115) (lf 864791188308672528) (lf 15772115115) (lf 15772115115)) (node (lf 8560262142083443769540) (lf 9372026953419035902006) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726059) (lf 140747018305550) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892706439) (lf 3359103) (lf 13892706439) (lf 13892706439)) (node (lf 11289920815357025861650) (lf 8265042148516679974936) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728707) (lf 122604673794056) (lf 1728707) (lf 1728707)) (node (lf 141303419363537) (lf 140749837697080) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 6789122479188201341064) (lf 116559171977260) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015911276715) (lf 131952670539816) (lf 105015911276715) (lf 105015911276715)) (node (lf 679963) (lf 950367284923760682) (lf 679963) (lf 679963)) (node (lf 17114816699) (lf 8781587017975575740452) (lf 17114816699) (lf 17114816699))) (node (node (lf 10846928731713944436742) (lf 109962102505544) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 141300197744817) (lf 116560447045686) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315693605) (lf 1062937482117349384) (lf 7315693605) (lf 7315693605)) (node (lf 3277077) (lf 1071953475719888944) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 2617319431) (lf 2617319431)) (node (lf 11879669903) (lf 1144019866924613648) (lf 11879669903) (lf 11879669903)) (node (lf 1941707) (lf 9371873833230728282170) (lf 1941707) (lf 1941707)) (node (lf 1974509) (lf 140747420958740) (lf 1974509) (lf 1974509))) (node (node (lf 12013707411) (lf 109964249595920) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 756691606870229022) (lf 34638307581975) (lf 34638307581975)) (node (lf 729159) (lf 122606553661476) (lf 729159) (lf 729159)) (node (lf 7852679219) (lf 1062963872007028816) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805797013) (lf 13423108168) (lf 10805797013) (lf 10805797013)) (node (lf 1564735) (lf 8855364989270316662824) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 1004417077924724784) (lf 794719) (lf 794719)) (node (lf 14093884494345342271550) (lf 936839987327369254) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 22542605918217) (lf 139648916504696) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630403) (lf 123158187999296) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 6789194527430081380360) (lf 7449944167) (lf 7449944167)) (node (lf 3260709) (lf 8781713125362212110384) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13745036271621) (lf 3228009) (lf 13745036271621) (lf 13745036271621)) (node (lf 16040386703) (lf 819738698689380376) (lf 16040386703) (lf 16040386703)) (node (lf 114912858267791) (lf 8265069192104676802624) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194343) (lf 91270203015206) (lf 16175194343) (lf 16175194343))) (node (node (lf 3691192343) (lf 900827138058944536) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 116558836432926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827015) (lf 17181179987) (lf 1827015) (lf 1827015)) (node (lf 8121147507) (lf 765702100633337892) (lf 8121147507) (lf 8121147507))) (node (node (lf 8191210140627843072142) (lf 17046986878) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200686117051) (lf 954863182198259756) (lf 140200686117051) (lf 140200686117051)) (node (lf 1153045214564909264) (lf 129749620514876) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 17248952545) (lf 9002803834970951778346) (lf 17248952545) (lf 17248952545))) (node (node (lf 57727649128457) (lf 1080950779503951888) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893181639) (lf 14228062292) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642343) (lf 1062924286098374664) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178801) (lf 8707800052675719594040) (lf 3178801) (lf 3178801)))) (node (node (node (lf 109961364447366) (lf 3539313) (lf 109961364447366) (lf 109961364447366)) (node (lf 62126769446953) (lf 131951596797976) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750363153) (lf 1080973869785677896) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856913489) (lf 801737501433020464) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10330428896601853558792) (lf 954870333990141982) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288719529) (lf 8855337962174994251806) (lf 106115288719529) (lf 106115288719529)) (node (lf 5973286937) (lf 1062965521542905892) (lf 5973286937) (lf 5973286937)) (node (lf 13872496543863466164312) (lf 8560118002699601379364) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 417827) (lf 102262634922019) (lf 417827) (lf 417827)) (node (lf 17114325151) (lf 1080977167783411756) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 140752455336016) (lf 1990887) (lf 1990887)) (node (lf 3482023) (lf 1153035865225297962) (lf 3482023) (lf 3482023))) (node (node (lf 128104447385737) (lf 116553870049296) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874249) (lf 864791192066850870) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789388457) (lf 936836692953399310) (lf 132506789388457) (lf 132506789388457)) (node (lf 3244349) (lf 1062963868517138492) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 1153049061915164752) (lf 1597575)) (node (lf 59926672416811) (lf 1080963973643681808) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769480) (lf 8855301948771138011194) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846250155) (lf 1153049057485979662) (lf 16846250155) (lf 16846250155))) (node (node (lf 44531361898505) (lf 3506559) (lf 44531361898505) (lf 44531361898505)) (node (lf 133603213598867) (lf 927825094175735832) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135043605) (lf 122606285078542) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347121) (lf 127554087092284) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 7969822190145161576584) (lf 131952334995500) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001260109995) (lf 7822257249148155150376) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608356753915930) (lf 1071972721200316458) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249034477) (lf 1153051257985663012) (lf 17249034477) (lf 17249034477))) (node (node (lf 10847144912192639614982) (lf 1008919579315667022) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 141300197695649) (lf 139650191573046) (lf 141300197695649) (lf 141300197695649)) (node (lf 15906709733) (lf 738665109706276872) (lf 15906709733) (lf 15906709733)) (node (lf 3424537) (lf 8707718983484380266544) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 9597689991) (lf 9597689991)) (node (lf 16040468647) (lf 113257751363600) (lf 16040468647) (lf 16040468647)) (node (lf 1941701) (lf 8855446063959214129210) (lf 1941701) (lf 1941701)) (node (lf 69826572574799) (lf 792723705108496420) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1220629) (lf 139651063988240) (lf 1220629) (lf 1220629)) (node (lf 105015777091763) (lf 900806791724892190) (lf 105015777091763) (lf 105015777091763)) (node (lf 974919) (lf 116010826072120) (lf 974919) (lf 974919)) (node (lf 16577880243) (lf 1071984265401319528) (lf 16577880243) (lf 16577880243))) (node (node (lf 10738679956) (lf 14228414548) (lf 10738679956) (lf 10738679956)) (node (lf 35738356211743) (lf 12482723884) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843423) (lf 1062972119417978928) (lf 1843423) (lf 1843423)) (node (lf 141304358953199) (lf 1098969576328626214) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 57727649128487) (lf 10200743952) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681115941660810297348) (lf 113263120072776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 8560081958509419560968) (lf 7986798631) (lf 7986798631)) (node (lf 3211559) (lf 882803388063383602) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40134926016521) (lf 3195245) (lf 40134926016521) (lf 40134926016521)) (node (lf 1071953479747289230) (lf 954846689523761176) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8191291231262545068174) (lf 8855392024062220468288) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773485263) (lf 792727003643379754) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671562903) (lf 1144003925751349272) (lf 10671562903) (lf 10671562903)) (node (lf 35737953558553) (lf 139648580960286) (lf 35737953558553) (lf 35737953558553)) (node (lf 1630359) (lf 950352990869733412) (lf 1630359) (lf 1630359)) (node (lf 7986896951) (lf 1153014974101405732) (lf 7986896951) (lf 7986896951))) (node (node (lf 15100813471) (lf 900827140072210486) (lf 15100813471) (lf 15100813471)) (node (lf 12953575583) (lf 1144014369366392876) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 130856044576828) (lf 843877) (lf 843877)) (node (lf 1157564758318907584) (lf 8707691958588081111082) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 128104447402149) (lf 864783491727163408) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893165191) (lf 139653010145376) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642281) (lf 7674701293364533772296) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326257) (lf 882809985133166652) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2885804043) (lf 3309941) (lf 2885804043) (lf 2885804043)) (node (lf 11216124835161333661736) (lf 7379517368183718068248) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14027448521) (lf 954876378753957966) (lf 14027448521) (lf 14027448521)) (node (lf 62129722695729) (lf 882802294725836848) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10330573028832560988168) (lf 1144021518340046878) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 864792845495894168) (lf 1080950780041494558) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 14564368537) (lf 950352991003951142) (lf 14564368537) (lf 14564368537)) (node (lf 13872496543862660726840) (lf 936838887815741476) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1466531) (lf 1144021520219095098) (lf 1466531) (lf 1466531)) (node (lf 35738356260913) (lf 116556286296108) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925315) (lf 6272532570977943535624) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 801737494722134064) (lf 3211529) (lf 3211529))) (node (node (lf 128105521160329) (lf 139646432804880) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485861384) (lf 9371846809433940754486) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080992019110461608) (lf 738668408241160206) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3375425) (lf 1071984262045827132) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1409359877) (lf 3293521) (lf 1153052362060709992) (lf 1409359877)) (node (lf 33538393350181) (lf 900822184887795728) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302214667) (lf 8265042167208377647162) (lf 5302214667) (lf 5302214667)) (node (lf 13429734148749317144620) (lf 765693304540315668) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1225023082331250702) (lf 10939105296) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 1089973376418857106) (lf 9371900836136794882072) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762974708232082422267924) (lf 950360685974847502) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132506789224625) (lf 17181179964) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2080595979) (lf 13087211564) (lf 2080595979) (lf 2080595979)) (node (lf 1126004372998013082) (lf 8855301938875533361192) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1728715) (lf 950360688256548912) (lf 1728715) (lf 1728715)) (node (lf 17181917428) (lf 8560081975002093977638) (lf 17181917428) (lf 17181917428))) (node (node (lf 100616656707719) (lf 116561319755860) (lf 100616656707719) (lf 100616656707719)) (node (lf 1153027620231119008) (lf 116560715481146) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443613413) (lf 8707601867903835865096) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 8707746005082144538672) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 11208351879) (lf 11208351879)) (node (lf 12819194023) (lf 711652306961285144) (lf 12819194023) (lf 12819194023)) (node (lf 100949364644900102929465414) (lf 1144016568390189114) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503521126143666995278) (lf 936838893184614436) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1243039678052057092) (lf 107212584615960) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015777091751) (lf 1080950779504066590) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777875) (lf 116011631378500) (lf 1777875) (lf 1777875)) (node (lf 66528306159701) (lf 140753864228980) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10551960982613777399822) (lf 16107044899) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823216705591) (lf 14227767340) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 140751649767472) (lf 1843297) (lf 1843297)) (node (lf 9445881521099197104318) (lf 6789194546121779052586) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 31339370061861) (lf 1143997876691730448) (lf 31339370061861) (lf 31339370061861)) (node (lf 125908377215173) (lf 13422755912) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257863) (lf 828737102253850632) (lf 15638257863) (lf 15638257863)) (node (lf 3326247) (lf 855785088431390776) (lf 3326247) (lf 3326247)))) (node (node (node (lf 79791760605869319544422404) (lf 3162479) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1450033) (lf 1143997876691894296) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 9372026958916594040896) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 855777398426681386) (lf 17114718439) (lf 17114718439))) (node (node (lf 12282159251) (lf 107212987269150) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136281) (lf 9371765731446508404766) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288981) (lf 90165524004900) (lf 6510288981) (lf 6510288981)) (node (lf 16577880247) (lf 7231916400593078714404) (lf 16577880247) (lf 16577880247))) (node (node (lf 12953329817) (lf 107214598504502) (lf 12953329817) (lf 12953329817)) (node (lf 105015911309471) (lf 954865381221548076) (lf 105015911309471) (lf 105015911309471)) (node (lf 942187) (lf 17181696060) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 1044928579018129450) (lf 3219847) (lf 3219847))) (node (node (lf 101716168335497) (lf 1080956277062172688) (lf 101716168335497) (lf 101716168335497)) (node (lf 40136939708425) (lf 7084387493895012302902) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807456308923179341512744) (lf 8781587002582412951560) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3277107) (lf 140750239547452) (lf 3277107) (lf 3277107)))) (node (node (node (lf 17043571204103) (lf 3424633) (lf 17043571204103) (lf 17043571204103)) (node (lf 16174686377) (lf 819738703118647320) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353743) (lf 1008922872817385556) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488242360368) (lf 140749300826160) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 101715094462601) (lf 1335340) (lf 101715094462601) (lf 101715094462601)) (node (lf 105565532782744) (lf 92367030157352) (lf 105565532782744) (lf 105565532782744)) (node (lf 1008925627771322520) (lf 1004417077253636134) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 8523833451) (lf 140748494700580) (lf 8523833451) (lf 8523833451))) (node (node (lf 10773348921001831055364) (lf 954870336271843392) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1441187619047702584) (lf 1144037459110920236) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1597603) (lf 666607515668217864) (lf 1597603) (lf 1597603)) (node (lf 3162383) (lf 8707691961886615994416) (lf 3162383) (lf 3162383))) (node (node (lf 8560118005452542083208) (lf 13422362640) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147913) (lf 927841586850152502) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992018976014504) (lf 792711603769704462) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3522881) (lf 1099008059235991612) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p32411 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x368718dad02e24394006475b8cee09da006c00d1b950ca63e9818590f2213a0a2c12d003900360c28db5030600340e98dc106f6438c6d690d3167205146de8307166e062e1a58318828b06146da8183001a074c6e0837b21c636b40b690d321de375c18282090f821d6c3f58328801b438c6d6816d21a6060c0d481851b6a324c6d2818b05a607b46ed85b3001a0a1c0a28dcb21ce0ddc6eb82b7166a423c180836306ca08245588b470f86034c36d875f05621edc3f1908b0eda1e840a050e78306062c0f68ddb0352434c8718dad1b4a16cc0a290f30eb61fac0068b3905de439c8474145a1c636b40b890e4801b36940c1818b03da376c2d990e31b5a05b40d48dbd001a1f0c3af87b70322422c1568d7b1bae43e46de8da5030606a48718dad02da06140c581ed1bb616cc00687c30ebe1edc0c882ad1bae422c6bd8193005621846da82511bbe19c431f843b028a024a006cda50306062c0f68ddb0b66438c6d690d3035243b400650e58c0a43946ee50f984a243a2006c16d0412081c2af8009001a064c854828ea1ef0c146e550efa1a643bc59c50f58b3a21c2879c16d0f6a1f040c990f18012082a877c3510696423a0c5c185030605c40c58200a1db0c1c6e550eb8f8a1d8484550e98c0e377a3acc7590021438e0b890e3031716740c550e7a1a60c041948dcaa1c7438c6e090d31bb61d946f086ed168921de86f80311bae21dc0c950e3a1ce1854871830102e208423aec75d0021439e0c181ed1bb606148738db4a1c7060c0f68ddb030a36d487190e79bbe19c4869817116861a94872c5a30315438e0c181ed1bb6074c6d285b302d6434c0d481851b6a09246bd803103261ed43ad87eb048e375c6e58377065105160a28d8ca1c305ac0c88193055a00c46eb82451af5434e0c28db521a621c243bc5b510ed437e0b582a90322063c2da80311bbe09246bd50dd8ce2177286dc87910b121ce439888b109943663498de2a1af42f413d50d58752164424b83b8885710ac29550d38b4637741118dcaa1a322243ec479d81ee1dce3b9879c90ef091c6ef47698d8602fc3b48876a19f168c0c450cd8b8217da43ac80910c621d2865c24d1bad432642b90c791161f42862c5a7031305c40c4508f82e2423a861c0af213921766ef82511af51dae3b5885ca18322243da47618ec21ee285fc5610ed62122306c6050411182e305860d0a5542f63da88890f9d06962c0801d034a160400e86e52177039416750b98f9e09e285bc71b1bc542d644587c2830b06140e88182a16708ac6d650b181520a22849c127063921c60b8818a830b06146f0876582e2424a309c27f05022bf20c2cda502e221c43098ddb03d20612309d09b1b821bb42c390a71b0206ec2d986130bc20f6c85886c510ea1d9440485dd0d7a429c6c090b31bb20ea401383b8a167426c6e082a91bae429c64883ad0b520f0c25484f3216610dc6ee50b38cce19a46f18ddf071e1ce43ab50b1892a125c6ec83ad0b520f0a309d09b1b821bb42c390a71b0205c4426875f10e61b1424b86131bb121c66d2816b214e360484d8dc1216206a40f48ddb0b0e1bb42d98871092a125c6ec83ad0b520f0c1ed85e1215e212a438cda5216207a484d81a91b4a376c2d98dc10dda05ac857858710e21b12858d0a71b02426c6e081871bb2164424b90ad1bb61bb485886c48f2305ac0c847698ed21e42858c1bb0b6605ac43890af8eb61ed40c850ad82e206162ce8184a15722243e050a98f6e222c3ed50a7826a3632852c4c7059d428e00983d3019213f420b50a189ea12a284fc879100d427635a829ea13707940c1c1710305061e0b885a9030d426643c87aca12f163c0128180a12b186410850938b4e062a848c61f0f82222442a508f8536159c0c5508d89e61542845c16d0062064a844c785210f22443cf50858b421c72841c4bd0f42220441350818d6a1b2a83fc177024a049c14f507d941229c402a8bbea0f700bc2d9819295ff2bfc2ec8b6aa0f31b4437b907787062ab643f88810ff11dc65568aab15e2175c577476f910622143b78771102a1e6c1fa84b901e92abe4368814955b41dc55785d5155941de2ec85db15ed17fe34d85fd8bfe158c2fe5075836e06ac6ce50738a6e11e421084568807048c0a443f988060fe426d50718c221992837c7130e22160220cc5b30329104e20c84c3082541b60b886138b52062a308c6130c2214aa835c4fd022941a6092801ca0cf13f408b5065906a179644688208bc717942ab85e2a0c70d8c1b78c24896b12ec25a872aa0c314e41e7842108ee115a82fc3cf08b54176387873ea0b714dc240854ea0b31c243915057884210e282ac53b0dc61c3c3a1905384920c7a828c53509e203341728141209f03dc826c79f11221e4a825c53502421c0409f831b8e5604663d2883d112d043e08c84c7021d0c6618d8529063141262d786070c7d411e06e812902a141162cc85f4a08718a43188580a08304ac0a5503f929a25242c0503d89e20b7c379503b82a640d281cc33720611406337866b1fe912b624584ad0a02127281bc52f09be14b42a250358246052a819ca7117660b5c5ca503181a604f2817cddf1bba19b46da502d8a5e11cc2758548a05713ac2a050298af215940c5502782da0c141045025815e0a72811c16902f940862c685951e29) (ReplayFast.packedGroup 6 0x9348768da4816705dc64880b32166372a059c0b3045a36b457e800d1b3608cc11c85591b49325611d90e9001a366c0b4823921f5324657e80b3001a366c180830f1b5a372c10c91170fe12bf605980451b8200346cd81ad04663692059cafd016600346cd8c91192a049c8898dca9b1b08ac1038dac81672d6405980451b822ce457d82e3168902ce57e8301001a366c0b481a9016636b46c68da521da22243d487f09b1b06a40598dad15fa0c040068d9b02d207746ed858b046e377c30390fd04112bf657e8b599b1a0e646f14afd82ee372c85980451b82375c1ba8b59060a36b457e81a901671fc43d488890f6a02ca57ec0451b8205dc57e90b3801a44146cd4afd86ea00346cd8afd16b206b418290b31b49446e34a859721ff17040ee85f6a1f70fe46bd40b3808a02cc6e050c382ee430a869cddf1af6423e30383f88fe300346cd816921f515666bd817b806205a42ac81930aae156c0bd911b07f115660b487b50f6e222444587a90f8605ec2ac83f88edb218c3f843f980ee082a14ac169035a0642059c00d1b3608ac1168da51bae06b486f4045808a423c6e580b30572369415b8dd7052a0a4c15e82bb054601140068d9b19223254853876d1b5a0c5418b83f9044a442c6ee43f98eda36b40068d9b02d20fe43d488890f6a08c487f43f9801a366c6c0802502d2324464a83f88edb00346cd8d81004a372c0b48c91192a086486988890f520fe60c0876d0b26376c1fc8de0a1a71ed43e090d2840f00346cd821902d2081a884c55b032d0fe62cc83f8816700346cd91091bba02cc88ec2251b9502ce88480b3223e05dc0068d9b223a00946c090250d721c8a88ec00d1b3602cc88f8de10b260a54180816903021eb443c87ef065a372a88dd0ab0f51442614a911d024e446a103d0272212081a88fc1770d6a0a7288ec0b302ee1ae414e511b99223254885480b9062202a88cd0c10f51445e3d488890f8200346cd81690476445687482088edb00343b68d9a885705a40c040b3816610ac6e58295001a366c6488c95222708641128dad1bba444618b910b885e14aa215c00d1b3602bc6c08025052a02cc1808169192232546e5910b1bba1c2419687ef10f21eb40c08595085544361e88416a21702bc6c080a5008a442c07482fb04fa0bf2885c00d1b3605a484b87af10c61e3c01280bca21301dc6ef823d1af50fe60f983f8852b011414a908f872a378a1fcc6cb05fe13dc84784a6852b442c15c8da5054644240228177001a366c0b48c91192a0a5414f909d0d7237842c983f9030200a40128dd91b0204cc857c42d0a550fe60068d9b02d21ea444487b5221a15bc2b381f30bee1a746f14295a2160ae46d282bd05760a8c8848045001a366c0b4801b014a02bc14a8d81004a0fe46f090af0d96125405f878f10c61ebc0c0909702f2162c6ee81a91bb6443e34a8284a15f00346cd81690b0616640c08ddb0f5216cc0d890ae87f300346cd802502d2164c0c087a90f5e222443187b50f1e02fc24a84971bb20fe42cd910c87f300346cd8169192232541e183f9221b376c2d981b10321442e8848177001a366c0b4829b05321ad405280af1bc236042c9802503021ebc431878f017a03a417d5109801a366c0bb91031b5a441e10c8dcaa207372c0068d9b044a440a882c219044a36b4881cddd2203183c10850ff845e377c6bd85b521cb00c40cb50d3860a0824103855b0012065a863c6690c391ade1e9801c8bf70ea424b83b6808b36d40068d9b218e06ac6d281a9057205dc0e18ddb0b82069c02180450026324464a829d0ace1adc26d82fd09fa17ea863cdb521a6431c87250cd82d205ea863cdb521a600346cd8243047e377c6eb8dcb043e431c333902f0ce2376c2cb81e1219943f63e288790f5a05ea865c077219543966d68dcb001a366c10990fd0f5222243e090cb00ee35ec127824b1bbe375c813c607204d431e87e83770f56431c13b50cb801a366c10f81690416439430383052196377a869cdb521a622243d48dcb21fb00346cd8169043e43ee87d8ddd0b1e05ea87dc00d1b3605a40bc90f9801a366c01484371bb1438e0b4859302f5434e6d28db521a6438a87bcddf21e716d430390f28c3b180c30e50d38f821ed40068d9b02d20a8c869818f0ab616d400480311bbe35ec87c820b21ed43e60068d9b042643de1248daca1c736946da8177001a366c8718299053a1ad46f090ef001a366c2c9830102d243b46d6830f1bae372c1bb90e702f543b63e087b50412081c2ad80090325438e3e08db502ee00346cd8169014a02cc0578d81004a438c876829b0aea1ae435a8de10b2605fc3d687af10f2218c42c878f21ee00346cd859321f218846ee50f9801a366c0128c91192a02fc24b842b8856376287bc00d1b36084c1088daca1db00346cd90ed21df087c6e550ed860200346cd8d81004a05a41048dad061e375c6e5837721ce05e2871c00d1b3602bc6c080250f821ed46d28db502d215642ad8193001200c46bd90e3060243946d6830f1bae372c10f837702fe439e3d688790fde0c9a872c1690426081a871cdb502ee00346cd81690c0208446d686070426377c103825121ee375a869c00d1b3605a415182b91b4a06ac0c8508f87f2136c2df85fa992713d426d484f8d0617e23b6c1690b1606023afc045034d)) (q (ReplayFast.packedGroup 6 0x1e7c2d6c8910fed157e29b908c82fb00a40be428b89ea129a144c3bb094d081e17284f101ed060602e87b511121dd2059c5c90b8e136a055c70f008b1b8c39e400782e617243af4005801a366c0028db521de001c0028db5008a36f40068d9b02d202ac6ed81c30fe21ea444487d901660a3c054828a816700146da800d1b3602ac6ed81c30fe21eac44587d10f5222243e082071b4a001c0598dd702d2157c1048dad0486377c338827706ee372a055c00d1b3605a414480ab0b06166c0c080291bb102ae055828ba14e3602055c289040e36940558dc103c217040068d9b02d2425c6ee90d90bed0a260598dd7000a36d46e58377000e439a055c0b31bae00146da8dcb06ee173400380451b7a00346cd8169054a06fc3f887a90f56222444587d90fce0a2c858828905d20bac35886af015613c437780f10ab3221420cc83d0f35081e0028db5001a366c0d580451b7a02cc6eb82ad000e05a43f887a911121ed43ec818f00160a220c8d0d10f5105ee2cb85f6801f16642fb40078166375c022860d1b7900160598dd7008a36f40068d9b02d2001c6f085930d5e003c180830d1b5a05d4117822b046235ec6d28ddf00620ab42da81970f6a1edc444888b0f521f6c146800522060602007c0451b7a001c6f086af001a366c2c98169040e36b40bd8da5046e08d40c88ddf1af601dc10687c510f21eb43ee8845051e001400781810ac2086c2d78ddd2236376a0bdc2071b5a01146de80071bc21abc0068d9b0166375c0b482ad05161f7c43187bb0f8e10646bd823d1bbe181c2da817a883301dc01891090419081e0228dbd000e3784357800d1b3602cc6eb8169045e08ac1188d7b1b4a377c15680310b6a0a2c8548196800f00346cd8207000e163c85b8ddc840f02cc6eb80451b7a00346cd81690ab606446d282ad0832377c118823d1b5a35ec1868031032e1edc44587c3040e372a20cc0451b7a02cc6eb860d001a366c0b481911b4a156c0228dbd0166375c15686071b5a08bc6bd8031032e1edc44587db0abe0a2a0c8c22b046e43a46d640078166375c0228dbd000e16b40c882a3055a0a946d28dc1046e07646ef85af1bb616642fb828105f106462d680b31bae01146de800d1b3605a40c88ddf046208dc11e8dad1b4a35ec18685b3006201dc6ed820d0b321a343e288790f72063c0d485f6832315740598dd7008a36f40068d9b02d216d46d2822b046a36b46bd830d00ee08343e288790fba0a2a003c0b31bae01146de800d1b3605a42ac8ddd0832377c00388490fea1efc3e481911b5a08bc1158d7b1b4a00c41568196883302cc6eb80451b7a00346cd8169046208dc11e8dad1b4a35ec0c882ad00621f143b08196800f15646ee80b31bae01146de800d1b36001c44587ab0f861f6c0c88dad083218361818dca883300346cd911d008a36f40598dd704563694156800d1b3605a41448005030106460b4830d04361832003cde30f6e02cc6eb800d1b36001c6ed85990d3a06446e0829521fe36920c8c69d0b3215646ee80b31bae01146de800d1b3605a40f985f70b8236941568197000200c46bd822f1b5a086c0c88dca800f00346cd81691b9610640038029004a15846ec8d810d5a169425186ca8ab343e42ac8ddb0832372a0bfc16902fd10660598dd7008a36f40068d9b02d2064410c8dad045e08ac6bd8da500620ab40d88419223205fa2acd0f90166375c0228dbd001a366c0b486951b96064410c8dad045e08ac6bd8da500620ab40cb87b511121ea40bf8b5903520a120c8c0451b7a00346cd80b31bae0c0c0b481810f5222243da87c1041236346d68da5045e0ab48728d7a82f7065c004820c816700346cd80b31b5a441c0bd40b3816600346cd822d047e36d40d58da482f702cc0068d9b02d205ec43c87c5192a36d40d58da5049a092c869417b816606a40068d9b02d21ee40bd8233047208ec6d28d7b1bbe06b401885b51b82065c1c382a305f105ee05981a9001a366c6da81bf035637046d282bf1bc60e2c17c40b3801a366c0b480b31b4a08cc11f824d049636d46d68ddf1af6084c84787c510f21eb43f840b39b9602cc6d6800d1b3608640598dad001a366c3f8817b0f5235ec444825121ed02ce0228dbd001a366c11682471b6a377c2da90e10f6a22243d490ef0fe101160068d9b02d201146e080b31b6a06fc6488afd0f5222243da85591b4a06446eb885d1b5a091443b8d7a90bb06446eb85591b4a324457e87a9111201146e0800d1b3602cc6da81bf21e605ec42e41918ab236946488afd0f5222243e087b5008a37040068d9b016636d40df81690552437c0c8818f1b5a156c87845598ab2375c6488afd0f5222243e0800d1b3605a411f824d0496434c6d645598ab232460598db5001a43bc6cd4559816636d40228dc106f200346cd81bf15fa1ea43d5888911161f043e882770ab236b48138d7b049e3242813cafd0f5222243e080b31b6a432c6e545598ab202cc0bb8243220240ba648cdb5001a366c1098ddf204e372a2acc00d1b3602cc6da8dcb043e2bf40228dc10ab2375c1bc830121cd0a5615485b505292bf60228dc1001a366c0598db5037e1fc22acc301008a37040068d9b016636d40df8169061e36b410987f10f5222243e09115008a37040068d9b016636d40df8dad04261fc43d4888902d2) (ReplayFast.packedGroup 6 0x5548654de182ee3782145c48d0515442629d9108a1ab14dc889509d804e4352847c16d211d100e29e8402a103169c840505d82ee42726cdc53b20b90f0e1d683c28d77124435d40b5892602d20d3c173034d155629b85548aa314dc2a8454f8a6e153a255c48d0955129e24684a688af14e422b43d9875e0f62108c1750421116629c845888ab14e422a445b8a72116a22ec53908b91d0e29d87428e7714ec39d473f8a761cfa006c00d1b350a7e0bb829e854305dc150429d82ee0a7214cc17705310a6e0bb829aa04b05dc812414f8a7a053a81ac53d2069052629e8148829714f40a5414d8a7a053239ec53b0e791d0629d874090d313e4434514586be45121a9c15506a544e61aa913899231b74648510182ea440284ac1752129416e27c905aa08f14f4823519f803a1ee406a8110a33b038c1b481518a7a05423cac52d0f29466e09d85130881466600980c8a05713ac29780f721ce40aa3cec4eb206e1e7441f50b7819a42da8b2d12d0de543ce2b785f6877f123436483be8ebf1b843af46458d921b1c32250db8c4a44aa69ec4971a7921a629b84810aa120ee138867e900f436c403481390d2204a3e3c53721e51e5e29787c7107620dc41e8881110a1e5c8b2481590da12dc40a83f4a2cb13c417380590bb645928cbc413082216642df85f68a8b14bc2a2519589e20b9c02c85db232703dc2ac86f6a32311e421c518f8a6a033409e518d88c2457a8c5c5ad0705462605b84a88f3f12cc3cf51878fee0e028c2c7070e0a16028c1c5d70da21bda8c0c881102545fe87380eea2fb18ac8be5165a2ca03da8bec6250b01417e32a905e8f8714cc3e14db58e8a1c0c6da51518e060dbc8a847c38e021f0a2a9c5370e9e154a8bdc6f710f6223e4488533111e1caa8bcc5370aa536d629d8db4a2ef1c04299833f0db61caa8bac3411b1b36348b9c4b309620c6a8b8c6e30a7618cc1b58742a2df13a438083411b190b7616e916d8da61bda022c53d06da01128b5c469013e072c04e505f8a7a024482f449b8916126a0adc53d09f6056c2a951698bb236da8b3c057014544d629a91348f3f14d41c187f70ff22244440879f10fe04f48b2c4bb0ded458e304912aa2c3175c2ed8b68a2bf0f1c1fa4869910221a28aec79f112221ec37b4767802220c43b351598e124562876c53521d9456e06680f2a2b30d948a8515780a603da818c535068640c2055c53b015521ae26b811090031bdc31b886b11051e264008788902f224440b40f984de09b44f940ef81f212cc07744878e9e121a8a8c53b22a1455687287f8a14f12348534289891a0a228a9c83f0ffe0e128a8c7450ca61cfa435c67f094b21b443543bf877e12928a7c7f70705453631787228b8f0ccc066837f0b8e1ed28a5c361025641548a2514986820c6e299831aa27713c489d5131a2621bca8a3c055016e03c28a2c53d01c604ac0a851438baa0fd28a0c75105020e7289fc4210a5544f612782ff059d44ee07982c98ab21bca163c2c709b20b2287bd0f70ddd0c6e18d813ca2731b8c8905137818e036c27b8112a24314ec3a491208fb314f43ec40ab86c202aa3e1c6d1066a1f0a89ac13d0b8e0e0a899c5ad070144c62f2887ca143123485047e191221f82897c659225544b657e887a9047224441184bca2571b743708580a25332541c151278a2a1f72892c6bd0de5121e29b848709f2153a3ffc8010ffd211642280f2a247225440dc86d10354486381873ca23b015407b5117869e0e8288ac52f0da61c0419f872b16b21512889c7530aa544263a38552a20f13b4882c5d50ded43ee29b815721f51f6e83787daa2070d241cd435382460d4a2a0c4e708da150287fc4910a551f6e1ae831d063e0a4c3ed50fd80aa001287dc0e306d240d287cc7050e3d43de25b83f4a1e712142a750f1897203c2820c53d208143be273846f0a8541061a690409b831fdc3fe8891107a1e7c41d8dc1027943b63e380cd107e04f43d3c8010f4d1f8e44087e2a1d303cc873c83721cb22043cb479b91221e6a870c7090e3d437e143831ca1b31fdc3fe8891107a1e7c41d813d0a1215123e0c3390f8221222d6c5ad111d40ee29e80d706c640ea869c0cf067a42da865c53b06b640d26d2cda50f3d42de275852f0242377c09e50b38e1a1c2c2c04c9189221c2c35d47a58f4a32441c050b18a761c3c1b387428953123425450a787761292846c0d30f693a26744837b1ce940be05b80f2a04f12342524de3907a20ea6f0c0af0531377e82680f29bb703343da4dd98a760dbc39e484f8b76165c4274dd78c6619fa6e0c4b30a8936f632c865f0b0136d6329873a8c8b191432585809b1b14cc6c64da5912220ca3cdc5330f350d4e29e835301c6052a6c6c545106622443cdc79f111e1e6a6c0c161026d1e56272848b0f2935ee81b837f192b20ec648c83d0ff92d664198afd9122223a43bc70910bb18bc39048498a661b6c19c872a908b02dc09b4821825614f4820831d01ba038c14e47f1906640da3efc0c7026d1f7629986db06861caa3edc20f0b011f661af80e320811f1e27585448f871cac3e0c88f11221fdc1bf47b9818600723dac5350666048409e47ad8916137c24e9065206d1e5624e80f3104222343ca479b827a12ec395475f8b761cea358c83d0f49183602480a08b9320ec41e88848b8f))) (q (q (ReplayFast.packedGroup 6 0x5548168abb106620dc066908715fa439407b912700a62d3c1778afaa2eb293481b8837106245d41778afb24f22d128bac2d324d22d123cec3970f3a295c4f78b7902aa43848168abb16be20cc843921c8f3b0e5c296879d14be05548708a3f0e3e294437d91748f3b40dc41b8831072e1c9430d82d325220bbc57d879d13ee460c4fa479da06e20e4252847304e2014c340879d0bae033493b52918a5a0e5c870928f968a2cdc59a886d168d49ae57e908724d6279c89389f6a5130e5c1c48b730e06448439f86e10dba4a2448a89130e421c7c946c59f0c121602944c38922421b341cb870322721c7c35e928914ae27bc5a78b77205a4a2e2e4903ca5130b4c81b883710621bcc5a252878da21cac942c32f24d94a0e02982e720554a0612182cea4ff1c3c18e527d80a649e41738885083203da93dc27d15f549e617385d70df1489e0409227088549de0aa8ac0a4eb05545595273841e0c7a938c081013949be040813aa4db09f41ce521d82424872935c15513852dce9358a5709d62dca935c4e509be2962934d037106e20c437986d31669499e029879ca4cb20343d946578cba195c2c0526381a6484292ac8312302209437b83f501960b4c92a480f901e2212930c8251125497e1eb808f20e549763d38886a4b7221492ccde30a89495e3878742a4ab012408b52538b7e4112928c3cf08a9044603280d9022145be25484a70d7a0ecc8b7524f906246048b750db8c56436a926c4d90225492e2d283c2a493020409f51cda39a1272923c151248b023400e524388f610848e85241a0d204da91fc3c72419415e23d9056a47b0d843a15175824245d291dc19b008d48e62658742a46f111491ac0950cfd48ce331845ca463108422e522f903620e2916c3b3082948ae19e81212345467e06c919ea45318dc22284430972489e289813aa44b00ec0fd522389aa1172910c7030e8a47ca8f2c05523c937061dd8dc0a26344c424e521f816e479a90ec341231d486e21f91230e514866066808101e2485e87291e8a42b13e42a852138246038c1b4814aa1e30f1c04091e923020fd21fbc3f707ea125c87851e789de1af425583b307ee479c1f94dd98e063762908c1212381483e01b806ea4071b44901520d81022222905c70f0e79482640d87a2a40f4614295520589761bca901c6370e5148062e68414a3ff14948fec3c3087147ee2888728a3f3145439551f7a10e2bf4893d127206147d63a3870323e71b8c1b5873ca3e313cc2a74425884a191c22a51ef8c8e1602420c6030b0a177c30f8841109947b636887288fbb1f74896903c8ab3476c2ac916ca3d704ac0a851e98f42206444451d38686474c3ee51e789721bb407b51e589d617541fb83f5097212dc07884970ddd478e38091e18da21caa8efc6bd231145b616f916ca3bb1c0c3ab51db819e0b7c07b51d98bba475e414884ca1ef175487b51d5884614aa445c0e51115474e44b86b10281474632a8458a39f2d642a251cd8bca20d42a251c9a3921d0a8a1c3c72285472e06e801ca39318cc22251c789d615228e2c82511261cc28e1c42108a94706380833d063546fe2898440a37b049c09b50658a86419424e51bb81ba02d28dcc61b0e4946de185851690571c0c39f47678ece20aa8dac6e30e7946ce0cc82cea177067c85d516fa2de1bba8d8c6bd2079431e41890c7222e0ecc35e84aaa35f0664100478b8eb21e2a8d6c0f721ca44528d5c7030e79466e2e48548a2df12dc1f851178baa1be288ac8370a9143be84390d990661522863d181106217541f884b70ded425e381873aa0f7191439d507583320b1a82ac4270a55412e00f80b900ba1d743bb4dc1879e103a448c0e5111b00f426d488b81be0072444c5312335220629790d890ff14bc6e0476f89de1dba43cc12122dd1eb629687ac90db13a488a486586ba4152431c341209503e613080f890bf14bc87748578e92445a0bec59502f9214e2c290c687f305ac1fc4847836a41d2421c1bd20f520f60b49096827f14d409f418f82d6063a2a4c52f0a910a360b7828c851f05bc147419382d6064a0cbc16b032d082e0b6820a841305b4104420d82da08321dac3a907690ede1d483b687730ea41dc449f8916127a220c53108811276245849c8933122c24c45478a5e151a395c5330e55050e29a8142827714d409d41418a6a0502396c5330e591ca629987288e6314cc39844478a62111a222c531088910fe298843e888714c4221417982d205e2407c83d101d1de643c87789053222c414475d91161d72402c88b10091fb644587ec8f1b222c3c647ab91161eaa420c88b10ad1e1e4368786904b22044124831910221fa3e5c88d0f95145e44885168feb1fd4432482f8fea214a406c7f51019207e418881e8f0720c43c1477b90621dea3f9c8630fe51fa643187e88f1f218c3c74561911215823acc8890eb120b6444885e8eff22243bf456190821582415c8470ac120a642185608a2f20bc28b44bd905212f2413c82d0979209641384bc901f20ac25e4763904a12f21e6c80f079900463b18010a3531b448d3c701229304848a451a58b6606560b581948a8314bc2a051a381a604f629a813ca34313ac2a1c52f0a85429e27a90a6a227048c0a980d702951cbe299872ea07b1b4c81e50398a6a40e23afc53b0ebd417e23e905ea197) (ReplayFast.packedGroup 6 0x2a6e2838544948b034c0678a44880f138c2788a9a87f7101c1fd84da8fbb16fc2de84da8f2b0bd41c582ef016e4a94197835906ae0b4c3ca86bd0e4a4b843ee419187164b840c88c7f0e4937865d28a71216e2b5263fc2ef05ea4a943eecde10192440405292d28897112c22b419185ea0324009819118fe0d5c1ac832f254a02dc17782d30fb931fe86a84f900dd2a76296849c951f2a7422684e909e213b45474a9d89be13942708a8e889b2a742758c7e8897094422a419185ea0e2c064812525c2124c29c835706b20bbc95280b708960644295844d0aaa4b8a0c8c2f50716032497083870896092c0fe8abb048a029417792a51bc206a438286cb03214b8696d87210e4a1c1496cc5a70d95112e17a835706b20e1c1c5832f05de4a9405b82d30896155496c81fd049a116429292e0a5b3112c17a838b0aaa032400d801906ae0d6417792a5016e2aec96c92e385a60cbc1c592e18e3e1f7635e87958fba1e5428a91c0a5b314948c2866108b1112e17a80c9024a124c00d80190a720e1c1c592d90cc2112c126852b03fa2aec8c252d9a4620bd40648125092614e41ab835907160bbc95280b7098611248bc852b0df610d496c52d7a5ae2e1a96cc38b065e0b4c39286bd0fb93afe5f48add216e29fa3eec79515a22f5c5ea8b910fba29b23cac79509d24b645c38ebf173d2aee2cc8abaa3832b445eb8ba117aa2e4453680cd0da2470296fc16d042605f296ec219043e3d42969c1a903213afe369913083230e1c1c5832f25a639b473f8e851d7e391c10a83070d5e0a3c2c98191219949b636d926d0a854b6e2d188708f2b29c45ca8bcf17aa033c3ca52d9a5ae1b4c8988a6b216e2b3a96bca61216e2b1254fc6d10da6286a53dd2cf0de621ec57e9131153e45dc53d51318a5a44c2952c2f5024e4a9296ac0cf01e54a9638492a4a5a73a441c58e9ea5a31bcc2e48542a59f1b443698a8098171b443698c0aa59b13c441890e50dee12ec07950258d6a4092965c27d07414b260668adca58f11fc2aa52c58a12141c18d52a5819202bc952414b8296037406452c3819e44ea960c6d3172d4afe2428554a57b13e48bc52bba25a45da95cd0b50fa14ade369916522ed4ad62398546a5670cdc069888106fd4abe03582f301b6419a947c12724fd49f63b5861ea3ff121c242862f23fe217293ac62f20ad49b64478832a3730b9c02980eea35f18bc21c5175812241828b1d0e5106e40da5bfc2ef24d92df6381834f22ea43825bdc59f22c52dd6381838922421c7c39086290b3e44aa529d05b14a52d8635e91b896bf09f48d74abd80a6028255dc5970e492966210809108b91e7659c81630f39295e90484448f3b1e7459c815524ea44e452b8b7b14b22af45bf8b7d0ea20334368928f16c1295e89c81551576295c52d8a3f14be2974296875110f24a3c5284abba272055493e8abb16f22dd45bb80cd0ea24a3c8d48b5ea4fb05545a18751251e2ac489c8b471b4a49f2947c1270e120d24934d26921c149de1a89140a4eb48445a0815524ea295c51f8a4f255a297a93acb3f24ea14b4947515785ce455a93ac155255e49dc93a8abf0ea240dc87088370d7a20c481e52af8e124abc958c75110b94abe5c18b53255b40dc955d1f710654aa623d8458a54f00ec03652a586960c72908cb510e921c0c390859f0d9615f42bd9210a5472d443a487030e42167c29d8127069e366c18f91210c1205d4265912b25430ec4295529f85de0a0c1ce529d87ba1bd294dc5c9206d4a66140834b07394a5e2968542a52b194422a4da59b4a40da3cecb3902c61e728f2c6bd21c11e765a08a4d0f3a279459f902d106e43948c08831167647945a2529386b2198c3a0529189b205428f2c47323c94a2602a85d50ab142ee0cc90bb058e4a1e148801ca50740dc5b9c33d024220cc84391a296c3469c5b0479d8f3a2d02483c7e50fc61ac4482c893224d1e7659c89050f3a2dcc483526b83322bea483c9071499244609083410e023632483cb391222241a840c6d10de5241e48389e5205a20dc4188833210e05549359283024e1c241a4831d052642045a286cb24f2166457d827d250b06640fd526ba05a20dc4188833210e05545a2927915f649ac941cb47156249f690e8b36a4d7049c3848349063e0c74870817505220e644818b470da21bbc0cc85cd22930804034801c92232ce448389e5167e2ce45a28911167227be0aa8ab0922314b4816883315fa421c23986bd019a4a0c57d891107222d1c90e8b37024e1c2418f831d0e46083c149829111fe240c489c6310349244638f90e10df64a1c5b38121250a463a487c5eb0be21602483c907205a055459a883315fa421c5a391271561241e4f7926b0fe12416482891512264842482c905117a22fc9084905a2922414488890f2421241689c9037106620dc8438831120a49d481e9276920b44e493e903d120a241c908c359242149f689c891f12362d54908832f069e468c0908b64a4232d44381874922eb1c842cf912122c61cfa8a4c6bd16a31d244f8c7030e3d1e765b98389072e4a243ce8a5913e22dfc0aa8abd019a45d48a486bd24222d441778afb24fa2df2908d175229248445b081270e1249a618e87210d6a460e2cf86caa293438438f8b610df645228bac6d116f91e76169879d0d7a45d452b89ef16f2)) (q (ReplayFast.packedGroup 6 0x3cc3c780bea43313d427587a121ca03cc05b8288a34748ac81891a302762e945ee832f01024862522ca7109d604e483e902b01ee14243c98a45210e0cbc8d1529b89ea0eec14480c5003a01a41e98410a513117c239846f08d22f645df8bc91b8317cc27a8dc0a377058c8dd4a4594122b545388bbf20fa13bc07b8a450f262e948438817206248fc5ee92199b362f22908c17702ea0c6449351df8f46206c3d0853501020f1c412850b0881366e3318d9aa38b13c407951bb8296462627990d496eb13c49444aa189e22a8481e45118a2210fa550d1df01e5215e36992c2904328148dd827d05de2e4417a8a6d127a24ec5ea814b15422e84410839716ea43845eb86bd207a21ec8438afd224e4842410c70909e224ec1d088570ea22f5c5e991c525122b445dd812b10420c7435a90a69543052c50291bb04fa0bd453682ef1722033c5ea84f105a62a841d087490ea22f5c5e9917725124adc4498bbb0d7a439427a918901e52a860a58a0505ea29b41778b9117aa24f449d82d316ea2f5c06786d309e245dc449883121ca1bcc0798aa10d7a02dc8508bba96eb0e5c5ba521182aa2b428e6cebf2069472e093910aa38b0d0c73a8e911682087c1118e3d25b63a9a8e0c19d0b951ca6379912d0e5146ee1778b9117aa1b4c1ab835906962b445eb92631741460e27a8288a2c70f84411507b8e06436c83d512fa2561d02859d03501ba3afa63fd0b30e7f1cf4897873e94fb13ac2a2486d82fe127e2ef882f0f65052e17a8a7d093e0bbc5308a6d029631fc5318ddf14824a0c535449f94fa052c17a82ef10da31fc6ef8ba12422127a737ce6f1ce60c1c72b51318a4a10e2827c12b0299369626384d7082921b60a582ef10da2e545e78c7f1bbe2e949418ad4959f36948d1486d82960bbc4368b8f209e1af48988acf207a21ec8438c7f24562e7a898c14b1bbd413e0a58ddf10da2b3c43682ef171e052c0678c7f16a22e7c8d48bd090db052c177852d209e1af44368c7f1bbe2d445c38ac510f22e5a436d04f0d7a052c5a891310a5a21b481b8833210e2bf48938c7f1bbe2b1a898cc7f1bbe2e9c9418ad6a1a7131c208504fa09e4a6c81e504f8a5a052c1778c7f1bbe2e1c562887902422e5c827832f1b4a463a85bc5750d95413e3a48a1a9d7f038400e4de18a5a47326efc1551501321e93283b4825304a48dd40dd81ba40d263fd1bd07120e5c093870924d130e62ef805d18171dec4284c098d7a44ea53ec16314f9301e1438c038e120c72600c5250e7d04b6096829c97ef033c0668ac497e7033c9644af581c2472a407c80f0ded12b636984ad14e52b765ed85d517812a86278805523b52a26048814c950f421c57e917724562b5a1fbc05507ed291656a8a71148a41f4827922a94af295c0a14a8586b21d02540c123026d29f60a581370a521d4c2aa8a19886a1c823cac3c718fd137610882490e1a1d0a0a5d2a505ea02dc17782d302960e241cb816302aa286c50c879509b929ee1098221043e3d8243ec21904363e320c8c56f0d95052e17a8191029621f43a992ca8297048c0a5487d84fa21f250dcb510e06448439086b3230521f60c882f5254a02dc17782d307421d2443e8a1997aa28645ee8ba5067e378250ccbe918222b741a08ebe90fb0bd40c883a10e924a9417784dd05de4a9405b82f505a61e563ca8b9714e62e9c8698ad68f2b1e5443e8b87158a0d0496b487d89d221f453180cf22c603ca43ec52d10d91e565358b8f159e434c5cf44dd9742127e56881212381064617a92a505de0b4c1c5835906ae064424f879509ba101e274840689bb137435e80b7065e21f450c92c3016e21f450d8a8922622a1a50dc0b714f629b250ccb87158a298419780b7216e2e4243ec6d3259e302c3688beb216e2b7a3cac19107164afa3b7c0cd1bbe463a24fc19106ae0d641c3838b05ea0bbc95292bf093d13763178724893f02dc19782d3093e137424185f30c5e1aaa26eca8f148a378461c8c8715422bd46ef921c893f3afc604419186ae0d641c3838b065e0bd417792a5016e0b4c0c8879521aa137427c849f0ede21f455286db14fd21f63b784bb10fa1b6c5ee487d97fe2fd45f48c11181a1c0431b872d1126439407a805514311dbe538876f17fe2fd45f48c11181a2b746028531078e1c0431b80cd091647123b7ca4517ba2efc5e7848b0a662e945ec8bc90e0218dc1e391c4893f155405b8a1b093e1dbc53e8c0115011dbe5398a6714de175437b887b15fa45dc39786371509127e05b85551436127c3b78bf91806301c5f986370baa1cbc89686f68edf2f445dc8b9f179a1754256d2bb0ded127e05b8555143648643b78bc1093e1af421a8724893f033c24f85e510fa1bd42ea8bda893f122c256849f17ee03d43c987731046221c94e4bf787be0fb45fb476f819e155422f80b725a61dbc5db86370e5e224c41890e50fc645b407a82b50b9a01240c692e103f91dbe299848b0baa1bdc3b7887b10fa2bf441185e50e560f7c283849aa5a714cc067848b177a4b4c43d8823078e2f1a969c0cf178e1bdc299848b078e1d8c41388250bca1dcc44980f507da126c283872aa4332e5c5c98c01980221ec57e872b0e5e1c0431b8be298031bdc2ea8b8a97ef208c43d86f49437117c25b86d3259e1b446008adf17ee286c63fc0552431) (q (ReplayFast.packedGroup 6 0x4aee018929ca57300c40c752b78062064a955c5bb0a7214ec30486830cc94a963b08192a53b16d40c951b180ee46c294dc0310b66064a94bc8332513137c94b47d388d215223bcc7790fa549fe0c985df249f20bc3df5219806e024a8ebc4fb22f146ee0109022a363181c13c92b90415458e01885b322c309e485e8192a24b155c2ad861ea2430174406877ca22b020423490ef027d437e1e384610881432e04891448c9b19341ea8454a10b108423d862d078210e283dc40520cb166c1e1503189ce1522817c4ed0baa493a6d0c0c7094d301e2748549180e20e22d0c5a10b4a1c926c9cb0f0baa2c1a1adc35b038606dc0e78d9286b70d6c0e481b11b410d6e1ad8d949dbb18c43904aff95f6458457f8b809d7f1a0c0bd4ddf8e061c826b4c9a50baa262a5fbcf431dba08647c249979346262c231899697e7137c8324b7d8f1220fa50dc4790a9d05960b290d493e31d2438187211436448426584c50a7610dc8858133094d215e0a582fc9043004417e438b8d924214813435b837a3b0217ac1e7030503d62799178802303d417a835b0716004452083971186230485944ad89d215121add1bb10420bd407a8a7109d2004452082ef14c2052c169885714de27c41a6835b14c629cc25692b70baa1af48538a6693e30bd407a80111482230c46081552165215e17a80f500222904141828986ae0a22422c443094314142a1428982aa0e8207ad1bb104213ac008814b05de0b4c14480f5172a2b1409189f916fa1524419883715fa43945fb80cb108903d68dd88210022052c17782d301ea27c44e240f5819e052c14491bb104213ac169812301ea28249448549106e439442240f582960a2407a84a1019e46ec41084eb05a62a8441b88571bbe02dc0798bf3234627fa250c123094204da42bd1bb10421e2c07a814b205a215c5de87510c5e377c251872490af052c16991a281eb46ec410801102960bbc16980f510ae27c656a89f11589215e0a591bb104203d414482d31ad2215c6e0c4c706ae40d26b4c14b2376208407a828909d60bbc1698b9516fa1524419883715fa43945fb84c7019640bc2534bf7a06a432c820832f172e478c5c34857819e13ac2539027016e1af4079885721ca4a2488a40f5851200440a582ef01ea129c81380c50d7a27e450489c51146229481e887b15fa3afc8659041141645dc4fd40f594120bbc0a580110512131c4fc84f523762084275852f05a627144ff90350246432c820838b026e282c4fd80b722ee224c36980cf106243948b680f507da0f8c6b4882497e71b4c06784eb0a5e1e4c8728773106e221c2a2854922da140c8b14b7d88be11cc237846917262e2c6e08b8c85130044177828902aa2b12144c0110512055456a4289a3762084008814b05a60a240aa89f18f16468c565478b89d611bc02a854921ce476a144c01102aa27120ced1d70bbd02fe1438a7280230a248dd8821002213a40a582d313e20674143878b106e02fc418866723462b748b6478b833a46ec410801105120a1c274814b05a615248d18bc10c4b11bc505428781a61b4c2748343258a047a0cec28901a6004436982872376208427482f505a629cc1a1819d258a15120cec6d3106620dc57e883122ee1bcc8f28a62823f4aac2a240bfa37620840a5828901a60044369828709d214bc24a82d3106620dc84387e110624394915816f238a03dc05f804906862f6c4a88ba7129e0a0c87087090d7a1b1c36487210dea18942e68581033a4b6c0fe40bf803e463c0a0850f023e04740168825017e0eac3c549f182960a2414380112376208417a82d313e223044618b7d17e6298c53786d309d248ac8cd87a114ce20c489290a693e30a2400886d3050e46ec410814b05a62fdc8cd89f123464a8c5cd49f1a4561e8441891b113e12fde0a5828717ee25044a287030e421c7c31886290d8e44ac2c0865f0e752fde381828710b92916390907b0e3d0a260088139237620840a582f505de0b4c5308bf7148a0a245c54bf38e062172522d1bb10420bd41778a6102722fdc00884e9148a20dc2a4846f13f1291617a82ef14c246ec41084e905a6439407b805513f10a1e8dd882100220bbc1698a45050e2fcc5c5919b0da21d245cb4bf385de04e417a828714c22fdc8dd88210022052c169828989ea248c49284e9051202dc8e290e5106e4a6c483c45f0a910a1e522839507160e5c8dd88210022052c16986d3050e466c90c8bf32456034c369874923462f045cd8343120e40c438482b10236437a90cc6d3233639d41a1874923462f02550c83121ca2a828cdc4e908da466c88251a389ea429c14486bd016e215a0b7c16b02de0aca603c4a50cf90a1e0088a45072a0e2c1cb91bb10420bd4169828706861d24539428781a61b4c2748e7517e648ac09e8a63023614242a288330fc22bf41589127050e49fc5394bf389d21e84843883110661bdc33d8548948b00441778a450ea22e4a522c38b05a61d4406986d30e922f6c1a1890724c60ac45d18127180d00460088a450ea22f62522c011072e46ec41082f514e213ac177813917e62e541698a09205a20cc41b908721ca48ac0798ba5009f02dc8de4011a376208417a8a7109d60bbc09c8bf3128e252c5ca814b092a0b4c5049289148a48648d18509023e04742a1902b106e013c02590e50022) (ReplayFast.packedGroup 6 0x1d341a7920b22f14ee602985d70ab144b68969106a743199c9d053b7815e0c729dac27d07494ece093870f063d4ec61e98414a75f04cc29553ad868227a29d5c2df172d4ea61738a4ca277033489d53a7810211029d2d38314dd4e8e01b806ca743175c6c951b58e9a0d548da40df8dc6066416382cf01be0a7a9cfc0cd24dd4e76260852aa73714ec84a852b0e1a0842634c4e309da31a2482c7a112094e667b28f51043e3b5a9cbc7a121ca455a9cac3d708b94e4e17a8efea7231b44573538f811e0072912d22504054e364fd91a91415450641b88310de60d448a0529fa2ae4a7c589535785a61bca53cd11514f1429626290a4a44b48940374f71a6ae3dc29c5c34123c5406e7f98f6f043a406a99cc2810741436e86d8720a2830b4c8a0447d88fa4ce2056c0ad20694e261a98b92a41713149055387807601c29c2c05523cd2c9e4ef8055164d4e0e1738b0e895313dc2544b5f85de2d7a9c0c28717254dfe076809ca6fb13c407b86f700921734100514982ea09f40cc820f121e4522873d0e714f94dee30d86bd0e454de626284c709454dde1728a6695cf03348d34ad9866e0ccc5f5480195b2200457353758676223c25990788f3f0484199879f26d54dce07c826715f54dc6137826915f54d9e8438afd26cd4dbe103809502814db619285c6a6d704841999134a6d3031400e488f8da20cec1c191350fee1454447536786764d968f08515231d4d8e19a918b26654d86800854d1fdd413619980cd25ee4134103535f813e1e149aed08715fa04fc28a91e0a6b713c417286f6a32713c48c947a582420ccc19287a4a3571d1c8d553598ca60dac12d4fbd819204da7a5cee5089a3d2a7a9cf531ece3ef41838fda9ea74d647b083031ea54d6618683051f714d5e7ab86ed1ee54d568148210a6a70ebc24784daa6a308dc1198742a33f131c8cf534f845a08ac167534d81aa02d276fcf871dbe08947cf534b897e1334089524d898a49329a4c0d9008d48ee1e9923aa68f4b6c1015345977a4d0e31b8bb6859b05dc0b982cca68314a409b533f8996124414f82cca67b3e1c7c884971c4521ae261886aa6770f4c0234adf86760cd4563480186662b7a37cc03700e1018e368880080c3018400080628de31bc425886f8a6731954928533795fa4cca8d9c36b0dc6036c17991b291cb2394473801ca16f0ccc19b8a0c8953031c254504f86c6413a6ecd179098a376239ec565216d0e2e381873d0e7e13141c55279864a09a41be51ff8dc61b7414e51db89861542070c53315fa208c28691e0815b0384056801c95bf0cc419a8ade893f070c24f5163836e458a8e9c74f23fd455e2789156a2db13c493c510589ce44122acc4f10ab1445e06991d297e7139c88b46f589e21bd219fc339067d21f62968bf2889b084c43e4407880e113275fc4f122d90f3627891da87570eac1e643c38b4a0f0a0bec5bb1d7d05a60b4817c82b3035c0ac533589e6129a8ebc16123ad059627d8164877f13d41df53338e020cd48f053318c6e144439647a58f4a04fa820c12302a604da744c54108da20e4252868082b305648204c93891a324a37ac6d305be1bd2738ce8906ea0ddc738532f86b227c2996cf6d1f4608547f75191875a0ec48c8532b89e6409a994c5d51c294c9e29c931aa02b404c7d0866d20294c962b4857b0aee15c481f530f83ce062270ac637010238526d3c5290e4135a646a85d5119d211e6b489a286b70d6c98788471d9207046d3532386824c86395931f897604f2815c05320550c46188852aa63b1c2439053038a76123c1d786e326054c6e1d8848f2633049c384852aa4930d04924531788f646be1d683b1235d4c5628284429b4313dc6d053138e0614ec988c3b1091e048c295530f86b636dc77181af1e3d4c360f490aca607036c26d4de9810237a297fc0e3059d43b617291c49027118c8af88130d01128e0cc835d059d0f0e25183c29a8f13ec8844d4196b245da685d0ef0281340e274911499cb141c28a90ec99bb057c3ce4cd999ba3394685821f19b1339610a8ce499bb349466e82191a0534de1a5910099e34bfc678821f044a34da678ccdd044633c2693ccf51abe087c6a04ce799ce351c10f8d268c9f4c0c67646498c9e19242c04cc983320b3265dccb51976088c6644d1d9a3a08646af4ca78c6e02046534d739ade10d46b94caf997633241128caea61705dc0ba8320a61332d465d821f195d45860189160908705ac4215307a23205fa982c53b0a6e1d5a981cd2f043e35323e1c3250f854c060ba82110aee0072672c21319c94bfe6aa8d250442339297ec53b0a6e1a5c3ab4d7183c21a926b3c5950b26163c6b384371ae14bce979817ea2a7454c81b52fb848a0c8297cc6af051d4bde090918ea5eb16740f78188a5d7078c97552f38ef61ec2978c1f50d3e0a12349c5c10d254bbe2e281a68d271a4c0bd4a23881601c24e8c9d10666288a64bc081192d306e60d8aeca5db0d045ef52eb8b8200ec0d352e98c0a082a43cc52d10f1464e0669192a09310f482452638db6498a973d119257546de18491b695b30cec19c833515b14b962968910867f0d0c19f8ae0a5c700bc94e4c1b867a306a96bc2a90f214b4e03b820aa59f00bc0ca52cb8a7214f490c449f8b1619c42d7849f21994b2633892c58b5e177a961c09b04f1))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc1d54fb5886a10bc22a49b9937e0a1c4dc4f81a94e057c1b9879d04d63ed41cb80a301da3e021d5c8050755529e1ce815f06e61c54098879d04d6028c0768d1f1a423deca52c4290a55528e26a8046a24344841da549b8346096a913d49b244d52862ef83b5293f2014426522788d2489a3f6c7ed0f6d5276040949ca1ef015487b549da44e526e25c8444a9334dfc078540784d61a0206fd1930e16037a928c42108ee494286fc4dd04a92dfe1b2873e96570d445bf4abb80aa028254ac62f084211ec82b864d10ba16848c244a18f46421c40d8833094211024c9c5390c9a43fa351c62f08d213a43d087a3210e21144c990e510361e1c4198633013e150c12f85050d4e1a8c22090df090617a425c8a9522ae2caa4c9c4690f46421c422881b0f0e20cc319809f0a86097c28290df0c5e1a9c3518483157626544c99184884b4214a0343cf88f610843268539079e109487f862d077a415a87fc58120de43faa4bc5090a85525603d91d0a52b04d48c151a18276489c284881710664682542d29509aa2a12422c7a3210e206c4198844950b19445425295884211ec94a40b5852202d2744c5d51d11524e3819192a92306849a4548f81b20072a46c18d0c66095a916c48b093648b4411548b8e020f8a16ec5d705b9502ea05871ea9131c0c3a2885ca90f049c985548594ca0b9c582548384363972a40c6bd27e551fe010947d8b1e05fa9f5c19927d551ee3af871da7e2411438e523d8dc648f2a3ccba317b64b945e6541f966a2e1ca0f9366a8ef40dc5e65367864a09a41c0525b88da152289ac20103f217bc43850e790f644d4442476f8ede456c28490e68feb1fd43df5259a4b21ff28bdc6d107c61bdc283925a87c71b448bd420785ca033427685350da24d9c19d831b10f61e4c8c7850d0dee081c1f187a0a8eb410c391547385c60b94523546f89d251baa38c0d3066e0502a37c7f70ffa44d657e8de3226951b60bb817305a151a616c8b8a986308f48c94ad986762b62613cb0b27de2f3258bc4e9162e309c6188be508ce464c2a4863328d220e2a35cbc125ca2ee224fc21f093d51a6252945aa2cb1b448b29332a8cf0d94884d109098a46aaa32c5f30ead518e0da92e2817f02fc530546186ea0de4739545fa6d24282751ceb30e723a8a0cfc19f2675517603d9060a8b7175c137867ea8b339c4748545782ee05d418c5455a0c22e72613cbe5284a309aa29c6c72885514637786d1176931ae40e87a70275203e27882df0da6203a615c5d50bb62c7a60ecc1d08da11846154c1d983a119c6104c6398c611b42308c7498c731ac2338c62a7cb17f49f2544f806e007289aca9b23c121ce19b80d322691b0e36188730bbd4d6623783f2a15306649ac4815902a04fa147c28f2152064aa26c46f01454dce8d98afaa6e302dc96640f981f24dcc9b889dea8970484924544984ce0e02a23c5950855511614293711cf5510e6de9192a8830664371836b059d50fe6de9256a87b13a419d86d1019a4d9c67294279066509c18d543b87763682a1cd19900dd50de1ae82faa86b1324295543387a6460aa18c2e50edd476e23c91db238550be23c8550a85b13ec2a854299786020450143d387a64da23f2c6d301a60ac43f28de30d6250a2a15d3f310f622148438de3285340e4a13c5090a894b4627492d0a40b12cc90254258cc6464a8b1c6d305b20cdc06982b50dee0e0c8b18140a45b0f14916542385b20b94530542185c609b41c152b389d20b64959541f86660cdc5c3541d85c62c2a976c34325d9506e19d941a9a8b1d1c8eb4c9f9a8a347c04c8c9ea8371b4444784b320ed50662b7857b0fb5505e16c8b90a82b45c433f54138dc60d8492b479f84de175c171879ea4f3036c17981148b5b4ccc2d69278a823036c03582f320d5503e35e86f0a81b06640fe540b8d7a1bba08cc5090a0e04fc08c91e0a0ef41dc37954098f12027aa03d06f0a555016040809e8c1b01ec30654038da2218a35bc3af0d6d24169f6890487c70f8c412540185be2e229ffc87b220d4ff64fc86bd27794fee2ea8ba8a7f30b9406686d3066e4fde9f693cf8ff20e0a8c9c6e306d61d0a844c2e509e21b4419d93ce9afb02046be4815a112027a3ccd193102a1e629fac2131dfd4fce36982d90de54fc62cb85f4a7df09bc2eb879ea7db0b9441890e50fc63afc81e90ed040e0ac415a86af01520a3c8548842a1b71c0c3a290db1b694fae1ae825aa6cb421c57e936481571d1405553e98d9218ac39153e78026067c072905d05a14f962ed8e8a87a7222c1e940b38166069a9f1c5690ae217da9f0cf131fa606b479e53df8ae215ec37393528ae715ac2b985f4a7bb15a42b885f491231f742fa42cd8a46036c166935311221ee29edc1e721894f660a593d384fa4f4a9ebc0591bc94f5603a8d908ecf02e43b353d382c61d4c1d252698da21c041a0917a8713049c38493d3072e0e2493453d3a37a4edc42b53d18aca15b42fb53b78e12049c1a493b71f794f3e379887b210e2bf48fc918e8817102c2fe53cd815e0a7a9e5c70704214f260b19188a78f447c18e43d387a6324a9e2c21f1e2d4f0e7e38f7f043e3bc2905c203121e482a9e0c177052206929dfc3ad2636130425353bda07a497491553bb90e21b242d484aaa02f175480b520b840607e42e09044869f) (ReplayFast.packedGroup 6 0x2ed2340c0bf17110b26133826d15f50a0e24690af1b4102fe34080bf0ea218bc39286bd10ba1c1429282830da213a416486cb0b4210e422f91410a910b2634080bf0ea2217431787250e0e1c2410887050df60b24141815f0d921a8c3a887250d7a1b44274828124ee0b4c9028729110a18cc6f189070d4d1a8e8d488c91196461414083510c92068c12a4681817e1d4442e870905920a0c143872702be13a44dc88c7118a29d454a8121068229e2316cde30a910b2614180bf0ea218bc42e87090e4a1af406691a9050e2e1c4fd80cd0da213a431682e70592455a316c0cd23522cac581447d88424aa2141c15f017e13a41418751265e26fc46c88d70c5e217454a87250e122a6435e8a8d08d2020409085490d4604fc09d883705020cbc25d883126ae0e72212c48d0a72108423d864d08490eae29c913e850702fc3a883ab265e0334274862f10ba1c942928705026a0a0c9d581a51782120c8c184390b421b2a141c0bf0ea218bc392885d026a0eac99780cd02be13a431691830d9221c423e82d305ce253c4a88b13230a0a0c2f492248c5b1d4442e87050a4a18bc39280cd09d21b2c2d0843908be152441b835121ca4a7a23ec1a517810fde210847c878314e4210847b0c9a415c316862721fd0efe234927087574cbc50540bf82be02fc53780bf265e0eac9c08bda8757057c05f83ab019a1b448d48a07077e2e8c3848349024e0c7c107831d05220a4c98580cd09d225145858bbd08de46540d28549161e0b4c419883703324de41e09087102e20c435e86c9247e1bbc3ed8bc70b9a1b9433083d50b950efe06691a917460efc9c18bcd24ce2c3a1dfc3890e120d24093831f063a0a44149930b019a2f344a29037229220cc5de9087102e11bc91f8bc70a72108429584cb21750eae05f932f17b506962378055235902fe1fb81a5265e02fa15ec081245102fe27484730a9220e42528837106220cc57e815f14e602fc46188c10da2244c9c58a63024e0d24384831d063e0a4c148820f149a09ac15e8a670baa1bbc9bd8680857b0efc63686b7111621c41c98397057a0eaa489c6d109d211cc2a48839094a20dc418815f14d614b44888a63148e299c2ea8912948f049c1a48709063a0a44149831f02be0e244619149148e175c489cc790ddd0fde0d2815f136d0eae6938c92834b033499784e9034a0eac1fb8473205a20cc41b883123024394690908709d2244c368828712463e045c54913819a455c589801112250eae99781a507ee0334816883721ca20c4419908702be215c48986d1050e46a45c383ab171d244e066915716262e5c915903d1d7e0f345d386bd0b9a0124384872304fa4d1a1fbca0b050e27e20d2c3f718124cbc48983490602484427480cd08e640b441b8831230243946909157024e347c3688f8112622c1c38482ef26f20c7c18e820f05260a441e086c903493e0606684f52306429c1dd80b7018a1af407886ef0092173435b84149a3f0d240938b1317821c248c190a7063e03143638d1e9a43015487b921f01e1347e177895122910f0614983c098134cbc1fb891314161b441a48127019a1c2418f831d041e3022636c3bf034930261488293114a228c2748b0b13fe175492d91950b9e20dc4e982d310624de437786bd0783409c1e093c096170efc2e882d30349244e0668d2106a2244c8d4902d106e43948c0883108e613a48ab8b0305de06641638b0b21ee2e6c8c190c3214d2c2e35e90a71736451c9c249139a420334816883721ca455c8c0883110660d44843847309d22e9c5898121027601ec040827d0332096c5e5863320c22f0487b9385016e41522e8d183214e02dc60445cf89d2175492d846d106e4dc486343f7819a057c27483f7024e0d244898473205a20dc41c88312302439425291570e120e2418f831d05260a442e78c7921ee24e458591491771173e63686d1075740b441c84a5107e1e2441b9181106220d42f2883308e613a463c90f70de61bbc2e785d1075531e60af83890e12049c1b986bd21c21c8c1cc861b1a3e1e72636c0cd205a20dc8729157265e2c4c1a4870902be0e248168839094a20fc3c4847318da1c8c39086bd0732529c43e4c6d92a2049c1a48709063a0a44149831f0712186c5a3826b22922b74340491387ee0d24093932f02be1c241c4831f063a0a4c1488913140613a481b8a0b114a20dc36888310dde45b42ea89d3229227fa489c3490e12057c1c486bd0e46049c384831f0c1e0c7498588a505220a4c48943f7a65e13a46908473205a20cc41a8837107e421c2f2883123021e241fb90f718da1b4490e86f30dde173c2e883ab173d31b61a884e91a4211cc81688371062460487b8833210e03347c08c3518da048409d807b0102418463c4f819a4211cc8168837019a43948ab883f0f1221f4589801104fa3e021fbd32f1a420334816883721ca20e4252883110660d44843847307ee487436886bd22ae2c0c008819904fa4df43768b3704d619fc34086330c3609549e5872287ef4cbc690902d106e43948c08833210e11cc1fb8bd0a0ab40b441c84a5106e439423980cd09d2456c07886ed24690fde06684e9174e048409d807b01022f2c8308add07ee51aa690c0cd2719347e13586810dda347c7bd8d2120a90eae0668535091614b443e8499104602ec9bf83b50102)) (q (ReplayFast.packedGroup 6 0xb4c902920c882f12a43638da107660eb42d286bd2876031c27b80db09d21b4419d86510a8a1524284850708be1cac449889710621ac4379813f05c601ec20b846108de280445184210c9a47bc23e44179b420eb425485a52876031c27b848d125e2c1c20b88d70a7210843269069240d194619d86d109d220cc41b908715fa4d74418918123c21cbc03d86f30a2a18cc169813d08fa045425c8049082e0fcc230846f1401105e5db808113fd0f3e05f84e9082e40dc2a483cf09365224325943b0ca11cee2348c40879f13a420b8549206e034405f853f027204d40988167079e192c8c18651945211cc62b464b918a28942398c46879f117c8d783cf08de256c4558a290a7210843269085091a481a1e7c3cf0c96310c514846907ee3132325c45f1b42460c2168a251896304c23486d110c6525462043cf88be46bc59c8913188628a44be83cf08d2313220bc0d1017e20e4252849b0fde105a322c7030e8a1cec328864b0a76123427b864509b600541ec49b99a96086468849799ffe3d8c10b8f9092b711bc2308a268a07036c1798cc8882f02fc281841701a2126c41b8831017e256c1b0928f0526049c384831f0a764c6c91e80ab0dc6036c12188c923660b3c3188c2b05a6503c391495b8e12049c20b80bf0a7e256c3ab88c50e42186c21784351ae635b4295495b8e1218bc39186bd082e126c41b883101a202fc2748135094651442ed8b0492b315a42bd86ca89470bcc09386810e124c2c06d84a326f2134446b931b0039244e09386810e122174317930b277e4fa4141801d10e213442678cf10d221a743ed81a10b95235e0329278918b11bc2368a2c882f126c41c84a501a202fc20b87efa4421c0c8d98bb113fa2c1413884730bae505220bc417017e140e4198afd0a051f96317848308711b0e24886ca8a072ed49c58b98882f034424d80bf0a06105a2d8c1032501140e384923d024e0d8418f928f05220a4c29d931b0dc64c2c06d8243003a2324118824923660b3c318818302161c8c99d859906b62c6a20bc1270e124c2c05f80d110662bf441f87890936140c41b88310a7e04d42d8875721c23b7420b45b18e124c2c31787230d7a16c2340c291269916c62748bb5125a2ea44fe86d1079e50443798bab160a02048b545038952368436385a5075a0eec51289790a06304c9c58c4b0e06510a281cda1077612a42d281270e120a0c21b8b3910e214e46788c4104be1bfa24dc0bf0a7e04e40b34459824e1c248708edd2616105ea0c86ca85bb460441884f722dd0a3e033801c84df1c9c368875728150416210845881a313a4068868101a6041416c833704c222041c1811d04ce2d0a097d03d14c9041613780bf09d2041481b854924b611cc51292951451041609c853f017e059c1378681050e1b4c06984e90a6a20cc41a8837210e1794418922b05ba0a3c05b8101018e04bc0828bad091614b4412849d176a2e64495892d13fa2c141e286bd0a761c3c3918b390c3618a420b826b1d122ea220bc49b076648b420885f10bd6109c87f428f9066421c9158839094a20dc41886d309d20a3c2ea846d13fa2e6438488c4851f13a441b8831051e0b744199087245620e425282870da6034c29a8bad091620941e28bb5173227f45828ba90e1e11cc27e806b118a173420b843308290a3e36984a923061af49fd86ee84df034405f8bb084c30b6427480d3066e22041c192b30da609bc13482610a8a1524284867b22ba40e2130c6d301a620cc41b90870fc220c49158141056a1bdc19680310b664a943f7411d89d250ac16c83370fca1abc069888107061b4c29a811d0a8a40dc2a485090a0640e43d088310fc6209437b82b507c2161c2d881b70d85047616c833707061b4c0698833106e421c3f08831245640e40a09163056a1bdc08e803104c216cc14748c58dde1af43918b390c36501a351c0cd21d91a064fc8681017e03442748b930d4611cc0938549107e1ffca0f46a389d22e4c2398549107e1e24430809f00f6020435187030e12235a351cb8d0a721084351852b118a132491948098f1e202224cc52d0931241e210943508b9235e274853f02721d5c56c83711fbe235c2398549201a20cc41f843515fa1ffc39086fb23c22fac9b38b5691af2f9c1928b5291934c2ca1f48c58a7e1d5c607872108e610d46b6910a8d4714fc393833b0eae1c8421a842f221613246b68d6308961a8c50b846714252186139826716a51a8e239846917f910960cd934881a302fc274853f027218bc35180d1050e50ac35e94890e461c240b384a917a24a0c5d340d181a252245cb40d193f21b4435181390a7e02fc0b3842509d204d40688da10952460c219842d0d7a218443d88330de61524237946890c30cec57e935d266601ec04091d117c503460688a0d25ca2852068d48915b251bc31784e910c240dc41980d115fa1af48f086fb0e4521865f28b4f0e530c94a244425a9122e5c4fc86a3067618bc38487230d7a13a409a842501a240dc5c740d19066034403f935c884b1c24093930b23064efc212833b166a2e2c5c6826708de02049af46ff88d25012068c6d10cce20cc41a8837210e2bf49ae85e510624784397807b010201f437785150a0e1bfc31985af0c7e04f443080d108fa2fe44ac895b09321274013875c8d4702fc34082872912) (ReplayFast.packedGroup 6 0x261408084210756123422c83c18c5e11ec2f383c10e4616944c94a198342057c0688709024e31845f7810123ee0eac419848d206e3162483c46914fa4a5a24cca190e1206840af812701a214fc48389bf0756126424684598eae11624dfc1a101a226fc81b8a7916160cec5a74b53a876319a585cc85287631ca4dfc0d1179220cc4df8a7c920f1c240938b29164214e41d58b0b120d2c865908833206e29e45a7c88918ce50ec63b4889810211a444485490a121414257813f24124e9a590ca7d16412ca619b833b18212c8663e91f717fd28660d0815f01a22862585c9e325f60c7251ec4b31615286638481270a7e318408083ab093213243ab8a1923850406629808108d2244c4198101210e205c9148c5c922740dc81884a398b250ec62441018e1218bc39186bd18a628f45f7883f0f122ce44898c5909be378405b84a302022c82489c0c712252c6e2848546962f14b45464b0b810231ac2214b0781024c545464b0388ce280254cc66314e92a3604084691112151c19788330e86421c40b8633244d28e68fb8a3889430f1c250479b86761e6a53ec4690b6112d609f81410a2a12d253cc46f2061222623485470b6220ca42fc4690102139c42f83c71066128440b888894eb0d9492b4a6ba10e2bf4396872f0a2a4c7a523c33b0fee1ff44408afd1bc62a6c25a4a3d8686020423491170b62141c51cc8330a8d28de05780c8945343a48164a258eca4b6c3914a17a06e152464084731471285614993c0942731ec2398a36941b1c2495849e193c2015459449e38926124414e49bf86762f724bec0d117b10b5616a838292b71cbc25b933091af1af43d643898f264394843883707112316830823d24a122ae21093948343068429f81392546059a16dc05305b51fbe6f186b1071329f4284918e863713ac06683430db6047c6728509063506860688a7117ba04e429f816701a2049c384834b25624c2c5ec8a09129a11cc8168833210e205c57e82bd224e2f245ca8539084214ac265848d0712222c16782cb03424a1a05dc2710145014602880bb01e11a06694852a85b70b6c07b4647819a20fc3c4883721ca526407b462d8b4a10e22f6c4eb019a20fc3c4883721ca014ca4c902a8bcf1c4c32384988b63205c8438081028204fc25c91be893703340a044998a72108423d9435238511f6a008a6488b713a4873441786ba526c3ed43cf85ca29ca1d9cce5019a13a43689365284d0a3e26a845a84c317b4147411d84c20472147c5e70b010a0e16c83370705040613186fe81a30f3c1d9841701a204e429f80bf02ce04048d987032326198c14790370a7604c4141941d184d0a3e1998121106620fc84387ff027e0a3c17193ef070609b450344178202488406843b381a20f3c08081390a7e02fc0b383b3206e13a42a4870301b61b8c151922123660dac8c9866308fa049c18f85b1082d11f660e943b162d105e38191930cc6036c371836b28da488429d812726362194340831f0506090c00e8c6300ce4cea1d9c1350202034438191930c6604e429f80bf02ce46cc9108839094a0f3c20b89fb17460ecc58144178e06464c32f80db0dc60daca3691b3244220dc418853b024e4c6c43282850d020c7c3ed8183048618c400e82cf0e460b4c08586bd0b321bc41ad933b1b250ece239945a84df123c950413d819a0b949b54101879e034405f853f027a04041d9875708b2282c274826f206e20fc3ff8ba7066651e49b38b468767040450583cf027a04042748bd1206e20cc84383b302420ccc09f911500f6490c5e543b3879e126c09e810101a22e9c505862f0e121c8c35e84e917a214b481b8835107e17943c4849d093202dc1d9905709460b2437f8bca85bb09cc744426f990630d423983330a9220fc3ff936716f1040609e83cf01a202fc29f81010eae116419d84e90a7e51e416e852d206e2444419883713f62bf49ae88310102478403d94550df62e6c2ea826e85bb13a45cf8a03271611cc316889682030f3c09e81010da213a416e8833206e15245cf8a0308de11a44318bb928ba2f0a16ec33b0da213a457e935d23c24ccc397807b0a2a27ec319911508fa2e72080c0d1079e126c09e862f06761b4427487090e461af44ac82dd0a8a40dc2a485070e56224c41886f30dde0b4c2e68a03020211bc5dc42dd8c5e1c2439186bd06761b442748833106a20dc57e935d0bca20c4397807b0de618cc171847d051e128c05b8a9d28510a3e4e980811611040609387092616120c147810121461ee2147c1270e124c2c06d8681051e41aa09ec0d10936036c1e784e928760b7409e8bc1082e152492d846f1479105ea1d84a90d7a036c09e8bc11b420ecc41b841717b519462398548827b36841d984a90d7a031c27b84e90676194409e854924b611bc503413d86761b442748833106e421c57e88312302105c8f086f30a2a0b4c09e8115140e12e402493588ca350ec27486510a9227fc2398bbc8ca31b44a1d883315fa4784999872f0df64d145cd85390c4b049c141441788da40ba16ec49b079e0344274841705ba1524312841728762f0216ec0d1079e126c20b8da107660eb425485a50d7a50ec063848d106620dc843881717820b745e58539084211ec3268131129e481a16ed181106213dc06d84e908c20f1c16e83f30bb6012493c811513c6))) (q (q (ReplayFast.packedGroup 6 0x176e9d08d930bb62ef258dc6b505352c66381874500892c5e09a80ac961716142d983ef0cea177a583c58910862b661da8abb900a1eda552c1f11547042c0364aa18f5605fa54ece3b0426397254bc4b309720fd254ac12b0e1e414c85840eb89de12e407583f4951f09cc83c4a8b83664b5a542ccc1198614aa195c469065529fe29e9310947b28645ac9332943313a42a44a17902e2bf42894a1389e20b9437949bf8e9a03d24d8c15f05e244da4d7ced91dde06dc761414d824605324d6c34b286d267638187470e3d264e1b994232065263e36d82b492e711bc55d482190420bea39bc34d21651cc637187428a27111422184b723f5050e289872b1126225c41286b10a1e050a289c5150a1a420c0a1444790662bf499988370da2033c19c93ec828311a43a5883316361cda09fc141027e12e425d85130a2a111c89187308eb320cc3ac497182c645e24b7c1572069244e1f683b4920f192c622847118b52326199812109d241348c7813d210e026c86c44b58e9a0e7a251c121066604fa06fc33b096902e606880df0172057c53c9037094504ee04788aa81bf037c0af8833210e1bfc08080d1183248ac5f7813b1113198ca49413b8202034460c885f18c1037e41990870dfe197408080d10a7e04e40b380b9111248ac1ac813b14fe2a8c3718663252649441cc83971526037c52580750bfa09c402b91689113197408080d11515215e199875c908b048438091730a9112d657e908709692006400834106663152400cc15067630ba3acc141027e12cca4b474b902e421ca4e47418f46211440d84af08891cde2a385490a0a28f237fc0d10e821bfc234948914251bfe37f80d117911bfe3a087030e6e1bfc3ae815f01a20cf41998bef0dc6464c3198b07245e244a3a0c6ff02be040406888010e8211a43a5474181a21bfc0af810110021d040908c5318fa1c046c6879b0a5a20cc63b8a7916a51d2e068815f0e821d2c3ac4801987e306461687eb86761f9e234875d8b621d6641988888e830d043a0474ba10e512c2d887418666318237fc65d01a229c232ec53f027203a40b3932f0171196e87792f68caf215c17d464780d248ea312c7471bb117b656c88008bcf137c54e45d989d231a2250c4ed24a9116616f8aa0880f11ac91b43bf85be468a1adc46523bd0cae239846f18c90686911874082771d2c54240bb89ce11bc04084a0817304e429f81670202034432e80b9106640dc619899d133e32142038341142e22243a88a9518ed02e632e81390a7e059c1b9810101a2421c1df80b90176179ca2e84588177034408081390a7e059c1b9865d077e02e440b9087151625c44ba81a1186630ec4c78907019a14b4239883f0a72108483092510f1201ec04e85ed0276196c33080491632046c5af85f1121e124490340b9a10e14fc5478657142e11bc41b883f21ca1e24195885f08b248ac55289ad13623224642807d00fe033402a81a500a203c405c875d0fce02ec175432b8a7e2a3c50b883721ca11bc5458c3f12de25cc6198c3b06b6189406681a50636014405c864700fa01fc3ae87590fce1fac175832b0352176403a85fd1b990efe843865d027214fc0b3837302020344958862f0ea21c1c3ce8211077e120c8d7901b08d21bfc42f85e7135e2a5237fc971152a30b21dfc1390a7e059c958862f0ea21c1c08082110cba0dcc3ce80d10cae11bc53c901b107e11ec3c485e7077d197606886ff119220cc53c92950cb9263e545902d18751976637902d1525179e2f3865c920f30fc61d8c2d08e60af2464c0d10e6e2f7442fc12115fa421c38093228e6f03440808ba48dff04e429f81670202034431787510e4a1b2409a91830dfe421c4198a79132231cc611898f06822a544448c668dff04e429f816725621c1438385250202034432b8a79107e1e241df85e70cba11ec326903e8cbb31f490e8a96877f04e429f81670ea20404068897112ea0d6c54a83bf1859195e6398a93243a308a22cc121027e04ec1a084588c4b2a2c1ad80cd09d603c22f3c0810242492409d8459819a2a921adcc2300aa2a2a0d0ca8b17d20c6c61f410181a22824080870908b248f433181a102021164384812706c20c741488293063e48f406d86e30a76126498d94892616057c0688243059e042c17982851192219400e81830c62524499d872324a60d6c5988b171665116622c81010a764c6c09387092616068406885e70756124c24886250cba195c8218edd0e461ce49e34625824e1c2406881a1020211642f383ab099629d22f3c53b09324c6ca4481270e124c2c312827306ca179c18f8659049208c437f8737066e38040408bc88e6f2ffc58b8c048dff1cdc76e912a8c4b30346408c7b066e241a2f3c53b26365224093870926160d9418f8743041e131426584d50dba1b84895852b20861c8c2cc85a50852103c2f38473172a0cdc80590090cd2401a2f3cc0d190231bc63d80d30a5a217a24cc7090c49116608081a102be0344a448709024e31742398913107e1e241b28b3904d61bfc62983ab0cc648e2080c1a102be12640808709024e14fc4df853907564c6c24683c108b1126608084990342057c06881270e124c2c29f8b29164214e41d5931b09220f043ab87210cc2410a1e0c4210e124c2c1e041018342057c0688a19024e1c24985853f18c2) (ReplayFast.packedGroup 6 0x17a583c3ed00462c1a72bc61b1d9e060c7a04e498d420a12362c0270d8938d67678e351c92396c72e82232136395a724cecf1c6a060c7678e350eca3b3c71a8e5d0446395c0f48e6503a239242d9900b1cc2079c6c280231fee06a42c683db1cd61bb42f0884d100a244a2fdc0270bf5402e767906d1c693fde7678e351fee41b47304ff79d9e38d47fb900b203607940f48e651b0a0fb472d87651cd61bb45df501b9d9e060c71a500d805e16cc0de81949fef3fdc805ce57044639727fbcecf05ea38d2404d09d004e125c40440ff807203fc0364f9184722fba7c0c1b10b6600c493f4f698b66320e0188c82815302a497c4f4d901a1df402f4f419c6a390c10e8e3a9ddf08ec84b4e679cce3b3e11294829ccf399c10c8e989d6316cc6414c79a182210a54eceb11d9e31e410a8a9c901320240604ecf9d62395c71a821f1cb93ac696d82d585aa3ac473382151d313ac611182171cb90b5672b8e7d043a39ca136c26d05a91e6606684f105ca175423880550f322f4254bc6d327d91d9e02a82e508e217541c187f9230243942e9ca9717a11166067845881e30cec535407f9d5e3ab43348eb080fb0584a16405189ca033402a805101420fd4078807d00fe174c3b345138f4e22643d1881b010218dc2894d93a4ca05a2617c33b14d6453a600c2e526c5249602a84650139045606384f702290df60a980d708060df482080c3124a24f449d9244948f0f1c2328444924b30cc49290410186054c06b840312a2253c9224939985e4a22492cc01124a11a445188a51b264102492d041018e030c0a980d7080624e482080c302a6035c2019113251220cc57e832f24260d8c4928a4722ee24a2523c52d09be1c9c52392450e02249a738c7890ffe0e0c76780a0980341040618c0102a6035c73884029d9f0b4c02490669ce324d44999244927324e449b9244948f484c922892524da253a3f1c52d148d12e635e905886fb0df46a2815312a2253c06b840302463b3a1bec153285a035c201911309721f8c72f847904a20df45e14e5f82a6048c3ef47e382a621a225cc15310d212e2271c53d24264f7a25ccc011cbe138c0a984fb22260cbc06b840302ca154c128837d176e2f1c5d585d524260d8c5c68b9d05b2522a1bec4fb02a6154c0b28e5f0da250b422f80d7080601ec8898e711126225444c87e310361ffc7778637088a12e41e38ba913fe09cc1b18ba917360cbc909824504722e2ca348f4d05620c1c1be4eef89f6054c2a980d70806048c4a089451d9f02343dc8d809ce31b4419791e10e5e1c0431b83631745397e0a9886909f6054c2a98bd9285a117c06b840300f6444c1978bbf08f22f2431b83c7088a206c44a872d0e5e1c0436d8ba50fb22e52600c15301ae024420141a1a51612b20aecc01034103be0ae90d481d7479c05b80ef01e21bb40754e0184c6459a2a3cb290a8d378603d86631869376602a944c9b5b035c64282392225364e06b8c85018649126c6d1bd015b0d8c0564d73819a0b944474d63a1ca4f3a4dfc163137d34868cf81169a3f13542084ce582ee05cc16349138b12244a664c12b0e1e0d9c18f420b8b6a181c1054cc3a18242ac845855b07f11f7626784c309ae13243ee81f507fe17e2642c1530805320e0c9924f0bb93206368872e98fb3da41f68dac98f70fb47824c799cae39cc10c8e3698ef0dbc04887430a4a14a422e84d702a131ce4f1852a98db01ac8334c6b833242a432990de9077175c41d406388d6018a634c17702ea0c8a633c2671165319607c8b3918ca2c7c13589d698cb098c1328a2c98c7048c0494c6182e605d412b4c5b81aa523a62cc2731cfd315e62b85011fda19a47f74c579fe23fdc33a8ffc889b315c53d844d1e81315e76d8efb042e3b3a629cfcb1dfe06b479c4c4da00a1bb47fd4c4b838a06e47624c499e5e06b477b4a57878e11940408a568e9711ac3a54c45a76e46f2621c2f102be440a35ccc09064115be1ab93388a071d5495f444984fe1d949424381a4b20e021ecc0db0a064abc032829f0ade124435c84db0a5611241ec4c3fa3aa160261ac479020930ce1b79112985f285c4194a4789d2473c999487f8fee291c43f8afd096247e2616c33528de4d9a60cc709024e30625bcc36916f130ae1ab9112984f1c849e58c1280cf036403390669833442c98e40f3819e0b7c07947c185ae1f02609d0011dfe086c7b24845908a217c419462582ae1892608d2910e85303e9b1867b147918b6242862f0e9e1c8439291d30a4a18b2606d4591ce251847434c098696084243ad0eb07f11b162c886c48ed3181496946c5892e17ec43a86c488eb19ac21e847485831abc0548768800f131c1608006907b010c7488303061a39720d3c2251079010e18183071cbd001e00381a70086136a602d2e702fd2ffe2da81ab22c119b66228465189d1876336861c97fb19ac30e4bf997f200940148e2697f338640138ef497df4e8c01b911301252fae2c5817e97d306b40bf4be78f7e1f24105c1930012082a5f2c2d725a92f8e27c854e97a313bc88e4b9f89fa1adc00e806708212e3e02a93d495130d5c5444b7981c602445acc12302a12d4e3a792c6969f1a542fe4b33815202f2598cdd507da3faa3bcc77900c12ca65be809e96431b4496045c989d217542a085c90ddd249649289232489)) (q (ReplayFast.packedGroup 6 0xd6e36d86d31709095e0288b34827f04fc0b18ab1027e01444f2816104ae2cd41ad8a5b0e9e1f1c43b84c514a236d49318b4686b72ce419b82d706b617fc31a874f0ba636d426287c68c6b2e0c3a3905b16d2015438e90511bc22dba2ffc6d3066e034c2ff435ba18e0d6c5a1848716750d6e06982d711062f443c9908724560d6c3178b8086b71c8498e870316cd095e59c866706b6095c4f38a4f10c21e646b98b4b0a6a2d5a12bc66716720b64345874704ae416c31a89eb0baa0bec7ea425785b20cdc069825704e60a0c9b58a53101f2a5c3fc468b85b21b4c19b80d30d1609cc141936b111e1fe49f68a5e8d171b4c19b80d3136a27dc2ffd26312090d6e4f2827306b62cd22acc38322aa2f421adc0d3066e293416b835b07061fdc8fb8b8516d614d63a3905a86b7015427782d71ac603da103c2730672256c8a7414385be033c369833926c64fda09fc051040e13ec2a981651672351c841813f13ea270c4f389f7153e27cc16c90c2827f13ec2a8845f0aa6059459c8d4702862acc5c98b57027e11e45a6414389f6154c0b28b391a8e420c1ed814315822b0c55f8f2709da0b6419c8a8e828713ec2a8845f0aa6059459c8d47210617fc0a18b81170a04fc23c8b708287034c29a84ed0da6095c5c1847916de0f1c040814284af1b4c16c8273220e2ab4141420780a2081c12b8a5d147e293c818835b0ea61d3c3a38b3914b6321452f435b94ba1b4c84184ed0a6e1554668847918322954528835b2455095e103908307b613bc02a825715822acc06783cd0ab21b4c3b98f270e9e2d4c6698ccf104e2ae212bc207210601541ed825701ea2e3c6c889170d162d545c0880f1d1e052c0f88c591671203e16982d727a62ce2345c20704ae420c1ed8b8f0aaa015440787850d164cbc75c8b390baa519c8268b62901f03d4841889f27b22ce212bd0830ea61d3c3a38b39113e1e12103d08313ea270c4da89e709da0b7c40785550ea61d3c3a38b3913e61e1410385ff0baa095a407c0cd0a6a27d416f86d32106121423c89f313da175488383c710f6203c8fb8ccf0e8e27da44fc88317261e645aa4883819a47dc16b90ba8f0b2e145ab89f714be2dd45c146fb8cae264c74745ff866e0cec5ab405180a217fa31ac70328f517fe8fa8b468ba72ce48eb905b14be2db44fb80550f3241345c1887716cd14461e384630c6e14448f645158122490a20cc0550baa11c48838883110a2abc20c85d281f309cc9b1405181f2014452643d98e9e1f1a028c3d912362ce419d86fb122e420c277805113ea27cc2ea820705ca095e28a83e280a3246c59c80f907b21bec48b908300a2157c2ff905708f22432028c33b019a095c44f870115ce48748d4885f096e1b5436c87a7123224745c08b7710221e143c9889908e209cc02886350e59246e37d908307b60f6407c875306a203d46228b2b1d522e3c9d649178e9e4afa37dc6fb0e9e245c8f8862c922f121437d490d8e3a2dc237dc3d902c61bec59c489f96c62d944f482731ae51bee4f28b450bff35cc2b9c27316850f661ec815715610f669098ab084af1c24093835d1f7a0a4418e40f982c2484c558816109f6154c0b282570ae6058484183db15fe01f48eb85ff15f62ce406d84fb022e0f6401d8183050a03e478f8ee30af306b47be457382c2420c1ed84fb0aa62bfc0b28b3906760b4c2b984ed01f241e22b9c16121060f6c57f807d23ae17fc59c944517010f660b0908307b6036c27d8071022d095e0b080db09f614dc1798113022e030c03282570e124c6c166d4870039095e27d816101b60bcc08b80650226030c0cc85532106484c03e8537267e0b3436686e504ae11e4631890320d2246c1ed87270af215cc48b890d113e1994994425780ca030c0b084fb0aa601f48eb816516720cec8418537294a1bec38b87150e56224c8c08537294a1494024845f08f210cc0498e572602095c97881e70b56240c903891b122e24342769142859b036c17981130186045c16683d8a18f1d3c5c04dc585ce3712640c6d105ca44b464050c3a3ee4ffa621c6df05260b2a3f8c281188503c607887f08eab13ec3aa8970a1771e4c5e850b3952a47aa854c85f230d428e235813e8d7f1afc971495b95fa205c31b846b12b5421603d9144990b09cc16c888e827f0cec09f451381ae321209fc6370a26020409f508390d22cea835c23d0476053282bc2e516891b0688c88428d7f44648dd419d8d821afc0ce475f86ae0532287c35b104a143c937471d810211941e380cd242e2f42345c7030ebe45e495e84c5212e1a2c38e505589de01548784f27957e2b042ea8ab69ca71b4ca3880d306b51d6672981c71c6502ee04080bb14fa1d62489c0231225039e00b801b01ce4d4a78dcf2703863c6a829cc4b1b454106249848d0a463ef281fc4eb05b7033c16d503982aa40d61ab90b2a063293c0698a3ea05f0124826502b8296058c07a501b816e2f92522c7031489209e1e388269d9f00c484580830f061ef271acecf1c6a186c7a04e578a561c0c8384c838b6606ec6414e359cae38d410e906d1d25402e076801f00bd3fde26d82c301653e462d785df18f2212a735c82d0c7d398637c823d24a23e4272bce35042e0874767861b1e8239cc72b81e703d207446c48e97160e393a72ed0c110a21df496785e105be) (q (ReplayFast.packedGroup 6 0x5c1e5416f87b60eb4419883715fa20c4872933302de145c27a828b204e02dc35e8993240a43b416e416f90662bf499983a70036005c16e816f07972394989896082df0b94296848b107e1ffc41b90e5106220cc3f084e90a621b4c1988ebf019e0f345f288231af60e0c0b782b1039e0f2c8db841f2095145e4779313134112ee00d8017065e0cc488988e482930c2c99280bb125a24d425d84fd260613a42718549147a20fc4d588b704e6052442b88f689774c94496830b126a138c51e84bb05ba215c44d44bba64a13a449689350616138c2a48833210e28f46ed84ba89c711a423388b289770c2c25d875d11e512ee47180e3264a13a4496893508ce152441f878906d22d6403d9313116e09cc04f446191a60b742338a3c81af14f406b911306de4f7a185c0bb075a0ec43f2430986620b6436984e90a620e9c2a48a3d106620dc41f90870fc220c487287ff24564fcc37b837f0b0e0b7406783cd17ca05bc15a82b1003e16cc185830905820674245852d083a145a16ec8b92626236215ec4f5204d056e02492008293048c06b911302a60524197807b1ce103861988826817724b449a86fb01c202ec0ad82bd134a2644273863511aa496c419908715fa376c43d88f5262626ca15ec0bb0c6a24b437d80e101760af449a815b09d2119c2a4893502b620cc41b908715fa20c499982dd119e236423080cb0976441416982d905c6231ca2088ba88c31ed498988b885bb0b946ed85cf09c623b20adc98d1352268c27684610c6a234c51e8549135620cc8438ddb262623ca05dc92d0df6038405d93dd126a15dc2b882dd1312266c2ea85430cca1d5c0ad89a08a8724d449680e10df602ec2ec82dd2626266447783330242445450142dd925a1bec07080bb126a0b744c5898d08ce150c49088ec8a874a244198afd2666138e989899485bb038449686fb0176176449a82bd0a5a11842a1883315fa4ccc27182dc8ebb4c4c4d544e3a7ba12249898757202e26aa16ec92d0df6038405d8935057a11842ec8543107e1ffc1d683b1091210e430d82dd0666048488a875d26ce228216ec8f305ba227215ec0e10df64f7442382bd262614ec38188f104de265c49a80171162318c24480811c210af62bb8571134624d44d386650eae056e31b901e817724d44d289a9133e119c944883315fa21ec4d99313017622d2070c6fb125a245c15e80e102b6055c49a899113660f1c231887b0c6e224c44a90e51036111403d8403242622d427180cb12be235416b8bd082b703840ab89352426138c3b38335266618dc44988952302206c25288af1136056c46748af8c6e0b946408957040e22ba3b3c995116e258446c827306621d9a271c15709c503864c689a913561b442768935078e055c90988b317260b6407088d309c713ec27142bd922e1bec4968935057a23cc4d489ab2666225c358944b11650af648b892d126a0af44c889b311ea0f1c231887b0c6e225440d8445010222d215ec917125a24d415e88ed11ee4ccc31b8893112a460440d84a502b6227215ec92d0aee1bec2b889170cca4f7449a82bd09da17544da82e512de49a445b49b58baa24d400b8093136a236470a889a936b17540b08eb71be218dc04088b6857b26549998895112e206c358921d119e01f4457845f0579245e498892d0df64c4c6a28017126a024c48b496f9bb61e8c3c380cd02420ccc23280550102295c82690f1014219c44d44917802e01bc29b93dd0762123c38187470a56046c48b889b1172234c0408d691c2d245e1e383ad09de245c1998ddb0f4220c48c0896f116a22cc17294310baa118c05b83f10de24cd424b8a0292df01546be491791ea227447980550baa379237dc6fb122d138e06b84e2922f245c498492189d20ccc0909115115d247e0718b58923b0dac371827f18d5246e35086970f8d245e1808577042224d4496893d08c215a48d7862f2912245c192891b0d4221c4226491b926a118448b8325060215a4613818904fe0c042bb8211122e0c9448ccf651f26085c8004917923e28f449040bb934a23d44c88469066602ea486c7652655056e23584ed0baa0f1c0ad40439d22010c741490582424e7a183ce9f1cda0c1c742486182420a8c93188608ebb22cc4d1875d11e5227e23484671461223e00d80171726229c472846b0eb921ee19a887a910724d400b8469010202ec37f8093251237bc4c48483133521ee38086370e5921864d389a1159e2582413c121159d1f1e1d683b108711e1629b812704dd1a2e384868a8df712148d7468b8a7a04ac13746438a6e4c6a320ce671e8118d61d68da08ba7148428d84da8ab7139c8c645598c82156c3214407866630f21adc0cd20a9095e3718756836b09141ce415b880e457a09fc16b0b6a42fa077cd97036a3b12056c0511681018e233863712710146028813f04ae03bc0ab837d21061d4c59c87470e9e14dc03180ad13ea27dc4f98339190218cc31b91db13d902b61ad8709263646f4a4380ac80c7174c84189b514ba297c52d84ed067209cc2ea806307c629543808091209e2942077c051027e056c59c80ef0833131c1ab896e82b7055c0ad435b8ab20d6c2e980cf17a210643c28793266e2d8a2acc5d314ba2e045c280cf04e60ce42ac45d385ae0b6452e40e18672033c5e880e10f25056e07a815b0df5) (ReplayFast.packedGroup 6 0x2e68682a9035a123400590d10f5206348d281951a26155c5f480290042343c83d8c8a831b06b42468001005e2fa45f58c8b0b2a344c83d8d0e8017343415481ad0f22343415481ad0aba0634682828d0016063a0c6c4cb05a613340c682cf13c51d9e1cc8d1a8ebf123c249944e8ebb1d54677821d19ad1d5611282191a291d0625f939c8e6716d495d86fb8fea18fa37ad2bb0f7a1e0c04246e985c22c42345c48d0a55190e2cc86ca86230c4c188463587ca10622fdc3ed1bb90ede1f683b68bb30cec43f400789b2001a2c8c70f16fd15e61b38a948aef0ccc42244ef89d245ea0d2c4ef03491066014841881e713c407940bf89de02fa212c065084913d624984f4877316541dc456f842e1da20cfc5910bf50396072819e8a8746440394535a62e01ca20bcc61082d0bbe1779148825f4fcc09743c1a62e0f0228bc4eb0edd13d6266933e89cf139c92d44e3a8e652120cfc069033d12ee19d92ec877300a41dc44a382be0bc41cd446184e621cc1c185090ffa378c95a41a383460b3a20fc0ed00bd10662ca8c8702d10f2e2c79022874f0f2c1d389af036606ec77143cb87963c6c0df81c71e3d0f2e7618ec1039a3b221d3c1ab036215e2183c58f23750bf613b90bd0f210b762b390f284db198c63b415d86de198c048815d18ee1ccc60840bf88ca1e52039c26d05ba02fc039830702724c9449a8017012628344c088ad01a20e9a16ec0730e121e1405f807305ba0bf405f80730e120c1c09c9325126a0eb400b931b01a2024c3178c970e4622dc4ac943d1b42226a17ec569263621dc48d862f122a21c467842dd80e6456405fc07305ba0bf405f830700e604e449a8017012622cc1d3cc9726350bf62bb85710cca02fc0398307027224d400b931b199a18dc0498c97116d09b63218072817f01cc16e82fd00e61c2405f8785134502fe2bb85710cca0bf405f8073126a09b431b8643134d09b6136930526350bf618380d1264902fe1839325017e0e9c2bb857100e64a8c33283cb05fa058c4d343cb82c6268a17ec07305fa24d21d3c5770ae201cc9518665060e04e49928935002e1d4c98d80bf134e268c0498ca711610c2e27c8970861320644498510860f238c345807285fb18dc13642dd8a764c6a144d0e517c909b66ba931a840f16248ec415b8b9a4a12039c0731251035e066808108d21d048d0407380e64c9205dc701240501ce0ad80d700e602ec3a880d1060215dc2bd801b04220a7c18340d7928a24d40ad846700e6035c50c883310be02ec3a4895082b7056c49e40d782b6035c03980bb126a081c144826d11a203348d489a716a244e435e93bd12b909b6068826d1d7206a49f1428991a603348d489ab16a244e435e8b932456497437a420782b6035c03980bb126a081c2eb826d11a2033445891a9120a269c3d08b51227220c435e903d12b909b609080d108ce2864419908710be48ac136832f231e231c89c88d884db27c41cf88fb05de2582103c8d3019a46a499789aa82b7035c05d93c9003625640b187530e3e14a47de40d782b60eb46d08073027202ec49a801701260a24103816501ae0204178815f075a36846f589591bea1ba4431895081af035c45b420782ca0a241d68da1040e0cf443042078272229c136888f12b9056e05d815b040e22dc144c3ad1b4225645a8420781761d5449e801700e604e40498667075a368405d8935040e09b6040815f060215ec00d829f1bd20c0c6f64207926a04e453e88331105056e05d8755075a36840398121027224d400b83410126035c68180810eaa057c1808577042224543178e351be5035e4588879140501ce47180d700e505267ae8f47043e3b4a06bc0bb0ea205542b740738176035c0b1807308324352039c8f30176035c0b18753257a4f740398147a0564f4a039c1630ea64af447685d502ca22e400b88db00e64f5a06bc8e301ae4c4c05d8353040e0bf405d83ad06a614f40a493df0ad215c410385f7002e01b46d2848914fe05541d8815b028e0e7c38b843882b7056c05d42078176081c0a48a7f075a409c38a827d0511081e05d801b02aa048c7de415b82aa1d7a0a4c0bb02aa370206bcc2b017705241859325017624b449a815b01ae24f41d683af09f221a40b0820711a6413402484810821081e04084a30f4e22649998273027a14d446c40d781ae081c90988e2840f081c0ad80d706164c94496815702c223cc45c827305ca4d8c8fa88f6840f052449e415b81ae052499280bb125a056c45890fb1139056e1d683af116213e4434848102c21044817889a81af052418580bb125a24d406b815b1162229c9318535116d056e4a2808102420ccc23582731029035e0a4830b264a02ec496801b002e056c5c988e512ba13e406b88a7118e09cc172936305b9056e1858945125a02ec9928149114a0cc416c8935040e05bc3fc883121ca056c13684f902ae035c53f931311b24d04278901a82b70eb41d788f111ee13e46a288b91d7e056c1e6426da626269a0b7c273070505261859325017624b449a801b002e13a40a484e302de13f406b8549106620fc3ff826d097623cc472889d04e60b641c1426da10e0ccc9158a7d114d05be27184e90a9220cc843816f1bb648ac463416f89d2152441f87ff147a0f6c0b7846105ca0b74198826d070609cc18442dd8036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c0c3a1489d86ce13648f547a38cc601cc6de4787816e235a326cc1d186e307460f8c1d08c630a22d0c4bf0755045e06c8116813b1e8c3c3809c8a4f1494293831c88f711ec93a85a10c9922667e382211dd12256274887e89672dcc32844b190be20cc32884b30962469a22ec45d00e5223e2108663244629d2441c467142d1f0619c84eb06fe220c3e0473789d6212416b8737019e224c44b90e51bc603dc04d85489107141c92c487f8ca232540b7450d82ae1552285c50d0a151cde42482d72315142e285921a869b1cdc1a6945690c7364c1dc418b82ea05dc0c5450382c6140a430c1b11e491ba62718a710dd22eca137c0730a7209ba0a4c14910c60864430486390c63bda43dd2db0eca1c9243cc02f0b6630e2190c70906410ca6194827a90c7052410a8ee090c33d741098f8890b74e6442d93f51f25216e96e82151dcd11561d783b108aa01ca226c44d10b6218410a82231da92186772821d1d95216e2268a7b044a3d2a354d10127961c822f4c5e90d51215e01488458b2a3012363c7050d8e1c7a420d0d70f2120f622d90808c93195403986488c9b14943269184903307540c148158e7a08423f2c127063d1e9e32f86e114e91d663d387591c991e9e3d38e8b035a39023d3c1b1037638e2385c473165240b2359c70b0d661d0a3cac0f523ae03223c2c8670cf917169e685670311010e021883d0b8a0c1472c476f964e2922191c70f06451db636684b723911da60718369248d1d9e33488408eb7162c0e490228eab119c759473980e631fc332470d805e210c1f7801f03011b066e38dab061a36ea342c70b0e1a36f48974643a74a2f622e2c83d1d01164e7ef8fbb061a3d922aec3311fbd0b0600f82c08a3f4c9c039449f86c6491a20fc1b725350e9e3f487ba860707ec1d38afa857316bc2c381cd0dda4372153c5b50f210a360f58aa28467202c42d8851224a177a0f6d49f0bbd002e248800b19ae4b6c290848d25b21c8a0bcc1ed215901462c581b10b66177a005c0510466346c00581a9051a322c0e483028017002c683817900420094645841f195105e61538d1b046601440058d070e9e0a140f88c8b03e6344c1538d1b0e9e08cc0bc859300a2002c683828503b20ae467b42a78016341c02882a703b233dc0f98d13051a322c0bc85930042127c15cc6c102fd0a9e68d849f051a322c010823302f2164c028817f0f521ecc860882f0a3e33dc2ae8d1305720a1433382a68abb1484265869d26a21d5a28fc8430607147c689428d893e346c11981790b2601440058d0703e20a1473086911932345c181828d180a33da24fc49f0352346c11980510a3f1a74142449f9a2606c40e48cf719160c0e0058d0700760c0c028441f891a124c193c10701910c0e5528cb0859f2a8442642b98b6616bc67b82371a2d08ce028800b0466341a0bccd1902f21c6c68d42a18d822faa119c393196105e60bc87551a11067e248848d0c8505e668c80510016341c68d83951a2a163c248848d0d9616642d28d1302f2343c0148d1300a2002c6838afb204607c40ec87a9191631e467b41798016341c0d481c905fe322c0858cb080a33404684821f091a002c68381791a26070c57d814b16720ddc6868d1b0a42067c68b873904661c8c02886850ead08ce684821f02f2344c0e1858b219a1ecc3b58d1b0e36345433b8622833f05e468981c30b16342410f90cd0f661dac3388d1b0a422d0c8a6871b10a634520bccd09043e346c0058d07092212340bc8cf703562bec0fb814b19162ce401083771a1a067c68b94630f6e1eac81190e30b061b2c68c419f8d121ce4028875682f3342410f800b1a0e148c29081e115f6070464592eb057e0ae4686831f1a0a0c0c59b400b801633dc68482331a020dec10f81bf033e05e43d787ab0fd21f4413a8cb11a020b3c1508c98859f025404c8c8b1a220b2e01d81e314450a861258d091a020dec29185210922124c686831f059603a417482a3054a0a8468242cb9a1234041bd848d0f3905e61198d01037e342410f8179219a0b2c2c78d14833f08cc68081bf1a12087c1bd8d130b1643343d587d1033e1d6c68a419f833e32c2165c0290595067e21b8d131a1e04d4654819f07ca10d4688419f846634040df8d09043e162c86687b11016002c67b81730922123c24f819f1a2e34642e2928c859710dc68742a78bbe1a841f78d10846708cc3b38cb0846734240058cf7046634341ba85230a420c7c266823502a23264264851f046e117468b84cb26a2124424982a70542066416582cf15522ba457681c70c6e344c68d869d15d50b3e4008341010228ba165cc1515c2020450e42a79a1a0dd416984cb099a34141658303054a2f7a0c6c02d012a0172005c55d0016063411c82cf083e0a9c68284910546124c1508d0906021ebc3b68326831b0b3c20f82a71a0a124415184930542342418087af0eda0634193cd0106f6087c193418d835a0b3c0c68d0f005232646028d170476002a20fc2cf0f52430400581ad0f22063c2da80311a2e094464c418d8f6620bc3d8877b035a12342198d110ed2344c83d906519160f6c010802f083e06323b4c48d086e34542d986750bbe17741ed86ed24963462167c55d059d002e005855d8b2a163c68784371a29002e00587b70f560b3e5f4828d804a063665481351961) (ReplayFast.packedGroup 6 0x9de12381f8849b356c6af803b03aa4bbc038806d01b60ff4204824d09b60b0c0fc40339fd640047fd8f931ab2357480188191e7229f40db816b0b5e180c1d485850cee1d9c42983e907ba215442c876b218220b42b081850fae0a9c0c9863d0dae1bf42ee8277067200cc93091e0877316143b38853039a21647e5909f020e2a52104c003006b4bd403c40039dfe3e4c0018ffb038600d48008ff30cf208842c782091e7216cc1dc83f520060f0e70782491eca08ce302927d17cd082677f8f9300063fec0e180350d5640047f9867900f208841048afb13e6077c04c823303f1082603c803b1f263fec0e18ff30cf208842c7900317fa1d9c2d7885907b60f940389099030a3fac0ef83cb0bba3f2c0128c4d078638ba001d0011f2600d47f986791dfe08842c782091e7206ac1dc900307ea383c1248f650c0a187c42a885921564264974800307950fd633c809922c209e48649124877306ac110858f17fa215442c90c121324a7400083ca841340047c980351fe619e477f82210b1e01e40f18209049e090c7078f65055f1814848856e841301e48008f93006a3fcc33c8eff04421a9c0c686f9049649445f7418d9fe6383c04c89f2806b40047c98eff0442163c03c84331fd600a401a8ffb0cee070c31183ca806b3bfc01490011f2608842c785cd05963ce40d583cb0832218c3d487b309c243043b5861d200600d40c68f64806b117c0248d591aba09247078031256e00d40c785b707ea204441182af048e3f7a03ccf931baa01e410484351fe6026c21b90cf1fd606a401183e707723fec33d89130b1221e44058f3910a2074c2f18fcb0eca313221fd061049a1ce21dcc0230352075c79c802f00ba1dd43bb90c1100a0ed42ab81928413400403c8dd51f26082448c843f1fe60ee41218f3921ea3fec421924f12ad0ee66ea843f1fe6026c33c90030c060ee40c381a9097a3fec2c283ef14a6212c42890c1103e518c23a8a48897b06a404d817903ae3ce4a3187f5218210f43e78e0f04f60914457443f9baa10cc7f583b92006090c79c8b0721ea3fea1dccfeb0b1a375487a8ffb039e09d65988913293e294a104d0011baa3e4c1048ff30cf2026c4f986ab21ea01e2119c2511c1d082680080791baa3e4c2198feb0b1a43d47fd8677039e2cc4119891283f33e4c457839d16710636302858d0f661dac31040799baa01e47c98eff0382008421a84371fe63fac04d859507ce10641da885b101a1df40c6805d1c1e00bc52e40799f26400477f82211baa00840e083cb0f561f4452f8f9320023bfc2c782211baa00840e083cb0f661dac30e90030f561f443d8880b0f521dfc85590c11ab2357422f84331fd60ed41dc83eb07be12540fc8e0f012a00b42b78f6504863ce412392b7031e09d47ef85b7055e0cdc25e80830112206c03c843e83f33bfc7c982211baa070457d802107961ea485590c10492093c7b28f3903f21814017814b0412063c59c82510ab9256e4ad8a509493292479c4aa19f263d9442d91b0953f4b7c3d490c12156082c8478f391c1e078c37c4a97804616240c68c0b25912a561da80271c5d03fe07f807107fa10247fb40a7814e02f2311c7b30ed6188a547c1a9030529f648c8a7ba63a1aa23fad4630fea18fa52fcff30cf24b0a52ec2411e71295e3d5947e94a719a496245a38b464c3a215ce0f211e1f1484c842a94a308d47074a4f87ca0ed2524c2411c1d291611e8e0e94370aa495c49f7855246924f6c35d172527ae0c38fea879f0f3c5ee49af83ce07a44d749c7a6ee2efa2dcd06d1fd500d62dc8035032526d686090b8935f2cc47fd480f866e203a4d2c2371e71268619a89c6880f26944d0840718bd26965758af9066a2b924d0c33b0682305a4cfc5851d61266e58f9075172526669c88ad08a67416439193cb0899142e71a8e988943108c84a8c090a4d068e37281a286131b4431b8309078e142a184c6d10a66175418483c70941265e26684cb216526563649452901f033c172880f06fd127e095849e932316d40c987f50c7926363768f8a910718dc441498b85b22252288c4630baa14424c4c6d305b241da09fc13f0f7d25be2a6841092c316540bf48878e9e1d1c5ed4867a01e401c2a68ea48ee713cc1d680730a86409c38d8a1a8a2318dc33f8867102e2bf428844598da213c40a1833908b22f9444987730e5e221c338935a8f331e645e0495fa3ea2e4a31fc5b50c7d25761b986e8876f16241db495b8cde4122003c4cd000d255e0de8b0a89bb091426e475b80421d6a075c4ed01d522ce459920a926b06f47c8434d82aa0d32490c0771d9d246e2c58f808ecf16bc3b3435b88ca0d6a48bc37305f6508c7434915887a1cca46acaf511a909b6371826c920b1d1452248fb84e6231a39fc3af07621172342c6850e7d23ce16b8461866e1182096c319025a0c7a476c36b232633943d148e58f4629d246dc47121f92356095836311a9235e64887a291ab31a492348d3a0de30fa468c45700e5233e1228fda918f0cec85440618bc6302c03047c185ae1f023c2c46b0c6e256c3c248bb88f2470a45cc091020917e66a090368b37166c2fc48b382e605c40fc48af9fbe0de47e5438186620e0214ed0470539229e371836d25fd053e1b7814f01ba01cc8e6414f86de09b404884d9029d227644e90b09143)) (q (ReplayFast.packedGroup 6 0x9401a80330b4637549868ffb00a206f44d24051800600d401985a31baa10dc98690cf1fd63fec0e881e5135e162401189131e723f2c401880b101a00bc2d98e5c8067009400180351dfe00cc0d482371e7206c40be8ffa806700d40128003006637540a280511eca08dc79c8eff085e08f4707805d1ff616cc0c28abb2115017630486870b2e16ec0fa910f0fba4cbc22b866480673bfc0128003006a00cc79c81451fe600bc01084371fd616541f383b5101a1df402e80971489051621a8035804a000c80080351ff6051477f8a8f028a3bfc1188f650c0a05a46ea82371e7216cc0f381871fd64f6c80282371e7208c47b28e610476383c03b908b0f6e42d4402820d213a0c042c985c51c5d05a60a28eff046e3ce40f681691fe507b62198b071fd505a64ab884d100a244c2dc4145846e3ce40d882371e7216cc1188f650436181443a8a44806b00940018033006a3ce2028c0030462009201ac5bb0d1a40049868eff04623d94302821b00a206a40d78dd5047a383c1fc87c5028a00d47f5414580520512028d30d1dfe08c47b2821b0b761a3411e8e0f19861ea418381691baa3fac0fa8035880a166a019c025046e000a012c0032006009401985a31baa00d47fd80511e7206f42d78dd5086a10dc7f98feb166219bc2c481ed12250146001802500660744867403580064c34019c02520063bfc01a8ffb00663ce421a8437030a3fcc7f5880b0cde0f944288050830b162c21a84371fe63fac0148a4e8067400c01a8ffb1dfe162c012800300663d9421a84371fe63fac01483e5076a200c416895a806b3bfc012900300061a542cb911b1e7200d421a84371fe63fac1058dd50fba07d48e18185221e314c730825d1c1e0e3421e855503f1082e2ca8029035e00bc1f38ad92539082638491ca83f32cbc0c6cb2d08e6276a0c2c2851cc20e1c12e4035804a356c6af8034828b4264a23403598324402012c0032002009401a8a7b1eca086c9c940798052301201ad0032002000c6ea8079261a3fec2c28669028a2a3c01a4145a61a3fec0c3843303a23fcc79c83ef126901e66ea8eff00f23ce480181af2002009410d8f650042163c0a28c051c1d0516117800280f340040128eff043600cc7b240359baa09d47f54025a002000c01a8ffb004a01e417a8dd480f30094801885310b2427c42a90c112263fac03c88431e7101e600181d1030d0096801885310aa42ac86080031dfe00947b2908f1c1e08d479c81b104150096429885921323bfc3ad8dd5030a2154860866902ea00cc79c81b100a20f2c95d816907b600947078feb1c5e00dc1d687b900dd00d601a930d000500d68009003000600d46ea81f51dfe163c30180791eca0514707908f0f921dac5fe861f1fe6199c20541458b1e00dc37c8a2307b610147f98feb17fa00a440383b480f33bfc2c78603045e08ac7078f390b6a01e47f9866b17fa10f4735885480f307d434f840a806b3bfc2c79003000601e47b280350042163c11a842a80f3163c01980359e7206bc35f40338456000e0198ff3006a3fec0a2800300f23e4c33d8437219e3fac0d481d50b120f9479c80018b66177c425884d218220140c98001076900d601a8145828a00cc7f980031f263bfc0c68ffb0cf607e442d8243049210dc79c8e0f1fd60f9448d41f99dfe3e4c0c68ffb038600cc7f981f90005063677f8003028a18246ad8d5f0b2e16ec341818d10b60924217910102ea0c4438487390e3e4184822418d80f2000c0a28f93031a3ce40d586830b7610dc7f5841907b64fc20c6c6830b76165c304817303c6213c127843e828b00cc7f9800300f211540c692db20063e4c6ad8d5f1dfe216c21b8feb005216540a28ffb03860f941da81b5a93e4b220a2c42f22020c440ba81b504b600dc0a28709221506d62cb817500764bac12081b4831b063496d8002831b00cc7f980031f263bfc0c68ffb038607e621b86351fd5063677f80331fe63e4c8018673031a383c04c81f917fe3ce20fcc0331fe63e4c77f818d1c1e02640018597200619cc03c92eb03f22a8412c81bf057e3f2a0fcc079007605cc0198455000606d68808145082d06367c99003000601e40c68f39035610dc0da8feb1eca10641ed8a9e836b2bec12281f703f106360198455000601e46ad8d5f03c64bac2e081730b2e1be444583ff081a17dc26d86270dbe0982019c435000700cc7f9900104123fec2c28f930cee000c03c818d036a3ce40db85b3046624641248e0f048e026420f87bf218220bc3e785df04f60f944578feb03d6061a119c3f5078506d68008f93049e383c1218f6512320aba0c6c20900661aac7f98f9320023fec33b800300f2400c22a8603031a246440c8f39036e24547078037036a09140f5828d074231920dacfcb02e23e4c01b81b5048a00747ef88af05522e4c4cd829126a9063680090030c0600cc10486ab1fe63e4c7fd867700f2000c0c6885310aa1dac41687d704663ce40db863f0ece119413c4233806e400c0ea807127460f6c1dc89ea80670824001807920023fec2c28f930cee356c6af8433006608cc48c82430492185479c8e0f048e08440db8f69024e52943888317049a09de0f58182849b3f7c79c8fbb055a05c47e582c7189a2e4c2d38648846716147c98677049a3ce40db85b304663d9413b81eb15f5) (ReplayFast.packedGroup 6 0x2d143688b39024614f40318b3f091a02b41b1831d01e242bc255828b0d7a284c442845b1bc60ce446a829113ce29e45a540f1818a235206ec4eb0bb2111c54d406380c609c406e80f1065a22fc45e8d8c865b018c13880dd0fb20cb2078c37d01bb2ac405684df0a5a151441a85e500c6037435e85e7016e46f430940dd815a14b44888b37024e037459c80ad09be14b42a2883301be01ec07886330e4e14fc82c90e10eae18ac34b84170c69018e0318153023d068e1ae81a30fb5018e5268063065b02b406e8b39166a137c2968545107e1ffc41b90e510662bf43f083390db60cb4397406380c609c605684df0a5a15144198afd01ba2ce459b93331689018e08f8b7900c629348a2807b015a137c2968545107e1e2459e8b3b124a2792031ca4d167a0f6c8a2807b015a018c23489e480c7037459c80ad00c6137c2968545107e1e2441b8831127218e431d890111fa2d144f286d126b6284c38681a90339047e0568ab101a22d1206ec49506e633741d18b3b04e203741a9811f015a14b448887f1166d09c61a980dd05e2036c8338049255e2bec05684df0a5a2d0c4f2847304e2151441f878901450d4e08f80dd015a14b424a8911188a2cda08fc0dd06a62ac206ecb35015a137c296811f156203741a6c51f0699037659a849d015a4ab455a8123092a0d5c61580dd1f79127659a85f901590e8e056852d074615044198afd0ed6127459b917716691276056852d0746150441a85e509be46f405b849d024e02b435e9059086a1c24236877d885e2a123b5c0ad0a5a0e8c2a088350bca137c24a876b069246f462280b705e2036c24e86bd1886147c3849457034651d23b5c3531562184e056852d12222cda1d1c3a3168a2d0c1b980ad0a5a12543cb8afb0c26052c3a883a4874729345a1876b015a14b44f2891108de28e43be875107451df605684df0a5a1c9c178863487470a0494c83a306a22d223b5cc2b15611d9e93d839a8eb7198445d414d81ba16e40a6473f8f3e4dca39cd3650f261a8a39bc1ad1e610cb627580cf05ae1f044c79177070603dc19687ed28c51c7623484eb142e4362389c55f08664cd2388c33b019a4dbc6b9470d95f60b2455e46af84be1abc35f46fd8446085c7af8f630dda3d5237dc919042a088c7ba46df98261b7c78b821d1dad1b7e10c82251ee91b5e2358465188d18863108fa11f5219ac7d546218c4219d43378fae8c4318847d146bfa02a19cc33c901c8d5f19c433d90188d572f742838ad48d4f13a4233888321b11a7e34f821f044a39f234fce370446390a34ac8991ef119662268211279619648c9468da7522d12343c8e111c60072316d34d173d0f6631684f307b11a0e0298dc4896b03444e2435586aa12d21f9c4fb022e1ee2173c2e7240a455a103c20707e5045e03281168c7f487406693968c7b10cc2d54635966a047c5a34627838e2c420b4c56902d117262e48b611d11188e82f8baa8c4319a47d2461f8d161cf230ec6a910b5182624683aa8bef0d9c4cb456196fa376223ac56108e917b6199872881ff077c07f447b88f621722ecc3390e6d11f64c9847c887f124c21f4145839e05122c2c58514a514d6055891c89a70754953400789a6001a20bc73f082d11ee29a847a8b8f06f443c45c5837a1c322dcc09100e64912284c71324e5141e19d8506858347141e690370581141e3fb85d9210e2bf42848507264116de0ba801c814311a405045ad86da444a075c05501d514c61b6891e8323158c0c8450f86ca366a14ed1450539009600f8024878f13b40408e52867f17b419f435b878e119429884f1019a020438e835b23d21bac28745a3a2ee2e4a089c0db05e6044a2cdc6612381005600a801700dd00560378015006e09d20bfcc8702fd165e0408ada88fb11f4819433f867e306c5f844bb945e11d623a89c8867f12ec19f4593846208bc44e456f80f6223a19fc33f15b5158619d89a08abb29bc569921d1745155e23585b086470d9419144e185ca171c40744bd866a16b222ec33508b911d61a08a1c88bb44cc999405980b2014c02b8a9280b328cc02c89bc874f278452542e9874e0ba2215c6af23b10afe15f842a876f008c1db443f824a14aa215cfed1b960fb47f04419807a103a206c3af07622342204c31104b510160d981b71f89100e6c483ff9c9e3a4c5838e9687f300640644279a4a2024a0c3c7b9248103be13c80ef1e3904360c38edb1b6207247c5405d80ba04346d843f589b2528a086c10d1f1107e60fc8e7287d300e4446427981de09e476d43dd847220aa1e5c8ab091105a62bd83b10f4605a21e1cc491f850ee67aa8fc704363ba21c3c38720a63c921c3c387035e312c77443879b2e06b46df4307826a190215fc2bf1fc60fbc6e442bf87ca0f9c6e642a7854e3fba157cf591de6086c7ed42ad898a347a153cf5d04363bda13cc1af1b61043604b8dfe81fb043407e84da84eb2bd4201415195ea054202ec05d1b9602646bc41f983f237b212ccc67130509362658034848f3cdc79684971c3508ce04d8e9483f302546c441ed84423fd207fc03b01fd061e0c38d97039e3be20c3c1c303823732077c0ef038206ac6d141858b5e16d47984169875e11720a2c3ed152d017604d80951c0d01462da86fb25c500d6098852a806705d483793ca804b03b459940038006))) (q (q (ReplayFast.packedGroup 6 0xb240318259116225ac19288fa84b3147c2bb8928831301cc1d883af08be103422a844b0caa08f43ab8f9904b2018a073c51f022a05a40398539075a15ec2b88569002e49d413885430f8e11dc2fa832b03120cb40af80e6865b005c00d930100c609f416a432b802e006c28f930104e2018c191c6df089a0e64320427184e2147c1d6807324ea018c21a832b0c3a1d4c452893d128a09ac191432b8ad221c2073c06f09fe2d7c37380e6822b045445242c9935225b44d18a3d1355045653f8073022a150c23c87170a1904562b48571075a01cc93a8169065a17d428f8063075e04544b589a3134e211c13582c90eae26047d6833514b208ec80742c982460b24039411580e6048c164811486074b8436f411580c60eb4039927504b205a43ab832d06560454181832500050cb68ba807286570eb403992750a3e05a44ba897712d225b4368852d08e6151c2e4807b20c20caa0b4d32f06a64c4c38183770e8a147c2bf806304b20cb41c48169186201ec1d188f511d623bc47488e709d214b419283808747018c12c83a30f4a25d44b688a912a60b64230432d8afe26044b588f1065a1e921e9c03515390e2603180170036147c980870307122a721d1c06304b2005c00d9301130a260c4b188ad09d2034425984731c6a25548b88c0686ef1c0c039932f075a49d4031825906ee39fc1c4c0730a720ec4247803486ef01cc2bf866307ba05a21a9c95913390cb603d81688657147c4b3432380e614e41d8848f08e639e47d3871700690c0e45688cd130626044bd856120590b861128ee685930554544427180e60ebc21a8fb5047a103212cc25904d609a4456426f8df624647a8821d1f6505060b0942e822b006c2bf85b90a2503ae32a8454815b10d42a740ab8846182c21c406393ca018c055837d149902ae075827125462ce418180eb04e20b24a0986330dc614ec03180ad0156050451f826f157e036c41c847304e6129433f867d10763c9c30d8afb00d64164a0882f3022a1af405b87ad167d0506164827101d602ac18194130c660d849d986e30e1e018c056814101a208c454c8c0d14aa2dbc16982e0860709c407582c9282618cc37180ad1582050454c8b7085932d14558827101d6018c16492a316710b263879487166a02b406891bd0a3e456416c833708c21f9c52d8b6f01864e3c447426f84de02b2138c271156109be81b8a7904de2cfa138c271166e03ac5a280ad09d2240c59a88ff09660cf44138b43120a2cfa138c27105922cda170c0ad09d211cc328889510720cbc25287310c6646cc41d8afa859303ac164913916721cfc5a242c981d648845a1427180c62932137c8dd11be50cc55b40f7824e1c2482c84350ef9018e0318b4701ee44e413880f706c24a3c1488127229603a4056853f02ce3ef413880f701d22794056853f024e0c04191914b02ce410459c83612766504c38786e30a7609bc09b823107a602ac54c94a506563a8c73c83771d2909c607b8271167244e4075427180c62d1c4f28b3704e20b8407b82c9060620fc3ff832d16862c64558432d84e6415c1c1430381ee02b427590370a9240b459f84690e060c0c55f8b6f02461822181cb1911ba2412170c0ad11922d12164c07304da237a138c27106662cda138c32f04e22ac44f280eb01ee2c6419780f701c62d6437184dd059215cc5a186e3065e02b40718b5900f6048c29e84eb0ca211cc419883f102e1ffc1c2830500161c0c450852b0c66106c228844316790b2617080f684e303dc55a82c904e10b8616982e124d6229a164c9e900c62d9c16482730a6a2d8a138c0f713d202b40718b5900f609c43858b6284e3018c58c8b6681ef09c459c8b3506060cb407b833706622ad207bc27101d62cd41818b3905ae02b427580f711ba237c4e190db10fe2afa07bc2d7019e02b42758389110203dc1c189e5012a026c685432d81d6049c18083230e1e02b429f827101d20c0c0b383650f4e4a3c19686dd237a409428f9474865b03ac387812706ca0c7c056853f04e203a418181671672495c11882fb18190c0e075827101d2048c0ae836f00e60cb4a2b83030af20542181c36f28ae048c28487a719921c3c0ae807309b21b748958b5928ea08bc12087650b320bec181432d81d609c459c8b3505ae02b48a88b3706622d144f2889516850c8e0bb817506462422138c063168e2cd45a2827105be03a43a488211d1d09c61b980e902aa1e7413889ef13ea19740564271815a03444e18ab30f160efc55b40eb968e018e13880eb00c62cfc05689e5168a0a1c59a832d1672141c19d943d2842293457d84f7018e044a196c0ad04e22d141438b350da227940758063167e26c452680cd27222cdc8de80b7065a44ec0d286bd214e2cea196c271168a02b41438b3500c62cfc4d88a4d07660cbc07582d30d1a1d9a08fc50706760dfa075c0eb023d0a2e0938709215d09c655880eb81d6018c59f8e5f149903ae07588ff01e305540918a8900e640e2075c0ad09d6018c59f8b39168a1b440788271065e0cd419c89e9121624245a480e316f22d645ae808d08d2152441b88312302439450980eb0d7a0a2a138cb4516720b9407886d1015a51bc22d84ef0706284c35e8271166d0a2ea2f8b5a84e3018c59f80ad147a19ec4f28b4308de11a48538515176d03c638494870a3e) (ReplayFast.packedGroup 6 0xc2c53784c5177a0d6c9498bc68193044c569804b17a635140648a6e8227012c5e9894102ae053a064c0c900962f4c1b2836b17462e4c4ce86bd277a2f62079c04b17a602a40b08a6f0192221c5ec9391174617fc4f640a980962f4c3a98bb1002e0324197804b17a602a44a0888703122f6453784fb140e5084434942f161e2ef45e383c71726044c17983f28193012c5e98537019203cc0ac833b197a06245ec8a6f09f601f4503942f178e0204a018ba3033b10a498c41598096221c5e940f380962f4c8eb8a6f221206245ed40c981922f6c0258bd3140e05845378bd901bb0cb46b940c9802e012c5e989410e4e221c4ce91ab10562dec6ef40a980962f4c05480c9176203745ed80f302ae2b4c19b895e81e702a40648bb101ba2f6c197804b22122f4a06ec04b17a60ce419d8b9321f62b4a064c04b17a6058c06e80c9097e435206ec04b17a6058c05487f7210e035c06e8137237a2b4c2948ba30aba03ca064c0170152012c5e98163065e250458b8ad301922f6c1a1834117262e8c8c4804b17a6058c0b28c44819302a4099804b17a6058c1978d45137e0d3c9cd80c9174602bc02140f3867a2f6c8da8b92815302a43fc90e50fee421c0258bd301ae2b4c06e8a6f25ee463c24d8ba3023604dc0b18bb1140e02045e380f30a1e2f6c3888bd881e7012c5e980a901ae2b4c3fb908701ba29bc24d918f023604dc5038081178e01ec97b8ba30a9a03cc5ed8a990cc60a3a079c04b17a602a43fb908701ae2b4c06e8a6f0936281c0408bc700f629ac3198c3481bb012c5e980d715a636046a2812717b6217c5d140d782ae2a02054c04b17a602a45d880d702ca29ba06bc0a91762012c5e98bd902c6281c05b87f921ca1fdc8dc80f3161e2e4c9c4801115a60d549b28bda81531fdc0258bd3015229bc1be807d01863514569845f17b629ac3198a07002e012c5e987f7128216c45e3938f186902a600b80b70fee2bf44a080a915a62c5c05fc04b17a60dbc1b190fb17b6168c5d140a98ff243943518bd88097281c5ec804b17b6056456982591762095c53784eb0a7e0b9406e875717262de45e38469147a15245d1883710624794840404b84ae29bc12c8bb117b2281c0258ad3017e23245d1404b940e09645d8825714de2f6417284eb0a5e048c0ae8bc708d2152441988370fc220c487280d71726033c079903d079a1b4c3c58ebf207e02dc35e804b177a161c8508bcd0916208c1e485df10964304868819305660ad419880a881af048c0ae8bc706de281c12b870304b21b8c450863317b214ec5d88a6f09d6250c49f80d708d22b4c2a480e3106620dc5ac8817106201ec89e8a47088a110c3b681a9177a0f141e4841d26b6284c649819d1799095e12c8bb106fa2b4c0ac8bdb017e2e8c1998703140e095c3f38b93284a2f1a12cc259002e2504138903915a509c65378271017e2e8c5038b9324561e84872903f161e05645ed865d0e9200449da427182b244e45ed4259940e0df4569815917b6095c89c8b9284af0df456980bf1746048419e922b159e421c5e6883314f20af20acc0bf17461c04090815917621e6c48888330a5a2f3412b8a6f287a2f6212bd43b140e29e45de415985822e4c05f8ba306822f648f183b3112e29bc6f189b128ed02fe503825725462f6c05f8159172502fe00b8bd901a246f405b87090692049c18e8291128202fc00e8a6f05e2031c0338bcd177a1eb423786bd01ed02fe00b8bd901a246f405b92a317b61b443848349024e0c741498291063e03a40668c4520820eac5e380bf177a0bbc32185d082b30c6c0ac425784b2095c5e6425997622f6400b8127128203448de832b016e29bc172943d0a2e2f6c197825904e20e2a12bcbb10a7e14b45ec80d1206e46f43848837016e43943d686a30d7a05648708b930eae095c15d415994de0d4c5d892a302b20b245ed435386fa049c569832b179a137c5ec833701a62204141832d84ce018a195c37d15a625f43ef42c995a60b061438bd8857b50ec5de42bb951a2a645e3427184be09c45d1813d17b109c638781270e8e46f45ec8bd3016e0b9428b832f066e0c7c5c982312825096629d80cd06e603a44a0825917b20b9450388c9034a2e8c5de8365024e46f49478c0d05f602bc8ff82bb0d6e324c7de425981d22f4c5ec82e503122f6c44391091d1e0dac410418997a62f6407490410a6e422435e9391174605a6093870922164162075c0170b6d039e22688150a6501ce06782df0581005e2b4801710e20caa00bc92d00e6005c3b9893c80e7229428f8929129a01cc35e80e705ca13a48b2894d01ce2324471931312a1039e00b83ad1b42230a039c017075a36844618017075a12ac05b82bd129a0b944988a7900aa45fa00dc6ed1f61005e0398189002e11fc0754017802e0624073851f02d201cc00d89b3130e25dc45b89ab04e604f423c807d11b1006e00b818901ce147c039801b130a258c3688ae7119a045623c807c8037005c0c4851f00e6006c4ba88a912da09cc6b9847900fa232a00dc0170312006c42f87f70bda018a00dc073116a4e2c44b86b108f2376c03e889a802f045400d80170d0d0626073851f022a05a40c488f511d623bc47488f70fc623c20c4c16912a2039c28f818912fe258c97289808313039c28f816900e60eb419d818924ea)) (q (ReplayFast.packedGroup 6 0x35441108d2280171d740058d51043633822a0d0950069080ea0682fb040514d604b809507ba14be2978fa28a5314d42a085291b29150611082231b2d14d66dc8d9f043e373a297c2251dc114a61128db08a3f087c7834517843e3662287c21f1e09123e43892db091d00fe01f801c8a1b00bc0c094628a0734ac34044ff9a6234cc29541a38b76068a279c0310de913be17c82fb020e07f2168c6e305a113960b2804b24a2136226fc2bb14e9137626e847308de2bba26ec9cb08da273a26cc4d9189e11ac51544d988e6119c51344d186de12ce091853d212a14ac26684cb09ba2d62255c4eb0cb5127e2348622893b1c243f2449b8c2a08421fcc49b07f23e5c10a8f6687f3088c1fc449b9fb63d6410b8f84825704ac1b18c02892b188435786770d7d0bc62b6842305e1123e2ce86a48917172c1444487a0da10e2242c58907ca16bca50447f8b120fb42e344618b4250ba22cd10104b9115613e8182889b084412a438584ce0c941c24447818e1c4a222c325118d110e5488c71188e31bc6b98aee8427002c221821504263382221cd230432336a073c07d02c2018c8de8713086a039a06bc0d7067d10767958dc71fae2c1c7ec441b8826120c8ee94a4881b04cc88543a7961a2c440688aa680b301641d344059f8e1bb47fa43f9843a3d0a1f9c7090d72300a00dc01b07e608744bc898d1ef10fce7a78f3f0dda3d221f1cad117ae0d0c5c843dd9fde3bdc1108f88879b03b40e292f300bd0f2634f8e991c76088473941a38c2a0a2200bc01703450f1e00b83f2878b005c31643b3802e23521d8c01728e9061e00b81868067005c0194151802e05421d7c01713290eb600b88d28747005c3b4438b802e491a1c4c017093d0e0600b868486ef005c8be435b802e34821acc01715e90d5e00b8c5a86ab005c2c842cd802e0b321a9c017173d098600b826086a3005ca21434f802e43fa1a4c01721b50cf600b8a148657005c459431b802e4da2185c01711150bc600b920685df005c48742c9802e4902160c01723090af600b87b88577005c89542b5802e41a2159c01720dd0a3e00b90428513005c2c0401d802e007213ac2151ee1006e7d4801b1efd09c611282711b8606b46d44271838a06bc794425984b2071c43042599d8a06ec77442579f8a1cdc77c41ed84ae3be40f68f8a84af095c10f82251f51095e78982231dc506267bf81891f5106de12b81b3080a06dc1118fd284af095c79e81cd1e51095e11182171e31062e10e8f44831306ec790416fa08e451488f41658c96241c51541138996134488540f39a5234f465540e19d3e391c10c8e6c815333ac676852a803302a400c892a817f13a419d883c803300640628927017e253c19a80e111c2244493185070a5a248c49b816505a603cc460913701a22522079c0c5124e02fc4a780e111c24e444a440e181c20df407940e18032031449380bf129e0cd40b2946f129102fe0628927017e0384470811306fa248c460833105ae05961bf8141864a018a070c0bf018a249c03185ed114502fe0628927017e238419980e0817f454405f40e1802e00643fe8de3206e24dc3fb9087018a249c05f87ef0f6a423446080cb124612a46d086e30776191205fc16501c202fc00c894f0096238425888a281c3059405f8019129e012c1be8701066a2304275894905ca303c1f140bf815202fc0b280e1129200640a0801909d2034419988a3112a232425982d3118244dc49140e181c20596062892681c3252405480bf0e06006449b80e102832384089837d2846248c19888951145038600c857d0ad60ccc07088a31246225416988ec8033006449d41138dc605cc0bb836d01c60b4200cc141022635140ac87470032230449388e1114603341998ddb0f42421c87287f712920b945e8816f125e121c02541598e1e521a00cc01901ae055c3ca41138152044c4954141815224aa089c1131276253c0ac825f015223844a48d731146230427d807d0282121449990a3017d0566054801906fa230406b815707f202dc3ca84f30abe1a8405f90fb124611644a44113927605c40ba80c90032044c09a81330f2a1c5c21a842f02931d042a84113822646f449380a9125605c40ba80c902ee18bc45180bf04e639ba089c0d702ea05dc09881610642253c4a488c111c24e4449340f392920b9446040c9889a018a062c709290d02a6054804b1146062c49380c511c203241ac8351129e248c25886db1276059457388c081930314470818b124e03241a089f1129d032606288e10316249c054804b00c6228c135817502e22fdc13e88f9265e253c258893b02ca252431f88c0818b0d5c0c5892702ea05dc0aa80428153228c031817502e20a0422684350a06052449d846908de24cc1fb892e8097005c4a0804b17a602a45698157206a02fe00b80a915a625040258bd301ae055c05f80c50b7209d205fc0c914de2f342728bb1002e02a4569894100962f4c06b8b17016e032453790fb017e2e4c1448892819302a41be8ad28153012c5e980c914de475c0b080a88193044c5d880c917b603cc5ec90890d7a4e448708ba281e7044c0798bb0822705640898a6e82b3012c0b28bd28227281c0258bd302c602a41858bbd0aaa2f641ad8479178d0276040809d273d03260258bd301922ec43a6811315a6281c5ec8d4512e2) (q (ReplayFast.packedGroup 6 0x14c56480dd1732500c03d808124862eaa06ec08d07b22ebc06780a10e8a2ed45d9805315920a1c5c480d100c618bc093870920b20d741e087650fca2eac1e4846901021a841178dee80a702341ec8baf01422ecc2748745176a18bc067851502460df45d58a6508d21524419883700a62bf441880dd171245dc09784b917310376091853d0da213a43178369233a01ec38e863301be037482c86bd21021bbc16986e90b9a112206fc0c904aa06640c140dda7964254108861f2299028604680a107b22eba050c08d01ba2b24067801901421f9c23d8baa8143023400c8349176a0d0443b8b9880a720fc3c4883721ca023453284eb019e097c13f8b0500a60b6c5c48b79233a2eac03d80a081bb0374046837d14ca033c5d980df04fe2c1417f86e90d063f4424f807481bf03740469151176a0df406780df02322c1417f86e91f06098c03141198d7a02345d986d114ca13ac00c8119175a14b481b81a1106e2e2441890810dde4b84169815a82331b1c36483770c9217a206ec08d22a22ed41be8a6509d6117c5d986d1143220dc41890e501ba037c35e90810dde0b4c2e6847d0892138a06fd0e10e4a018c315857a81bb033c046827f0d322c1439286bd05cd036e96d826e819f02344fe80bf8ea2018c506862f0e4a1aa404fc7650dbd023606d808d013e0df44e280cf14120344a448a0b0c5e02fc1699137140614b448889fb237a1e1c82c40bf823e02fc35e905900c60c944fd409fa912023450589b714120b9406f809f0246033c00c835f01ba300a06fc0630f8627ea04fc08d136e036ca448a0b138a50f4504408da912027c5ee806304ce036c04680d1013e522403180df179611a40408b291431037e317924324ea41b41e4822f0c81027e046833b01b6027c03d80df1066065c08c84ac832f036c046809f00f6037c4198a790fd62f241fb8bbe813f036c04687eb013e490c5e4409f80c6036c067808d067603443f585072842027c0cb85ed24862e720cbc06306ba099c73a409f84fe490c584408d811a036c0cb8acd08d2027c06d8a1915a9027e04680db032e2b3423481a5159618bc031826729122b5c1b9853f106e20fc41887ff0f12027c13f8aa715aa13a4a1082e315be12e4840409f8146012404f84830c5e34bc7d385351cf234b40c1906d026217cc20d41a580c6099c04680cf01b629e441f878901463764700804914822a9c179827f033244d20cbc06304ce023406d83f724862b2c03d846f165229e2071cad701a22f72046c32d011a0df4a4483cf05260234169812306fa033c06d895d032e20fc3c480e3138e17cc0d2846904fe0664100860d233906960d28bc881c7036c1be808d0526065c41f8789106e46044198afd12ba06a406780e30246199c00c846f040e09841af8c0305220e22103c3db0aee0cd438093330e561cb44a58947179241f425b86d50db218e4103855a85272de4067426186fa09845388ba5210a25ca130c2e514c5065e2bb854908d2065c0d2c2e514d1065e2bb87d3179102360678b7900c60df406d8577019e048c8ce808d034a20fc3ff8385032d069600c8a79206e15242348bc306362eda0cbc0cf0246467403d80db04ce0df42bb81a5173a11a40cb41a5819e048c8ce807b01b6099c1be857706d200642848c03093a0a4c1178249032e117c2378469176e18bc13086a4832f2ca42a440cf86e6036ca44837f032e2e5c5ca86d109d20ac419d8335158a2e1c1be847d034a2e342348549106e20c406786f2834b065ca448b9705620cec562837d14c20dcc23e832f06fe036c82f809117162d6406581a48563065c5ca9489172e018c1bf826706e6036ca3783830e5211f45c3837d024e2b143f583c11719065e031837f04ce522406d82b1032e0ce41d1946f0d550e8e133837306720e0c39482d908fa2e9456a92ad0fd62f3c5e4848d1b4214e4145419797ba2b5c27481968563018c1bf826706e6522406d837d08fa15dc2be8bdd14e62c843c58bc100e60cc45d3905f179611a42a4883710624fcc067c6bd074501ce067838313121fdc3fc87fd0fc220c48728de305621bdc2c380728afb0ce41c187f70ffa2bf46f18a9b10910dfe031948901b6282c4fc8a090672116c27482d928de4fcc1bf86bd064a27ec1d1c709229905be74f8ebd044a391a06ec2910745036e03183d9140a099c1ec8bd529122f5c06d837d14da0b949b18ba106c61274095870909e21b448a686bd02de41dc046833917220a4407540dba9120f645eb8bd5140a0064568857d067603743178bc514da0204a01935d17421fdc09390592842018c35e8b0d04ce506c16994170892036c2f780168afb52241ec8a0517ae2b440318267088a2e8409383c081bb2f5406e8a048af721c430e4579a6aa0f222bbc4eb09d229c22b9c2d72251065e19b80d311020a0a09fc13f032d1216337848485e31594178447f804611fa0b9c1bb13ed00fe0b9803e834705d40d142b386ba515c159831d0a120a4c144417782ee1ad41444571856a14aa1d7c703075d0dde1bb82c10e41111e0b084468ad737f46d780971ef515a614882fa8a2f145c6d9431b8636460a2b0cd79043a35da2aec0470039151e10890950aca47f21dcc3b90a8e3b341128f568a8f086410e8ef08a8b086c66d854399de088c670421b8436087c1128d348437) (ReplayFast.packedGroup 6 0x14c142403d80fa024c01e843508dd00f60318093007a475c03e816101d214dc22380d91b02030c1938041086a14cc2948715294a10cc0c3819f043600ac0f68cdb19d2073c03f4041807a03646c080fb0186111c1938063012613ec6a2876520524b6c0c18a2510e2416410882f30e0a158c37385d30082144c19f837107f1036609980d9007a13ec0b082f901bb04440c340d9812600f417981830266039a049c093086a01f2049c16109f6154c142803d1a8a0bcc0f280d91b5a018c11c822f07120372020c07d02c221ac020844f018616e404940d9807a07940f882f301b2018c0b0886b0992144c8eb807d1a8a14dc099838f0e2a529206cc03d003207640f881612692061a01ec4fb02c2006401e8553050a00640878161078d00f6087803d23ae1c6c099871509f605842a9807d0a6e018ca52821b0eca0f1c6328cda807b058401e818680cf09ac13489fc807b13ec0b0855300ce045c6a2807d06b6102c37c803d086a416439180d90ba610cc28982b1181a0dc437282c1030616aa158cd4509f605842a9804b00fa117c5d48bb517660c2408a8baa821f058427d8537026e4d2c92682b1021d11be0b88175019111667488ea7044a38f21eec3dd0a5e088c10f8f0c88af283c5f6846b1725112636b8c5108e231021fbcbb30a222ed21f4c7471bbd0f5e1b293b2879f11d44e884ba856f417415b849c87871c249e543c1a04a04cc18e43a39c1237ec2b08b071c090e7e0ba820f09bd0e6676382251e750e5674b8e9b1c9e38ec0d88990871f4164391833f06e21c1c10880dc8713127419f4321980608b419043878d521b7a050c0a11b110e167df8fcd044a3baa1bfc16704ad02e64eb8b1d01722aa21bbc66d08de1cea1b4cff5160e3f921afc4350aa90d262cb8bec86833e1c6d88f8b160e3c7219cc9d915560204591431b86de1c0c391861b180e18cc45086dd0dc20ec2174c39f00860e6a173c75705bb334466a8c1885b700dc00e42b187d20ad2153d2db0eca0a9a157c1d721590a9e2908722853733cc67a852a802300440c1429399e6087c69f4291a5b6121a140c04300c609760988a9c82f7010c0318a9d00c6010c0bd821319b2065a080c10108e627120cbc131031b1c5c885417d80862a74031417b808603220b9ce3b1d3604bc749416988d62f12096ccc7195a089465c41198032061a067c41103ea103a03fc3ed1226008c7a6404785520ba40b940438502012c3a9804708be046413e8281071e0e641ca806303061d2403f864100860a9c31480cf032e11cc59240cf8c8210dc00c88c5019e104c730825d029a19942e18293081d033e3208437003205ec0be85bf04ba398420890a5029a033a021c395073209f40c1806300fe190438b804708be0464140838f0eb20a440bd817d05ba10dc2df825d1cc2104427e90a5025a0a6c0218b8713f62e949dc8a6280ff018c1ca83990232011c13e8183055e1d4c118822f0e9205a4158818d00fe1d6414888c5178a11cc500418d88be04140c642b188d6119c31b8a3a82d308bc11880630732011c13e8183055e04641c78ebb199a332c38d816908b10abe3358e3504623a6c1128e44832f0a9c4ec407f9d1a395403f8197035a4bd472142a788da11c44ee408f87ae023c22b40f781ee118c2368bc481ef2eec2338bb6808f09f402390cf01ed0a4e85280ce81ef011c1cc80f70732011c0318435037503de38d80f722010a4613e8b4e8377398c74a82191c7d011e22a8046834b0fa4036407f80fe3a320cbce8d1caa06e46c7407f9caa06ec75a40718b1e393c74d8c051bd9011e0cb8753045e08c408c827d05020e6403181a5008e01fc03883cb050d09667858225202501fe1ed82870866102c03f8e431be63aec7558e551d6a162403c407f80fe39146f38e331c824aec927858480ff089474b8e4f1d3637b4334891a808f065c11783990ea608c408c828100c632bc12c807f008e0a1c21993b107950a1e71f8eaf044a3a5203fc119032e05d4117826100c60e541cc827d034a32bc12c823105020ad4164807f04ff4c64138d3cb0a55098626684c90926157203fc175085a128421480af000a104c00e804706b601fc3b740478986131c0234259845e05d408c827d05020e642fe93d1042246f412c9319085a128421480af003a1adc869933a84b31334249933b0039095e71c8e8d044a3a1a103cfc31f9e089477641a5823209f41408399072a0694103825904ae102c1e14207872a0e64140827d0232069403182071c7208947e78f29081606c49f04207872a0e64140827d0232069403182070eb2102c71f4207844a071c0d693e108163cea0d2c1a500c508060338186834b0e1c1388e391c6606e46c140dd81ba0aba0d0c2a7034208741128ed283433db410c8f0c832f0e640ad411987320464115806308aa19020adc64100c504be01481c70909046608c827d219e0e6471d83951d0e1c6c3498e9d1d2e1bb43134119873209f4867823704560a040318435009604bc88d8118825f04bc10c8e450cde38fa097ce690cde398a08fc437081d04667328219219e390206fc7410a9d02fe2388bb680a702fc02940db81b6216a06ec0dd043a086478140dd9da208947b340cf961a2a9c5808b13050e2c42050cd850432360a046c70918e6300a029c08d0142033c3a28bb51766))))) (q (q (q (ReplayFast.packedGroup 6 0x1c643b2842f026a09fa179cae318463094a1e8a82850b33846a48ca11aae215c67d4149826604d40a440df8aaa04c406f4271899e10fc35b42579e223fcc10c8f6e83e31d940c190f520da3fe47f181f103ca0bd47e28dcd1d2e095c09a88091c55095e07681351c5507c687a92db1fea3e2c10b8f5f010e4d520b9c67b00b100ce2cc803302ee0c720b7c20f0aea41fa0b4c397016904ee08b83c8825f042c0f582fe825b11145318d731749046e7f882251e1d046607a847302d103d602c8b03140902767138e1b160e38aa049c0470079022602c89b714ca29cc53490a31481011e031804710e2058c05a816f016a0d7a023c6310aca018c0b180b501ea4c741088302801b31ec006402b811204dc09380b5005608b48808578805704dc09382110c0205d4164849b2202046c01b803b00562a0402480930082079c0f88053035207d4034811908be10cc023407180522faa023c45904ae01c41ba812d1bce39147208e431c6619a4399804715d60274516412d844a3aac72a8df310ae3aea038ce991c762fe40384119826e049c108860102ea0b2424d813b220200ac54085470e260dfc22c82870c9a139419a837518ae0e52044c0b50112010411881e703e207d408c92fd086e10d40968ccb198a32dc65f8cad025e3302096c209220104660ba80b502660224116814d008207d40f881e7046204641bf845900a60f0c0968caf294a42bc14384e506ea05cc74b420fa12a09c208cc1330a6e21a408c909527961a2ca1c411990d201bc01c8089016a04cc116804103ea07c40f381db046204641e188690a6e52942af94388233083c0ba84bf099614842a8934f03fa0f0431e408981120a1465d83c90eca0224142813302320adc2928722856f0c441384285885e440418992db04ff4c249d78cad1966087c65c4089826605d4044801d092602bc158827f1806440213fccbb04fd0226044871b085e10dc09987170e82409c8cc408987924b6c0444119850a32ca044c093010f1d9482c4009810e0024044406580ca0462158c527212906de1128ed8831306dc0c442819e8e08747c442758446087470e417d95aa12c45d240c382fa030a10ac0c90eca43d400d42039c420854712418d9f1a3fd43388ffc8037006c0be86fd04ea1012061c97901863ec20bec979044608547b940c3843a3d3a05ac04304060e6c05a817d031a149484a9093004e030c0bc906d04ee392c73d8e77160e361a0c6c043016a32d40be8cb3031a09fe099827e8407063402180b5196632d40be8c090c2e18649d7418d82fa010c03182b100860e6c008817d0502018a05ac04300c605f405a8203079246f49aa40b5826606340be8043056e02d4880860f07e50ade15b839b00c60f24836818321ea074c168822308050b4675a8eab1b1e2c1c72a42b780c60ac669b8c0920520f22142ccc7044632e20c6c17d0086018c0c680270792440469b871721250a061e48203a37a44020c6c17d008609dc1cd9029181102d696d8026816319d433d8f8c804f02d409a80b10086009a05ac04300c602c438d83c8816305ec0588317279502c60c680630406086c3a98043092602bc05891011a6e04dc05a834d221610d429d8284831b080c031821b031a0a047de8155072e0e44307875300861d24318842f086a440419e808d050b0164673864f02020f8a140c203091a05ec10d8437204e1304132d111220103de07b8058831b080c132804300c6063469b9101062e0a04885815f26110a0602184a313c50636132804300c63364109818c84cb0a0410dc3152201080e021853300c507f626484910915073e2758a28833f1364025419d83e201020cdc02307da060601781812019064e24686c282c31a740f982848223235c1cf41038756122202cc0530095009e35a907f0e36018c3b28137003203246788545022e0c5c85794a507ba01641d685830b3207b402980fb1dbe012c1f284950cea09241218e251c063b947908027036200c42d98ad90325016635a907f00c61c6c3b2854519e2032409b8117062e42bc2b187a70d96126499a918300a61ad4064830f041e1d5c1cb833d223e004c0378529065617f402c85db03d903ee025825f020603246788117022204c407d8421263103ee12f810319e203ec0ce83dc81f7097c0818cf10cf603ec0f685bb265e41c20adc26b0095045e84a93cb006903ee33c867301f50446033804a821f04c418e85408213012c135826513a5041e1ac838a8207086c2a140fb9ffa087c78a40c383a6060a03fc07f01860794031870301f60bec8f991930e3608c418340fb80fe030c0f280190e06040c17980c7204a1cf4073815b045a424c10840e78b3e1c6c1c082bb1ddd030e03f870305fe0be407d86e323260dac9a8823105a202bc15b407f8e0601fc86282ff05f2040c8f9871b0792018a03fc0c30e3601fc3b280c880ff1c0c03f80e7048a09248c986b305f6031c36592d90b3213ba073c019018601fc3a287030a76039c2cc819f03ee041c17d80fb02120af499d8890820f0dac1a8830b0d6a0b42073c01900fe039c17d83af06d61d940fe8327061602bc16840e780fe041c3b281fc80ff00640f081df00fe066c15e820281b3091412488a081871c0c8f982fb0a76377c063859f0d9612442064093806e00ec129849b04b501fe0e990c48083) (ReplayFast.packedGroup 6 0x1e8ca2091b30b4a135c01c840f00dd01463ab849d0e2a20041d5925f056901267fa858b1ec201dc79980311f8e3f6c15480011ffa246c6418b9307ca11942028ce5058e3f940458fff0272169435a87a3093a101a01dc04904be000422f80a30f1221bc33e804a802f000411b8ffc80131a448004001801200ec000801700a1000601d80090002005e0e8831c8003000400b8f8c800300ec00080090c660abc352401780023fbc339803b002e00244ef81d503a6075c0cc8dcf1f8e01847fa403b80023fbc799803b1f1a19cc0048633091e012a028cf8d00c600047f780090c66026404d82671c16373c74c803725ea019435284e500fa055c13c920e80770c7400480510076373c0008fef03d2140418840518076373c0008fef002e002404b8e0b1d320b7c09a8041045e38b40f28f61003e3f1c07680508077017c0044001801201c402d8f3303ae3fd40008dcf00763e3400b84331fca244c2c483ed0369016e0008dcf001210cc87a8368800300ec7c6800900024bd47fa80851c1602cc2698f33200205a402d8fc68167057c05a9000810b18cc004800100cb05c4032925101e24862032c6f9241e057c0324001801200ec319800103de063402c4001810a3ccc06580370076005c31986f914460f6c2008ff5031a3f942c48000810b00240b8803b010a032c16d80371f1a005c6a88d5503aa134c9c380ff09fa03541fe8fc70166136c12582c51fb60c647a983791629032e01d80850012523440c8f32810b002401d8f8d25ea3fd42d7807103d607547e38f3300b6382c0428fff0572212c8608a8b119d02163b2800880b7002420f87bf105e0ae402d40718306002202fc1e7063900ee00b8009063a07940f381e903a2373c7fa8f33030a4b8c3df882f00763f942c483ed0bc2101402dc7651ffd00ee8368008802f2a3c004cefb0012005c02f805b1b9e00dc0d48d511aaa288c7fa81b1038e00ec799405b838206bc02d405f9aaa3544004801700be032474c80711b9e11bc16d81350262045ca52831702524d3490c8477241d01c60428f3300be3e3400b8efb004201c4a314095806a0c5c08b40858012017c12080c880bf3bec02f8dcf0042005c00482351e664b8c038c1450f6d017e0048037002e017c7fa81f51445017e004805f1f8e0b7c00b8efb2002392411c81db1fb63ccc14a87b708661eac0388fe480bf0b7c0ce405b9f1a08d47994017802e373c02d8ff500be00247f7822f1f1a19cc02c405f81920b7c0fa804080b73fbc3378058802f005c7c68fef001202141178efb001208d479981af00423d8402880cb1f8e07cc18e4051a5c61ef43bd8607005e017c02d846508e20142042cefb00423fbc3198ff518ae162c2d781c907de21b200bc017062a3a6200bc25f01923bec0e08fef0ce6026c00482410615002677d80091f1a032400b8dcf004207040428f8d1fde19cc70580950c6635446aa81ab01963f1c0e18f330a1a24541f386011fca0844216840883873e347f786731c1610f404a8633020a28d46b889da83573fbc339843d012a00b418740859c1600247c680171b9e025477d81c1004200b404280e900b61ddc0a2c7ab086625847f240859c1600247c680171b9e025477d81c1004226dc2198fe50b2a032c7e3808504f5032e0768e2d026a3a62042c0091f1a382c00b8dcf08663f940a28ff5012a3bec0e081e1010a0c4c4ef40858cce31940b49000802f014c00b403b81fe3f1a00bc0091f1a382c31980171fde026421e8673020a28d200bc0090c66005c04281e30076077c0c68fc7019211bc6a88d55056a08fc0cc94a5041e3f6c5c98317054a3ee2042c0170352382c77d8f330866215c7f24017802e3bec0048f8d1e6606ac7058031253a1edc40280c908de18cc6a88d5518ca10cc2148fe504b600a42ca82b7076a0ad41ed80470795005e0048f8d1df60b2c9c38ff507b610042c581c325923f9442680291d321eac07d90228013018c31980091b9e0b7c12f8e0b1df6353c6a98041033a02140d481db03ea3f1c7f78c571e663fd448a80310b1618043038eb112363d8411484ed0dd61bb41f283e102ea08443e587631ffe3f94029812701960aac2d28017172502160048dcf1df64bc40208ff503b6162c0d48e0b1e663bec21980791fc900260248dcf1c160b7c00480971fde3bec0108041010a06a40ee84331e6621147f240859df6382c6e782df0012025c74c8041026a38b47f78021005a3fd42c5808503b23f1c1e683ed08663f92042cefb1fea162c0d48dcf004209ec70540099df600847059001065201040d48085065600b41158f3325761ef43bd878300b60024074813902ce3a62195c021005a0caa042c1a91df60084705802d1ec20214195c43b087a3fbc350843309123f941ed85952241021603b81a91df6008401684f3010a3ccc3c081dd21322fac7fa4329808200f44db8e99026a4d8471680ed1f8e07cc0ec8ff50b8a3cca193c1631d310c7602082df8086400213dcc051e6501865c983ef00c20b6416f877904f5018603085e305ae0ca218ac05301f505de2cc817686271a6c80043119fea11fc8368fe4861f016c3ba877b21821dfc41687d5257600242ac827b1e660cec11f8fda86173ccc4da946286131fcc1a34307855216cc420430382ea0bd638787470e3e0fa42cf835484ff)) (q (ReplayFast.packedGroup 6 0x1f60bd910100e303242a28cf10275019e03380011c3e085c711406784ea080a032c0b50749018611182e080b70b041478720808f0e4405a4037889227f200ac039006e014c02380150ead01261ea859a802b018c02380150192084c21787170a6e0f4a00ac03700c600e402c80670a6e0054210847900b627f45058051285a0124030812d1389016e0318039002a00dc462925f08f2108402c80670a6e0454037804900b601840328ba911b62992032c059025a2f743cc8a7280c31c2498c87e50992112a02dc0591596236c520404988f2055c83588b8802b00dc031803900b2019c00a8bcb17922eac01e8a691ae6050c56690fb1719005601b8063007201640338047002a21a4028846b009101464fe8a0b141200f40ab89b71ae6271200ac03700c600e402c8067008e0144231805b007a012400a8a0b0a222822024c53700c615340d08717085e04c4024910a80b70fdc02c401580b2014c00a8bdd14e62b7427680551c6a204a00ac0592146144456a907d002a0282028c05917522f044ff90a3007a2b2c87d815700a1011e02c8039006e006403180470e4a1c7c87c828f0e12016c82d8435015a095c261875b00c2118c23589fe80c3016405f8a0080b7186c02c885b086a097c12b805b175e2f5c5d08a05066a11143c283251fbe2b445e2823b1171016e02c847308da27fc46280f4808f018c023805900321b7c38c8435085e095c02d843f003a023c08c404780c61b7c38c803b886a10bc06f403980c60c8c01c80470076057c0aa8709086a1c5c01b806304ae017c5eb8a6d17aa26645d0405f80b2038c23989b7138a27ec9c88a08807700e438b803a807300e406480430e4100e6031842f007205ec02dc51d1a3a0a6a01cc03900861c7c217863100c6064c01a80e0807310bc031821307a500c6018803913e100ee0708062806f00c44f880370073018c3a4838d01c100de018874910b6018a018c06300620324109853b0e0609748854031807200dc00c8063008200c40ce81f30c8218a43188435086e0aec0dd8413007603da018c063008200c401c8037003219043148631086a0aec0dd8357007631b407b4031807200c4031805185f611f4743847d05f6396c10c8e388073014401c80310e0614ec00c806306de11f417d8123077210bc21f810680a3054c01cc03700621c0c29d801900c6059c1eb8135026200e4391800b163652941d590af078a03dc0d0403980c60f5c01b80310e0614ec00c8039085e10dc089910b007610fc1a980f7009326e4054403b8cc6041411c88a0807318c400c86290576522407380410e0614ec2138431087e0a6446b8c9111420a2411c803909120f54918403989fa01ac1e882ef082900de00c83e9133a18a407340318e0614ec00c806300820dac618942523ea464c8d9865f123e059c320828f086a10bc24881bb0a560ad407280f68037086c13240178526356a004c53b049a1d0a000c01707b200047fe800904763e3400b804b20021d4c03380628013005c1f48fdb002e00240008ffd0096006c74c8157079e1274031823100ce3e3200dc327002f005c80080b507223f6c0aa81691f8e002405989b700863e3403183730036032409a8e2d01da373c97a84d31fea06247998253060e19ec9078fef08ee486200dc009002e400405a83911fb605a47e380431f1a0dcc0008ffd0c2a09241218e0b1e6606cc15492b90f761fcc502801b068a0c04108401b80023ff400b82491c16400405a83911fb6010c7c6837302d23f1c1218f3303660aa495c87bb0fd2034417540179d3200244fe80171f1a018c0008ffd04d2006c329804a803740040298756802f400400480011ffa010411d8fdb0462006c09c8167027227f400b91b3276642da00dc0011ffa08f470582311ec201dc11b8f33006201040d480091242020c2d987811fea1d840b0801a802f12741e7400980023ff400b90010d1e00247c6815b00c5006e50d8fc6802f005c0048f8d08de00047fe8d511aaa3fbc04c809b1c16373c74c82511fb6006c01e813102ae483c9d18611243213e4124866108a2114c32a8663019207bc7fa840f016216a41a78406803700247c6801b04d6018a00dc0011ffa00247c68fef0132382c04d8dcf1d32094401b801b051a0924064401b9f8e00247c68fef1d32400404c8e0b002e00047fe8d511aaa3f6c1bc80390d123fd40e6865506ee092412783db01923ccc15485b305fa1e443df882f0bc61d9400d4039833e114401a87350ead005e0048f8d00023ff4031826b007209240648e9902aa005c7f7809b1b9e48642288290802f000400b8ffc807300247c6806304d600047fe8e0b01323fbc00bd0010d1e012a004c2df008200240f4803a801300246e78039002e3ccc7e381b900023ff477d8021047608f47ed8e0b0552025c95c8fef0f6e10cc3d58fe50b2a2fa201cc03903e6010201cc0091b9e00e477d8021002e3ccc7fa81bd054100ee0048dcf002e3ccc0008ffd047a382c1b4809708663fba01cc1e5008100260008ffd0012400401d8fef00023ff41188f61002e3ccc6a880410476067411e81a903ce07d47ed8fc71c163bec7fa82a9006201dc2c585b3032a1ef43df8783105e0124235847308e2022c2f08139080a3ffc01c805b067e515c028405b8cc60fa45fd403999ca0b1c85286b500a2) (ReplayFast.packedGroup 6 0x39627c840e804f07dc01340118022067201bc011006d0146008805081c7004409740e180225192044c0110111037e008816080ff004403f40db8022112206cc0110691035e00884568173004405c40d5802215a2069c0110835034600880d6819b00440cf40cb8022059205fc01108f902ee0089304816f004417c40418022010205ac01102cd02ce0088baa8163004462840ad8022315204cc01115d1023e00882fe810b00444fe408380221d5a03dc01115d501ce0088c5c80cb1d3c3904061933a0fa43a3859f0701013e19882d91f7d00f602c804f007a018a027c07300ca05644b2403d807a0df4027403d809e0044041807b013209a403280610cce048c01e8157177602143878cc90bee040c0ae8bb708ce0bec2c98f7a810b026401e81571776020c134807300ca308c5418a1f09d211cc81688371062520418d403d80e600f4831814c80e7019402780730c4a2eea03dc09905b20212039c0b10132013c041833106fa01cc4c58473152615cc8e34073813226dc51982d709d61b4c039404f959601840278a11009e026403d811d177d01ee0328bbb1a8a013c4db807b177e026402784e10282287a03dc07b1775013e032809904e6013c04180d3066e023c5dd8d4515260a0c16c87f726d6421c2ab8a8328e215bc5db408f8132020c19b898b177d020e0308b8a809f026409c8061019a023c5dd8473010623cc5f080610132013c1728bf4811f0264139806100f6023c6118bf502420b5c439408f813209cc030813d27f22f8203dc06502b20bd2027c04f177501860308065807a2f02030c09923ea2eec030807b01d201945198af108e603340418c23138e013a041c333095501968fa80611596026403d91f51776019446489fe80cb01948fa8bbb09d21c0c50f8651284a464c4198bb70c661d2a032c07b013247d45dd87032826049c1b0831f00ca03448de8231016e303416980cd039e27fa03dd1f500c201ec041808e80cb47d4032404f802203a40e78167009d020e0308703015a2bc40418a32815b1c0c03080991776199c27480ad1396137413986511072129433391b323261dc46eb40ad8e0601845dd866701a246cca1285fd06722edc24485d708ce3ab2047ca430e0626ec041c081284a2eda03dc9ff177611cc03d881d107e194495a84af0a0a11044448bb680f72eec239809904e65022032cacb00c327fc04c82730cce09b4244807b0a620db43818c311f2a0264139866704da122403d85310dc6524c06c823d1e8e3e241828064807b2efc00880590cce023c5dd808300c2026401e80bb015a2a0c0598143016902ee008808f177600f402c809926ee27fc07c8098811f026429f808e810702640478011007a01848de80b7013202fc05d8bbf01062b2a05fc06100320d8c0a640bb94860264029804b024e1c240308461136e428c5db40b5a4262f82058c099065a27fa056c0990162308203dcbbb113e2de45db4061802202640318bbf00f60f640ab803d00c202b4059832508b902ce04c8ae31ae62a0a056c01101322efc03d803d138e049c1ec872702ae018c03084430e1202cc61780ad268502ce0ab8aca815b004404c8bbf00f60f64393803d02ae018c030844306764dd4617866f015902c61398a1e815b11e41d584c91ac234b411c9072813300445d4408f977e01ee0088bbb011e016439386670eae2b2c19d845b01a201ec36884e901321c9475e8da70d7a1f7c09b86ef016e19d443e8bb881330044047872700b2199c3ab8bbb1596034403d80911d3e026425492e10147440400a40998676116c27486bd21020dec5cd844500c5024600882e6811f01ec02c801102a6144c39386670eae02443338bbb176e12243aa407b802202643938bbb00f6059c17980530eae2b2ca1e89b700964c7423984351d6501ee04c8bbb024601640518a83143e09cc816814310662f848ce8b7900f6023a051c0a3228a01ec86586a7176d028e27480a3136e29dc13982d90af9028e27482e5171615f4050c26900c502665338bbb266628f444988310da230040b9935a811f220c5db408b8eca0f22042c2d71525020e19d873880cb048c2d6853100f6219460f8a1f150609cc385406184ce09a4518405b899a15141178646808f048c0a8404387aa1d6a013c2f70023010c02d8027008e02d40b18011024e300a02dc05b00ca010c030406580ca0b7435440658086005202dc0650022016c98e406580b6010c03186df02c6019202dc043002a34dc1748043010604d48808175086e10bc1c681310e12438460186310e821ad402d84a70321020e031839d1a6e216a030c1630022018c1c98017802e349c10480398106018401c8efe80c301849e240839f2601847d9407d9bf20894709405f80be0002032c2e9045a0192021c0430305017e7fd86692005010e021834b0022011c0a34043808609f41d0839d029604d49dd4043816a010c0b1801080871d9496d9058807308840004011802200e400a910100e2018a008c03900be018c00892db10e21594108821517a900e622a804300c60e1c31482110071017e02f86a9002a115402f806301b61aa402fc063008601f405a815502be1d2402381690086060c02c80e300be020c0688a19158e20cc3808afd150e02ec8f68ac5159a18cc0cc90750a72113427a816f04a9020e071817d1411))) (q (q (ReplayFast.packedGroup 6 0x97c30180251dea337c67182271bee3ba47628ef30752008c2c687cd005a16d497182a91c761edc3dd87bd027e04d43c687e90ef63864076900b07be0fac17686cf014e2092012c041035207741178057086a00040128e4f25c6295c3db4025808206a40ee822f00ae10d4000858f004200fc1428c05008206a40f98435000251fc3d7878f026a077467e8e1b1e4a00947918429012900fe0108e05007e37ea02bc03100ae04d402e808597f23f8477b8f2f1fe22114703405d812e37dc7068e05041637ea02acc051af100fe9718595260d002e21b800700a610b4219906d00aa002c01e805d007e006429b8085045608bc1308034810b00c40d0804b88e2012a005c00b00bb0f0c83680148017002c02ac007086600c402a822f1b12015e74a80971bd9015621b850a801710b4836800b000e014c01fc003002a08c411680090105002e8368433085a001c02084370a6e485401f80350926002c02d80ea807f10cc0038003077a010490a8019007e17ac160403f8a964434160402f8122000a003c02f0062000c0038055007e349469181971ce501560038c8d191e065c6c4403f813608cc6a68d4b032d00be21a80078182015c003805d0116015415780b7010a00f4017803f0902049406980028183015c05b800700ba022c02a82af010a00f4017803103f21204001813101a502de8368006811700c40638d2280bb00c40638d2480af031c0184055800e00bc018843321ea031c1a040078062031c2948cf10a8a00bc018805d0182170402a81a90116015c003803d07f60b0c05b40558a8a33c4064805d01de388c06085291db600840178433006203743d7878f0a6603a47bb8b3300aa039a074c5c1006205dc30c809501d103be018813501d309040fc40e780023b6c2c780211f0e321c06ec00128fa3b6a060c001019201741218f8f005e10cc76d858f0a52008404281ed021a0b3c2c2405d805e0324219805d007a02142948f1d01de33c42a280c102660f0ca5240c1806200f402a8e231db60084064800128fe1ea43d790c10f1e0304599933d1eee166435a81a325c63e3a02ec52901de000476d858f005e10cc7c383db004205fa017c03100ba00bc06e854519e214a406480710136092476d8f8f04823c74105828b1f0d038e28c8290805f038c1ed803100ba00047c48dcb07ba3a541318217026a3d7471482491fe20904797802f28c61ef43df877b105e402c2c28fc302f23fb2071c0e30079037683680dc81c700c402c826b08e23e2206ed0f5008903361e18722818f09ac02c40c5818a014c063823100c610d406680dc818f018c21a8001018e07c206ec435011d033638a850b0a9a0242063d06d0cd2374479a8b071fcd0316031803104d610cc1a040859b6202147c540af8a9625ba048c0830e061c8a007c54d0a9642b402085330516003c2fe91970b7e16f404840a18992047a048c0fd0349023621a80448117022c0468db1038a3b6a046c1cb037e365a045cdbf1dd207047bc408587da3e1a030cda31e5a0fb479840519f0e062c7cf404588260afc01e403180c600c40938045026e1c24028805300c20c84057902506ba127416682312826024429b809323324104a52855e80c300c40938051008a04dc13f808a80a300c482c862f006241648708045024e04dc38480c501761034265849100a2020c31888e480a300c40228127026e416438490e101761034246849301263ef2022ca0900c600c4062804500c2014c025808504d20142022c0cd02a626dc2788045007a02141728a0500b2139c2e785d508da466c41b8a03259a12dc418918107e2125c5f94045808a00c4384808d21c24534041408d808a14f40188709024e014c041931d1dba064c8854045936e0214502804505ca00c41b3853d018a049c02c89f9011a1b4c1df8421140603d429692d100c61af4134831a808b452c018c031136e03e4504804502a60332022c0f1006226dc05080450109028600c8703018e013c5128014811f1d94391404fa202084439e8722808b011403180f10306010400a91010cb1011600c8031136e03c4a448a090142011405b820127ca00f2022c031136e03e450480f11866039a018c06301e203e4022874500962824078808513f60c9406e812305ca14ec134808f1a863de4020820f03520dbc018804f03ce07a40e8906d1b7e3f14792819b1f81023e07480f1010a09a407f89fb064a037438188210206023c1b684b3002a038c0bc906d03a60d02081c0dd01e21c0c02081e509a2005207fc0f10032053c06eca0901d203e407880450e8a021417289fb016a012c07f89cd00c60c941348e8722a639cc5018041002207640f981e50b9e06a406e8d891c9e3a5c71d82a30042060207fd36d00c503e6078801900c1011650480e9010a0b94078870313f605047e58821008a02d474f40f1941227ec0788a0b010a018c616805881e328140428a0b00a6012c4fd8093136e282417284bd00c5037600c8917018f031c27b80dc81cf27044ea811d13b9033625a8a0481430b8c16c89d480c3018404283650c4a27140668a0901420dac07340a180a6028451040e7812626dc9fe899c819b0cbc0428059012626dc50482e509e20fa430d899d0d7a1d1c83b83830d9a1fe43fd90971062129431986f10cfa175422f8be30079032e06690610195) (ReplayFast.packedGroup 6 0x3242a28093000200c42a580fb0a9a04c408b90af0156008401180050b3200cc1598245135a02fc2b5400d800e000c01c80070006187400587090075002e00380030016216c00b86a88017001c029800b001a1c6c3148019002a18c421780830a761e9c088821b069d00360058007000615140648cf1001a186498c400d800e000c6788545001641643848053001a4c6409390af08520012006c0830f4e0d940bb928e8017001c00180710146001e003887b00064b6c83687650e4644c4005854d1539002e0298090800f0f0c5124005882600f400080050016001c1f38db7043e3672003c51f1f390016209803d0002001400683ef0a1e001a006c517000100161f283ed0009002e785821f1f41000e00f817504620f0c020800b085210d453d86a1045608b411780bb087e003400e84c904c2000c212854d0055003600f800b086a29ec1178429078608b411586a1019a10cc020823102ea011498c80350ae24ebc108856d0006024c1f48481005641141fa93e701a2219c6c58e51160e3a82001c3cb00d20fd4001400b803e0f0c022800b14f61aa40938d6d1ade442a005c01f045e08b4115804103520f0c1188175008a002c3078631086e10bc880871b024e424c08992db0152003400d81fd03ea0982006cca51aca33fc6b58d6700f1002e00f80cd0eca007c02980bb019a08b40ba822f008e08c4082822b008206a401883c3008a002c00681f50b32037c000800504c2081c1cc807d25c61edc14387ab026204d408b810f009e0bc419e837505520362006c01f00a602ec066822d02ea08bc02380410786011401f804d001a10b40a4801110d246f42af8546802305d41e1843f003a04c401a868b00b6492a006c231001608bc082822d045601040d4803108724254180800d002200ac103813500960e6403e92bb0f6e1eec3d587f3009e0dd41548345010202ca027ce312012069c780400d801a0002026c0b5050d00fe029822d012608c4005804102ea02ec041822b045e1c9c3a184cb09aa10940c382b5057a045c8578301009600fc80482251e01012e02081a9010900fe02081a9001a0e6403e80112576081c3dd837505520c2200fc041009600540f481e7007e4b6c01e8015008a0134836801f0001012e21a8433002a010415381e903ce0744027853b0e065294098804a809f014c027804103ce07440f480830a9a012a027c09f0e4901367b59013043a3fb2025ce3505a101160298045007a012c018404588be010401f801502ea08c41e18045009a013c2098069056a0154072840f09821314885820f00a629ec53a808280ab117c01f801502ea0104022804f082601a415a806b002201341189251078600c412f84d709aa133c885820f00a608b4117934f14ea47ac05f838500aa035c02b846b00b1015e04c8343015901560188059011211ac5e58acd1ae62f22027c041009a00fc00a83c3046205d40fa85f10bd60ab41168743009e104413886b70846425415882970511013e26084f901c23064354404d897e1324067404588be00fc00a8175008210dc022849300b60072022c45f007e0054029843714f610b41dd83c301764c64027403fa0da01040f381e9082500be140932c805b02d41e44025836e4f0a011c3dd0a520f9c01e84130bd6465a010cedf04463b7c10f8f08803f31f410e801e801b104c01e8259003e0894006401f8bf64042005c11b203100261f2803c800f3e6c1f68fa080071d0c041400180060084029802d0b4e00bc001800700164c34022802d0b4e2434240803d000200940118093146d0006005800700064c3484d804103a20084000801f005a07c42d38009035200c4030804d07da267c3768fe8805b21c4001400980420024003800300164c34022804103a2031402f40258042000400480070006002c986804103a206a484d8dc91ba236fc6e68dd31afe16340c286690dda4274a4f85dc804700840008009000e000c005930d008207440d4909b1b9237446df8da31b9a374c6dd83a90b1a0614301866902d61bb42154021800e002c001930d01190026005800700064c340228435000e002c001930d047608f4118804103a206a400083a3001237246d58da31b9a0ea42c6816d0c0a01dc2d9929b0f6e42d44028829041a1ab418086c10eca4f346e9909d1afd0026001800910e1007e0118fc48013001c118800300164c3402081d1047a00041d1850b005a08ec20e909b0ace169c0f880210046002400f40239f822c1c79240219eb62c1c78c400980ee002200fc003000e002c986804103e207440d487b70eee210c030900b026a386a004c0010c0a07c43c690b5100a0834180830d00123edc9e6829f013a029400f80ed0179002658383b71e464f341234003800e000c11880148007001c00a8009045e000a004c00704560052001c007001600840228041002a07fc0118435000e002c0228053045a05d400180250786020c450872307ea01fc21480090591009600580450006153400583fe8047368c6bc8d970016372401485951ba2001c02081a91809008600a800b000e01040d481dd004237246cb8dd11b4600a42ca822f00a90086003804103ba07cc0d48015001608b41178057086a008c77e8fe71c1a40847e48f351fba008401682a9260e063a011c041035207cc0ee822f00ae10d4000822d040a)) (q (ReplayFast.packedGroup 4 0x260298005000603240048703011d002600280030192000413b800b0106001400180c9010e00c4004800d00220b5409a854d005e11c43b280050006019c06480c30d8a41b40284011991201cc61d844505aa055c57b400d800a000c10a400b8006001439087090d5209ba002c0010062000c00581752202183c3188435086e10bc1e18127000a4bd4006850300220d3c98c85c10b761d7c67c8c9b19b634e420b80290b2a32cc60281ad193e042c0134011a5ea10d429e85370a724b2c69792ab193a34ec21e930900b204045e2400d8c5e00260ad8030800b00040059101024e0f0c089842f0e8210dc21a86310c5e183c0ba803100060014133826b021200241a79319087e0124050875f0766036c058807b0102328a004c4cf0a72038c20780db0c9d00160059101024e10bc1e18741086e10d4001850309fe001496d9319099e193c2078008800b0284002803c80174b6c00a40058a4614846948d2d07ca13fa000c00d00221c6c38b800b0a6e001c02980010062000c00a8435086e10bc88080052656005c01e93f100864c640a4801908e200dc232826701e631d200ccd2d043e33aa00bc011086e10d400380150032003438d8717001614dc90a80af055a13241e8801b0d760ec2008c00d000e000c29987150016014c000869f0a6e) (q (ReplayFast.packedGroup 3 0xc002846f000e1514005812307560bc410783b302560d8c81d801301aa0a5c14e8bef00de090417781fa8017001400180070a8a002400083c308de0f240988117294a42bc1d582f107ba002c007809300d603da007c00900020f0c00280030a8a03341e481310756486409a802d00ca0c0c99a80fb032219949f58657017e0042005c00900020f0c0028003000e151400583c902620eac90c94a507ba42bc08b8015005a01b403a80650a96003c20c4015800a000c00080310126042c00b801517aa11a437f8af2802f002c018826704c604243a280b8802b004402983a705c6032a008c0250d290036002851b011d) (ReplayFast.packedGroup 0 0x6300020014001800d19e1000600483c30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32411 : (runProg 6 (evenMask 217) (s32411,get4 s32411 0) p32411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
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
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h64 h70 h78 h87 h90 h94 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u78 (R u70 Z282 70) 78) 102)
  have u72 := (R u102 (R u78 (R u70 Z288 70) 78) 102)
  have u66 := (R u102 (R u78 (R u70 Z291 70) 78) 102)
  have u86 := (R u102 (R u78 (R u70 Z293 70) 78) 102)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s32411 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R (R Z7793 u64 64) u94 94),(R u1 Z3 1)⟩,⟨Z1040,(R (R (R Z4831 u26 26) u72 72) u90 90),Z1040,Z1040⟩,⟨Z1876,Z5692,Z1876,Z1876⟩,⟨Z2681,Z7110,Z2681,Z2681⟩⟩,⟨⟨Z309,Z3861,Z309,Z309⟩,⟨(R u87 Z1236 87),Z5001,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u102 Z2086 102),(R Z5857 u124 124),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R Z2866 u64 64),(R (R Z7344 u16 16) u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z602,(R (R (R Z4319 u26 26) u86 86) u90 90),Z602,Z602⟩,⟨Z1466,(R (R Z5340 u26 26) u90 90),Z1466,Z1466⟩,⟨(R u45 Z2297 45),Z6402,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 Z3121 45),Z7462,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z908 u26 26),Z4572,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5503 u86 86) u124 124),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),Z6758,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3385,Z7650,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,(R Z4855 u72 72),Z1108,Z1108⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5721,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R (R Z2759 u38 38) u62 62),Z7223,(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z3992 u72 72) u86 86),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1306,(R Z5048 u124 124),Z1306,Z1306⟩,⟨Z2196,(R Z6134 u94 94),Z2196,Z2196⟩,⟨Z2886,(R Z7370 u16 16),Z2886,Z2886⟩⟩,⟨⟨(R u45 Z634 45),(R Z4368 u86 86),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1517 u94 94),(R Z5379 u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2323 109),Z6456,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),Z7508,(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u87 Z979 87),Z4692,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R Z1675 u94 94),(R (R Z5603 u26 26) u90 90),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u113 Z2554 113),Z6794,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3463,Z7673,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1186 87),(R (R Z4924 u26 26) u90 90),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2018,Z5754,Z2018,Z2018⟩,⟨(R Z2811 u23 23),(R Z7302 u16 16),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z4070 u26 26) u90 90),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1394,(R (R Z5219 u86 86) u124 124),Z1394,Z1394⟩,⟨(R u107 Z2227 107),(R Z6270 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2960,Z7399,Z2960,Z2960⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4454 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1588,(R (R (R Z5438 u26 26) u86 86) u90 90),Z1588,Z1588⟩,⟨(R Z2456 u64 64),(R Z6492 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3262,(R Z7569 u94 94),Z3262,Z3262⟩⟩,⟨⟨Z1001,(R Z4768 u72 72),Z1001,Z1001⟩,⟨(R u102 Z1774 102),(R (R Z5624 u26 26) u90 90),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2605 113),Z6842,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3517,(R Z7734 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z166,Z3820,Z166,Z166⟩,⟨Z1212,(R (R Z4979 u26 26) u90 90),Z1212,Z1212⟩,⟨Z2054,(R Z5787 u124 124),Z2054,Z2054⟩,⟨(R u87 Z2832 87),(R Z7325 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4202 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1430,Z5258,Z1430,Z1430⟩,⟨(R u43 Z2244 43),(R Z6314 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3042 107),Z7428,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 Z816 78),Z4512,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1611,(R Z5459 u86 86),Z1611,Z1611⟩,⟨(R u49 Z2505 49),Z6606,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3322,(R Z7601 u94 94),Z3322,Z3322⟩⟩,⟨⟨Z1024,(R (R Z4796 u72 72) u124 124),Z1024,Z1024⟩,⟨Z1843,Z5654,Z1843,Z1843⟩,⟨Z2652,Z6872,Z2652,Z2652⟩,⟨Z3572,(R Z7776 u94 94),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3637,Z7804,(R u1 Z8 1)⟩,⟨(R Z1064 u23 23),(R (R (R (R Z4835 u26 26) u72 72) u90 90) u124 124),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1881,(R Z5699 u124 124),Z1881,Z1881⟩,⟨(R u113 Z2708 113),(R Z7140 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3866,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R Z1275 u26 26),Z5007,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z2100 u72 72),(R Z5870 u124 124),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2871,(R Z7354 u16 16),Z2871,Z2871⟩⟩,⟨⟨Z607,(R Z4326 u86 86),Z607,Z607⟩,⟨Z1472,(R (R Z5345 u26 26) u90 90),Z1472,Z1472⟩,⟨(R u45 Z2301 45),(R Z6414 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7470,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R (R Z933 u66 66) u90 90),Z4600,(R (R Z933 u66 66) u90 90),(R (R Z933 u66 66) u90 90)⟩,⟨Z1657,(R (R Z5588 u26 26) u90 90),Z1657,Z1657⟩,⟨(R u49 Z2525 49),(R (R Z6770 u16 16) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3399,(R Z7654 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3721,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1119 u6 6),(R Z4862 u72 72),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u102 (R u70 Z1973 70) 102),Z5733,(R u102 (R u70 Z1973 70) 102),(R u102 (R u70 Z1973 70) 102)⟩,⟨(R u126 (R u102 Z2768 102) 126),(R Z7259 u94 94),(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4008 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1365,Z5198,Z1365,Z1365⟩,⟨(R Z2204 u110 110),Z6182,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2891,(R (R Z7376 u16 16) u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4428 u26 26) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1541 u26 26) u62 62),(R Z5387 u124 124),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u109 Z2327 109),Z6466,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3232 u64 64),Z7527,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z989,(R Z4712 u124 124),Z989,Z989⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5608 u26 26) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2558 113),Z6802,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3488,Z7678,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z141,Z3774,Z141,Z141⟩,⟨(R u87 Z1190 87),Z4948,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2023,(R Z5758 u124 124),Z2023,Z2023⟩,⟨(R u87 Z2817 87),(R Z7307 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z4078,(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨Z1408,(R (R Z5237 u26 26) u90 90),Z1408,Z1408⟩,⟨(R u107 Z2232 107),(R Z6280 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z2989 126),Z7406,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z772,(R (R (R Z4458 u26 26) u90 90) u124 124),Z772,Z772⟩,⟨Z1599,(R Z5443 u86 86),Z1599,Z1599⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6574 u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u126 Z3294 126),Z7573,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z1005,(R Z4774 u72 72),Z1005,Z1005⟩,⟨(R u43 Z1801 43),(R (R (R Z5635 u26 26) u90 90) u124 124),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2617 113),(R Z6849 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3525,(R Z7738 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z177,Z3828,Z177,Z177⟩,⟨Z1216,(R (R Z4984 u26 26) u90 90),Z1216,Z1216⟩,⟨Z2058,Z5802,Z2058,Z2058⟩,⟨Z2841,(R Z7329 u16 16),Z2841,Z2841⟩⟩,⟨⟨Z565,Z4212,Z565,Z565⟩,⟨(R Z1434 u26 26),Z5270,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2248 43),Z6322,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3056,(R Z7444 u94 94),Z3056,Z3056⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4532,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u87 Z1615 87),(R Z5477 u86 86),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2509 113),(R Z6649 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3326,Z7612,Z3326,Z3326⟩⟩,⟨⟨Z1028,(R (R Z4802 u72 72) u86 86),Z1028,Z1028⟩,⟨Z1851,(R Z5660 u124 124),Z1851,Z1851⟩,⟨Z2661,(R Z7057 u16 16),Z2661,Z2661⟩,⟨Z3585,(R Z7780 u94 94),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3652,Z7819,(R u1 Z18 1)⟩,⟨(R (R Z1093 u69 69) u86 86),(R Z4840 u72 72),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨Z1885,(R Z5706 u124 124),Z1885,Z1885⟩,⟨(R u113 Z2718 113),Z7158,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3881,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1292,Z5025,Z1292,Z1292⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6006,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2875,(R (R Z7362 u16 16) u94 94),Z2875,Z2875⟩⟩,⟨⟨Z613,(R Z4348 u86 86),Z613,Z613⟩,⟨Z1506,(R (R (R Z5349 u26 26) u90 90) u124 124),Z1506,Z1506⟩,⟨(R u45 Z2309 45),Z6426,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3150 109),(R Z7478 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z958 u23 23),(R Z4612 u124 124),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1661,(R (R Z5593 u26 26) u90 90),Z1661,Z1661⟩,⟨(R u49 Z2530 49),(R (R Z6778 u16 16) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3418,(R Z7658 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1178 87),(R Z4872 u72 72),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u102 Z1981 102),Z5739,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u126 (R u102 Z2777 102) 126),Z7266,(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4032 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,(R (R (R Z5209 u26 26) u86 86) u90 90),Z1383,Z1383⟩,⟨(R u43 Z2213 43),(R Z6242 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2908 49),(R Z7385 u16 16),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R (R Z4436 u26 26) u90 90),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1573,(R Z5400 u124 124),Z1573,Z1573⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6474,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3237,(R Z7534 u94 94),Z3237,Z3237⟩⟩,⟨⟨Z993,(R Z4727 u124 124),Z993,Z993⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5613 u26 26) u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2578 49),(R Z6820 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3495,Z7683,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z156,Z3799,Z156,Z156⟩,⟨(R u87 Z1194 87),(R Z4955 u86 86),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2038,Z5770,Z2038,Z2038⟩,⟨Z2821,(R Z7312 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u43 Z525 43),Z4104,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1412,(R (R Z5242 u26 26) u90 90),Z1412,Z1412⟩,⟨(R u107 Z2236 107),(R (R Z6290 u16 16) u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3005 43),Z7415,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z776,(R (R Z4468 u26 26) u90 90),Z776,Z776⟩,⟨(R u87 Z1603 87),(R Z5449 u86 86),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R Z2483 u110 110),(R Z6586 u94 94),(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨(R u126 Z3305 126),(R Z7577 u64 64),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z1016,(R Z4783 u72 72),Z1016,Z1016⟩,⟨(R u107 Z1818 107),(R (R Z5642 u26 26) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2639,(R Z6853 u94 94),Z2639,Z2639⟩,⟨Z3546,(R Z7758 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z3842,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨Z1220,(R (R (R Z4988 u26 26) u90 90) u124 124),Z1220,Z1220⟩,⟨Z2068,Z5813,Z2068,Z2068⟩,⟨Z2847,(R Z7333 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R Z587 u16 16),Z4236,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1445,(R Z5282 u124 124),Z1445,Z1445⟩,⟨(R u43 Z2252 43),Z6336,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3074 u64 64),Z7449,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4542 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1621,(R (R Z5491 u86 86) u124 124),Z1621,Z1621⟩,⟨(R u113 Z2513 113),Z6696,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3337,Z7623,Z3337,Z3337⟩⟩,⟨⟨Z1032,(R (R Z4808 u72 72) u86 86),Z1032,Z1032⟩,⟨Z1858,Z5671,Z1858,Z1858⟩,⟨Z2670,(R Z7063 u16 16),Z2670,Z2670⟩,⟨Z3602,(R Z7784 u94 94),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3683,Z7837,(R u65 Z31 65)⟩,⟨Z1100,(R (R Z4846 u72 72) u124 124),Z1100,Z1100⟩,⟨Z1889,(R Z5714 u124 124),Z1889,Z1889⟩,⟨(R u113 Z2726 113),(R Z7193 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z363,Z3886,Z363,Z363⟩,⟨(R Z1301 u90 90),Z5041,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2176,Z6118,Z2176,Z2176⟩,⟨Z2882,(R (R Z7366 u16 16) u94 94),Z2882,Z2882⟩⟩,⟨⟨Z617,(R (R Z4357 u86 86) u124 124),Z617,Z617⟩,⟨(R Z1513 u94 94),(R Z5370 u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2319 109),Z6442,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u126 Z3189 126),(R Z7492 u94 94),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u87 Z967 87),Z4676,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1671,(R (R Z5598 u26 26) u90 90),Z1671,Z1671⟩,⟨(R u113 Z2550 113),Z6786,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3436,(R Z7666 u64 64),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1182 87),(R (R Z4891 u72 72) u124 124),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R (R u102 Z1990 102) u110 110),(R Z5744 u124 124),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2801,(R Z7297 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z463,Z4056,Z463,Z463⟩,⟨Z1388,(R Z5215 u86 86),Z1388,Z1388⟩,⟨(R u43 Z2223 43),(R (R Z6258 u16 16) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2937 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z724,(R (R Z4448 u26 26) u90 90),Z724,Z724⟩,⟨Z1579,(R (R (R Z5433 u26 26) u86 86) u90 90),Z1579,Z1579⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6482,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3246,(R (R Z7538 u64 64) u94 94),Z3246,Z3246⟩⟩,⟨⟨Z997,(R Z4739 u72 72),Z997,Z997⟩,⟨(R Z1756 u38 38),(R (R Z5619 u26 26) u90 90),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2591 49),Z6825,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3501,(R Z7701 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z161,Z3813,Z161,Z161⟩,⟨(R u87 Z1198 87),(R Z4961 u86 86),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2046,(R Z5776 u124 124),Z2046,Z2046⟩,⟨(R u87 Z2828 87),(R Z7321 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u107 Z547 107),Z4120,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1420,Z5247,Z1420,Z1420⟩,⟨(R u107 Z2240 107),Z6300,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3016 43),Z7424,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z809,Z4485,Z809,Z809⟩,⟨(R u87 Z1607 87),(R Z5454 u86 86),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2491 49),(R (R Z6597 u64 64) u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3317,(R Z7597 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z1020,(R Z4790 u72 72),Z1020,Z1020⟩,⟨Z1833,(R (R (R Z5647 u26 26) u90 90) u124 124),Z1833,Z1833⟩,⟨Z2647,Z6863,Z2647,Z2647⟩,⟨Z3553,(R Z7771 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3854,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1224 u23 23),Z4995,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u102 Z2077 102),Z5842,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2856,(R Z7337 u16 16),Z2856,Z2856⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4262 u26 26) u90 90),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5309,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2273 107),Z6354,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3078 u64 64),(R Z7456 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z904 u26 26),Z4554,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1630,(R Z5498 u86 86),Z1630,Z1630⟩,⟨(R u113 Z2517 113),(R Z6739 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3353,(R Z7643 u94 94),Z3353,Z3353⟩⟩,⟨⟨Z1036,(R (R (R Z4826 u26 26) u72 72) u90 90),Z1036,Z1036⟩,⟨Z1866,Z5687,Z1866,Z1866⟩,⟨Z2677,Z7076,Z2677,Z2677⟩,⟨Z3616,(R Z7789 u94 94),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R (R Z7795 u64 64) u94 94),(R u1 Z4 1)⟩,⟨Z1041,(R (R (R Z4832 u26 26) u72 72) u90 90),Z1041,Z1041⟩,⟨Z1877,Z5694,Z1877,Z1877⟩,⟨(R u49 Z2682 49),Z7114,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3862,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1245,Z5003,Z1245,Z1245⟩,⟨(R u102 Z2087 102),Z5859,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2867,(R Z7345 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z603,(R (R (R Z4320 u26 26) u86 86) u90 90),Z603,Z603⟩,⟨Z1467,(R (R Z5341 u26 26) u90 90),Z1467,Z1467⟩,⟨(R u45 Z2298 45),Z6404,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7464,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),Z4576,(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5505 u86 86),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2522,(R Z6764 u16 16),Z2522,Z2522⟩,⟨Z3388,(R Z7651 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1110,(R Z4858 u72 72),Z1110,Z1110⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z5722 u124 124),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R (R Z2760 u38 38) u62 62),(R Z7229 u94 94),(R (R Z2760 u38 38) u62 62),(R (R Z2760 u38 38) u62 62)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R (R (R Z3998 u26 26) u72 72) u90 90),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1360,(R Z5051 u124 124),Z1360,Z1360⟩,⟨Z2201,Z6146,Z2201,Z2201⟩,⟨Z2888,(R Z7371 u16 16),Z2888,Z2888⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4422 u26 26) u90 90),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1518,Z5383,Z1518,Z1518⟩,⟨(R u109 Z2324 109),(R Z6458 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7513 u94 94),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u87 Z980 87),Z4696,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1676,(R (R Z5604 u26 26) u90 90),Z1676,Z1676⟩,⟨(R u113 Z2555 113),(R Z6797 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3464,Z7674,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1187 87),Z4928,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2020,Z5755,Z2020,Z2020⟩,⟨(R Z2812 u23 23),(R Z7303 u16 16),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4072 u26 26) u90 90),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1395,(R Z5221 u86 86),Z1395,Z1395⟩,⟨(R u107 Z2228 107),(R Z6272 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2971 u26 26) u62 62),Z7401,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z750,(R (R Z4455 u26 26) u90 90),Z750,Z750⟩,⟨Z1591,(R (R (R Z5439 u26 26) u86 86) u90 90),Z1591,Z1591⟩,⟨(R Z2457 u16 16),(R Z6534 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3263,Z7570,Z3263,Z3263⟩⟩,⟨⟨Z1002,(R (R Z4769 u72 72) u86 86),Z1002,Z1002⟩,⟨(R Z1781 u66 66),(R (R Z5632 u26 26) u90 90),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨(R u113 Z2613 113),Z6844,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3519,(R Z7735 u94 94),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z167,Z3823,Z167,Z167⟩,⟨Z1213,(R (R Z4980 u26 26) u90 90),Z1213,Z1213⟩,⟨Z2055,Z5796,Z2055,Z2055⟩,⟨(R u87 Z2833 87),(R Z7326 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4204 u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1431,Z5259,Z1431,Z1431⟩,⟨(R u43 Z2245 43),(R Z6315 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3044 107),Z7429,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u78 Z819 78),Z4516,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u87 Z1612 87),(R Z5460 u86 86),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2506 113),(R Z6626 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3323,(R Z7603 u94 94),Z3323,Z3323⟩⟩,⟨⟨Z1025,(R Z4798 u72 72),Z1025,Z1025⟩,⟨Z1847,Z5656,Z1847,Z1847⟩,⟨Z2653,(R Z6873 u64 64),Z2653,Z2653⟩,⟨Z3575,(R Z7777 u94 94),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3639,Z7805,(R u1 Z9 1)⟩,⟨(R Z1065 u23 23),(R (R (R Z4837 u26 26) u72 72) u90 90),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1882,Z5701,Z1882,Z1882⟩,⟨(R u113 Z2712 113),(R Z7141 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z326 u23 23),Z3868,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R Z1276 u26 26),(R Z5009 u124 124),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5978,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2872,(R Z7357 u16 16),Z2872,Z2872⟩⟩,⟨⟨Z608,(R Z4328 u86 86),Z608,Z608⟩,⟨Z1473,(R (R Z5346 u26 26) u90 90),Z1473,Z1473⟩,⟨(R u45 Z2306 45),(R Z6416 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3143 109),Z7474,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),Z4604,(R (R (R Z934 u66 66) u86 86) u90 90),(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨Z1658,(R (R Z5589 u26 26) u90 90),Z1658,Z1658⟩,⟨(R u49 Z2526 49),(R Z6771 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3412,(R Z7655 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z88,Z3722,Z88,Z88⟩,⟨(R u87 Z1175 87),(R Z4863 u72 72),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u102 Z1975 102),Z5734,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u126 Z2771 126),(R Z7260 u94 94),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4010 u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1368,Z5199,Z1368,Z1368⟩,⟨(R Z2206 u110 110),Z6186,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2892,(R Z7379 u16 16),Z2892,Z2892⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4430 u26 26) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),Z5389,(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6468,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R Z3234 u64 64),(R Z7531 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z990,Z4720,Z990,Z990⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5610 u26 26) u90 90),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2574,(R Z6809 u94 94),Z2574,Z2574⟩,⟨Z3489,Z7679,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z146,Z3793,Z146,Z146⟩,⟨(R u87 Z1191 87),(R Z4949 u124 124),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2025,Z5760,Z2025,Z2025⟩,⟨Z2818,(R Z7308 u16 16),Z2818,Z2818⟩⟩,⟨⟨Z512,Z4080,Z512,Z512⟩,⟨Z1409,(R (R Z5238 u26 26) u90 90),Z1409,Z1409⟩,⟨(R u107 Z2233 107),(R Z6282 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7411,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z773,(R (R (R Z4459 u26 26) u90 90) u124 124),Z773,Z773⟩,⟨(R u87 Z1600 87),(R Z5445 u86 86),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨Z2480,(R Z6578 u94 94),Z2480,Z2480⟩,⟨Z3299,Z7574,Z3299,Z3299⟩⟩,⟨⟨Z1006,(R Z4775 u72 72),Z1006,Z1006⟩,⟨(R u43 Z1802 43),(R (R Z5637 u26 26) u90 90),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2626,(R Z6850 u94 94),Z2626,Z2626⟩,⟨Z3528,(R (R Z7740 u64 64) u94 94),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z187,Z3829,Z187,Z187⟩,⟨Z1217,(R (R Z4985 u26 26) u90 90),Z1217,Z1217⟩,⟨Z2059,Z5803,Z2059,Z2059⟩,⟨Z2843,(R Z7330 u16 16),Z2843,Z2843⟩⟩,⟨⟨Z573,Z4216,Z573,Z573⟩,⟨(R Z1435 u26 26),Z5273,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2249 43),Z6326,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3061,Z7445,Z3061,Z3061⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4536,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1616 87),(R (R Z5478 u86 86) u124 124),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2510 113),Z6664,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3328,Z7618,Z3328,Z3328⟩⟩,⟨⟨Z1029,(R (R Z4804 u72 72) u86 86),Z1029,Z1029⟩,⟨Z1852,Z5662,Z1852,Z1852⟩,⟨Z2664,(R Z7058 u16 16),Z2664,Z2664⟩,⟨Z3598,(R (R Z7781 u64 64) u94 94),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3654,Z7833,(R u65 Z25 65)⟩,⟨Z1096,(R Z4842 u72 72),Z1096,Z1096⟩,⟨Z1886,Z5708,Z1886,Z1886⟩,⟨(R u113 Z2719 113),Z7159,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3883,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1293,(R Z5026 u124 124),Z1293,Z1293⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6007,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2877,(R (R Z7363 u16 16) u94 94),Z2877,Z2877⟩⟩,⟨⟨Z614,(R Z4350 u86 86),Z614,Z614⟩,⟨Z1507,(R (R Z5351 u26 26) u90 90),Z1507,Z1507⟩,⟨(R u45 Z2310 45),Z6430,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3151 109),Z7479,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z959 u23 23),Z4618,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1668,(R (R Z5594 u26 26) u90 90),Z1668,Z1668⟩,⟨(R u49 Z2531 49),Z6779,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3432,(R (R Z7659 u64 64) u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u87 Z1179 87),(R (R Z4873 u72 72) u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u102 (R u70 Z1982 70) 102),(R Z5740 u124 124),(R u102 (R u70 Z1982 70) 102),(R u102 (R u70 Z1982 70) 102)⟩,⟨Z2787,(R Z7293 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z449 65),(R Z4036 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1384,(R Z5210 u86 86),Z1384,Z1384⟩,⟨(R u43 Z2214 43),(R Z6246 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2921 113),(R (R Z7387 u16 16) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4442 u26 26) u90 90),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1575,(R Z5405 u124 124),Z1575,Z1575⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6476,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3238,(R Z7535 u94 94),Z3238,Z3238⟩⟩,⟨⟨Z994,(R Z4728 u124 124),Z994,Z994⟩,⟨Z1731,(R (R (R Z5614 u26 26) u90 90) u124 124),Z1731,Z1731⟩,⟨(R u49 Z2579 49),Z6822,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3496,(R Z7684 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z158,Z3800,Z158,Z158⟩,⟨(R u87 Z1195 87),(R Z4957 u86 86),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2041,(R Z5771 u124 124),Z2041,Z2041⟩,⟨(R u87 Z2822 87),(R Z7315 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u43 Z531 43),Z4108,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1413,(R (R Z5243 u26 26) u90 90),Z1413,Z1413⟩,⟨(R u107 Z2237 107),(R (R Z6291 u16 16) u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3009 43),Z7417,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 Z804 78),Z4472,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1604,(R Z5450 u86 86),Z1604,Z1604⟩,⟨(R Z2484 u110 110),(R Z6587 u94 94),(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨(R u126 Z3306 126),Z7584,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z1017,(R (R (R Z4786 u26 26) u72 72) u90 90),Z1017,Z1017⟩,⟨(R u107 Z1819 107),(R (R Z5643 u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2640,(R Z6854 u94 94),Z2640,Z2640⟩,⟨Z3547,Z7759,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3843,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1221,(R (R Z4990 u26 26) u90 90),Z1221,Z1221⟩,⟨Z2069,(R Z5815 u124 124),Z2069,Z2069⟩,⟨Z2850,(R (R Z7334 u16 16) u94 94),Z2850,Z2850⟩⟩,⟨⟨(R Z588 u16 16),Z4240,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1447,(R Z5295 u124 124),Z1447,Z1447⟩,⟨(R u107 Z2269 107),(R Z6346 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3075 u64 64),(R Z7453 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4543 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1625,(R Z5494 u86 86),Z1625,Z1625⟩,⟨(R u113 Z2514 113),(R Z6700 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3339,Z7628,Z3339,Z3339⟩⟩,⟨⟨Z1033,(R (R Z4809 u72 72) u86 86),Z1033,Z1033⟩,⟨Z1859,Z5674,Z1859,Z1859⟩,⟨Z2673,(R Z7064 u16 16),Z2673,Z2673⟩,⟨Z3610,(R (R Z7786 u64 64) u94 94),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3684,(R Z7839 u64 64),(R u65 Z32 65)⟩,⟨Z1102,(R Z4848 u72 72),Z1102,Z1102⟩,⟨Z1890,Z5716,Z1890,Z1890⟩,⟨Z2734,(R Z7206 u94 94),Z2734,Z2734⟩⟩,⟨⟨Z372,(R Z3976 u72 72),Z372,Z372⟩,⟨(R Z1302 u90 90),Z5042,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2177,Z6122,Z2177,Z2177⟩,⟨Z2883,(R (R Z7367 u16 16) u94 94),Z2883,Z2883⟩⟩,⟨⟨Z618,(R (R Z4358 u86 86) u124 124),Z618,Z618⟩,⟨(R Z1514 u94 94),Z5373,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2320 109),(R Z6446 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u126 Z3195 126),Z7502,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u87 Z968 87),Z4680,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1672 u94 94),(R (R Z5599 u26 26) u90 90),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2551 113),Z6787,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3437,Z7667,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1183 87),(R Z4897 u72 72),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1996,(R Z5747 u124 124),Z1996,Z1996⟩,⟨Z2804,(R (R Z7298 u16 16) u94 94),Z2804,Z2804⟩⟩,⟨⟨Z474,Z4060,Z474,Z474⟩,⟨Z1389,(R Z5216 u86 86),Z1389,Z1389⟩,⟨(R u43 Z2224 43),(R (R Z6260 u16 16) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2942,(R Z7392 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4450 u26 26) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1582,(R (R (R Z5434 u26 26) u86 86) u90 90),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6484,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3258,Z7553,Z3258,Z3258⟩⟩,⟨⟨Z998,(R Z4742 u72 72),Z998,Z998⟩,⟨(R u102 Z1768 102),(R (R Z5620 u26 26) u90 90),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2602 113),(R Z6830 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3503,(R (R Z7704 u64 64) u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z162,Z3816,Z162,Z162⟩,⟨(R u87 Z1199 87),(R Z4962 u86 86),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2047,Z5779,Z2047,Z2047⟩,⟨(R u87 Z2829 87),(R Z7322 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u107 Z548 107),Z4192,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1421,Z5248,Z1421,Z1421⟩,⟨(R u107 Z2241 107),Z6302,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3018 43),(R Z7425 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z810,Z4487,Z810,Z810⟩,⟨Z1608,(R Z5455 u86 86),Z1608,Z1608⟩,⟨(R u49 Z2495 49),(R (R Z6598 u64 64) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3318,(R Z7598 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z1021,(R Z4792 u72 72),Z1021,Z1021⟩,⟨Z1837,(R (R Z5649 u26 26) u90 90),Z1837,Z1837⟩,⟨Z2648,Z6869,Z2648,Z2648⟩,⟨Z3555,(R Z7772 u94 94),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z300,Z3858,Z300,Z300⟩,⟨(R Z1226 u23 23),Z4996,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u102 Z2078 102),(R Z5847 u124 124),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2859,(R Z7338 u16 16),Z2859,Z2859⟩⟩,⟨⟨Z594,Z4312,Z594,Z594⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R (R Z5314 u26 26) u86 86) u90 90),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2275 107),(R Z6366 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3105,(R Z7457 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R Z905 u26 26),Z4556,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1636,(R Z5499 u86 86),Z1636,Z1636⟩,⟨(R u113 Z2518 113),Z6742,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3357,Z7646,Z3357,Z3357⟩⟩,⟨⟨Z1037,(R (R (R Z4827 u26 26) u72 72) u90 90),Z1037,Z1037⟩,⟨Z1869,Z5688,Z1869,Z1869⟩,⟨(R Z2678 u124 124),(R Z7086 u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3617,(R (R Z7790 u64 64) u94 94),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,(R (R Z7796 u64 64) u94 94),(R u1 Z5 1)⟩,⟨Z1042,(R (R (R Z4833 u26 26) u72 72) u90 90),Z1042,Z1042⟩,⟨Z1879,(R Z5695 u124 124),Z1879,Z1879⟩,⟨(R u49 Z2688 49),(R Z7138 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3863,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R Z1253 u72 72) u86 86),Z5005,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u102 Z2089 102),(R Z5861 u124 124),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2868,(R (R Z7352 u16 16) u64 64),Z2868,Z2868⟩⟩,⟨⟨Z604,(R Z4322 u86 86),Z604,Z604⟩,⟨Z1468,(R (R Z5342 u26 26) u90 90),Z1468,Z1468⟩,⟨(R u45 Z2299 45),Z6406,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7468,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z4580 u124 124),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5507 u86 86) u124 124),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R Z6766 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3392,(R Z7652 u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3718,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1113,(R Z4859 u72 72),Z1113,Z1113⟩,⟨(R u109 Z1930 109),Z5724,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u126 Z2762 126),Z7234,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z406,(R (R (R Z4000 u26 26) u72 72) u90 90),Z406,Z406⟩,⟨Z1361,(R Z5055 u124 124),Z1361,Z1361⟩,⟨(R Z2202 u110 110),Z6148,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2889,(R Z7372 u16 16),Z2889,Z2889⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4424 u26 26) u90 90),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1521,Z5385,Z1521,Z1521⟩,⟨(R u109 Z2325 109),(R Z6460 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7522 u94 94),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z982,(R Z4700 u124 124),Z982,Z982⟩,⟨(R Z1677 u94 94),(R (R (R Z5605 u26 26) u90 90) u124 124),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2556 113),Z6800,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3465,Z7675,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3769,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1188 87),(R Z4934 u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2021,Z5756,Z2021,Z2021⟩,⟨Z2815,(R Z7304 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R u78 Z492 78),Z4074,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1401,(R (R Z5235 u26 26) u90 90),Z1401,Z1401⟩,⟨(R u107 Z2229 107),(R Z6274 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z7402 u94 94),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z758,(R (R Z4456 u26 26) u90 90),Z758,Z758⟩,⟨(R Z1593 u23 23),(R (R (R (R Z5440 u26 26) u86 86) u90 90) u124 124),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6546,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u126 Z3292 126),Z7571,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z1003,(R (R (R Z4771 u26 26) u72 72) u90 90),Z1003,Z1003⟩,⟨Z1784,(R (R Z5633 u26 26) u90 90),Z1784,Z1784⟩,⟨(R u113 Z2614 113),(R Z6847 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3521,(R Z7736 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z175,Z3825,Z175,Z175⟩,⟨Z1214,(R (R Z4981 u26 26) u90 90),Z1214,Z1214⟩,⟨Z2056,Z5798,Z2056,Z2056⟩,⟨Z2834,(R Z7327 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u107 Z558 107),Z4206,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1432,Z5264,Z1432,Z1432⟩,⟨(R u43 Z2246 43),(R Z6316 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3045 107),Z7430,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z822,Z4518,Z822,Z822⟩,⟨(R u87 Z1613 87),(R (R Z5461 u86 86) u124 124),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2507 113),Z6632,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3324,(R (R Z7604 u64 64) u94 94),Z3324,Z3324⟩⟩,⟨⟨Z1026,(R (R (R (R Z4800 u26 26) u72 72) u86 86) u90 90),Z1026,Z1026⟩,⟨Z1849,Z5657,Z1849,Z1849⟩,⟨Z2654,(R Z6877 u64 64),Z2654,Z2654⟩,⟨Z3578,(R Z7778 u94 94),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R Z7807 u64 64),(R u1 Z12 1)⟩,⟨(R Z1068 u23 23),(R Z4838 u72 72),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1883,(R Z5702 u124 124),Z1883,Z1883⟩,⟨(R u113 Z2713 113),(R Z7142 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3875,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1278 u26 26),Z5011,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5994 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2873,(R Z7358 u16 16),Z2873,Z2873⟩⟩,⟨⟨Z609,(R Z4342 u86 86),Z609,Z609⟩,⟨Z1477,(R (R Z5347 u26 26) u90 90),Z1477,Z1477⟩,⟨(R u45 Z2307 45),Z6418,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 Z3145 109),Z7475,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z936,Z4608,Z936,Z936⟩,⟨Z1659,(R (R Z5591 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u49 Z2528 49),(R Z6773 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3413,(R Z7656 u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3724,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1176 87),(R Z4864 u72 72),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u102 (R u70 Z1976 70) 102),(R Z5735 u124 124),(R u102 (R u70 Z1976 70) 102),(R u102 (R u70 Z1976 70) 102)⟩,⟨(R u102 Z2772 102),(R Z7261 u94 94),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4012 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,Z5204,Z1371,Z1371⟩,⟨(R u43 Z2211 43),(R Z6234 u16 16),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2893,(R Z7383 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4432 u26 26) u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),Z5398,(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨(R u45 Z2330 45),Z6470,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3235 u64 64),(R Z7532 u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z991,(R Z4725 u124 124),Z991,Z991⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5611 u26 26) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2575,Z6812,Z2575,Z2575⟩,⟨Z3491,(R Z7681 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z148,Z3794,Z148,Z148⟩,⟨(R u87 Z1192 87),(R (R (R Z4953 u26 26) u86 86) u90 90),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2026,Z5768,Z2026,Z2026⟩,⟨Z2819,(R Z7310 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R u43 Z519 43),Z4084,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1410,(R (R Z5240 u26 26) u90 90),Z1410,Z1410⟩,⟨(R u107 Z2234 107),(R Z6284 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2999,Z7413,Z2999,Z2999⟩⟩,⟨⟨Z774,(R (R (R Z4460 u26 26) u90 90) u124 124),Z774,Z774⟩,⟨Z1601,(R Z5447 u86 86),Z1601,Z1601⟩,⟨Z2481,(R Z6580 u94 94),Z2481,Z2481⟩,⟨Z3300,Z7575,Z3300,Z3300⟩⟩,⟨⟨Z1007,(R Z4779 u72 72),Z1007,Z1007⟩,⟨Z1807,(R (R Z5639 u26 26) u90 90),Z1807,Z1807⟩,⟨Z2628,(R Z6851 u94 94),Z2628,Z2628⟩,⟨Z3530,Z7744,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z3830,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨Z1218,(R (R Z4986 u26 26) u90 90),Z1218,Z1218⟩,⟨Z2066,Z5806,Z2066,Z2066⟩,⟨Z2844,(R (R Z7331 u16 16) u64 64),Z2844,Z2844⟩⟩,⟨⟨Z579,Z4220,Z579,Z579⟩,⟨(R Z1437 u26 26),Z5276,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2250 43),Z6328,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3067,Z7447,Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4540,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1617,(R Z5480 u86 86),Z1617,Z1617⟩,⟨(R u113 Z2511 113),(R Z6670 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3333,Z7619,Z3333,Z3333⟩⟩,⟨⟨Z1030,(R (R Z4806 u72 72) u86 86),Z1030,Z1030⟩,⟨Z1853,Z5665,Z1853,Z1853⟩,⟨Z2666,(R (R Z7059 u16 16) u94 94),Z2666,Z2666⟩,⟨Z3599,(R Z7782 u94 94),Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,Z7834,(R u65 Z26 65)⟩,⟨Z1097,(R Z4843 u72 72),Z1097,Z1097⟩,⟨Z1887,Z5710,Z1887,Z1887⟩,⟨(R u113 Z2720 113),Z7164,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z359,Z3884,Z359,Z359⟩,⟨Z1296,Z5028,Z1296,Z1296⟩,⟨Z2155,Z6008,Z2155,Z2155⟩,⟨Z2879,(R (R Z7364 u16 16) u94 94),Z2879,Z2879⟩⟩,⟨⟨Z615,(R Z4352 u86 86),Z615,Z615⟩,⟨Z1509,Z5363,Z1509,Z1509⟩,⟨(R u45 Z2311 45),Z6434,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u126 Z3185 126),Z7483,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z960,Z4620,Z960,Z960⟩,⟨Z1669,(R (R (R Z5595 u26 26) u90 90) u124 124),Z1669,Z1669⟩,⟨(R u49 Z2532 49),Z6781,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3433,Z7661,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1180 87),(R Z4885 u72 72),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u102 (R u70 Z1985 70) 102),Z5742,(R u102 (R u70 Z1985 70) 102),(R u102 (R u70 Z1985 70) 102)⟩,⟨Z2789,(R Z7294 u16 16),Z2789,Z2789⟩⟩,⟨⟨Z455,(R (R Z4040 u72 72) u124 124),Z455,Z455⟩,⟨Z1385,(R Z5211 u86 86),Z1385,Z1385⟩,⟨(R u43 Z2221 43),(R Z6248 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2928 113),(R Z7388 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R (R Z4444 u26 26) u90 90),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1576,(R (R (R Z5431 u26 26) u86 86) u90 90),Z1576,Z1576⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6478,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3239,(R Z7536 u94 94),Z3239,Z3239⟩⟩,⟨⟨Z995,(R (R Z4736 u72 72) u86 86),Z995,Z995⟩,⟨(R Z1754 u38 38),(R (R Z5616 u26 26) u90 90),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u49 Z2588 49),Z6823,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3498,(R Z7687 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z159,Z3810,Z159,Z159⟩,⟨(R u87 Z1196 87),(R Z4959 u86 86),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2043,Z5773,Z2043,Z2043⟩,⟨(R u87 Z2823 87),(R Z7316 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4112 u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1418,(R (R (R Z5244 u26 26) u90 90) u124 124),Z1418,Z1418⟩,⟨(R u107 Z2238 107),(R (R Z6292 u16 16) u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3011 43),Z7419,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u78 Z806 78),Z4476,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1605,(R (R Z5451 u86 86) u124 124),Z1605,Z1605⟩,⟨(R Z2485 u110 110),(R Z6588 u94 94),(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3310,(R Z7588 u94 94),Z3310,Z3310⟩⟩,⟨⟨Z1018,(R Z4787 u72 72),Z1018,Z1018⟩,⟨(R u107 Z1827 107),(R (R (R Z5644 u26 26) u90 90) u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2645,(R (R Z6855 u64 64) u94 94),Z2645,Z2645⟩,⟨Z3550,(R Z7762 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z3847,(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨(R Z1222 u23 23),Z4991,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R Z2072 u38 38),Z5839,(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨Z2852,(R Z7335 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z589,(R Z4244 u124 124),Z589,Z589⟩,⟨Z1456,(R Z5304 u124 124),Z1456,Z1456⟩,⟨(R u107 Z2270 107),(R Z6348 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3076,(R Z7454 u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4544 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1626,(R Z5495 u86 86),Z1626,Z1626⟩,⟨(R u113 Z2515 113),(R Z6708 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3351,(R Z7629 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z1034,(R (R (R Z4810 u72 72) u86 86) u124 124),Z1034,Z1034⟩,⟨Z1862,(R Z5677 u124 124),Z1862,Z1862⟩,⟨(R Z2675 u124 124),(R Z7066 u16 16),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3613,(R Z7787 u94 94),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3688,Z7843,(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1104,(R Z4849 u72 72),Z1104,Z1104⟩,⟨(R u45 Z1904 45),Z5718,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2756 u62 62),Z7215,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),(R Z3984 u72 72),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨(R Z1304 u90 90),(R Z5044 u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2178,Z6124,Z2178,Z2178⟩,⟨Z2884,(R (R Z7368 u16 16) u94 94),Z2884,Z2884⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4359 u86 86) u124 124),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1515 u94 94),Z5377,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2321 109),(R Z6448 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R Z7503 u94 94),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R u87 Z969 87),(R Z4682 u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z1673 u94 94),(R (R Z5601 u26 26) u90 90),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2552 113),Z6788,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3439,Z7668,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1184 87),(R Z4900 u72 72),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2006,Z5749,Z2006,Z2006⟩,⟨(R Z2809 u23 23),(R Z7299 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4062 u86 86),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1390,(R Z5217 u86 86),Z1390,Z1390⟩,⟨(R u43 Z2225 43),(R Z6262 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2946,(R (R Z7394 u16 16) u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4452 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1584,(R (R (R Z5436 u26 26) u86 86) u90 90),Z1584,Z1584⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6486,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3260,Z7557,Z3260,Z3260⟩⟩,⟨⟨Z999,(R (R Z4748 u72 72) u124 124),Z999,Z999⟩,⟨(R u102 Z1769 102),(R (R Z5621 u26 26) u90 90),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2603 113),Z6833,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3505,Z7708,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z164,Z3817,Z164,Z164⟩,⟨(R u87 Z1200 87),(R (R Z4963 u86 86) u124 124),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2048,(R Z5783 u124 124),Z2048,Z2048⟩,⟨Z2830,(R (R Z7323 u16 16) u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u107 Z551 107),(R Z4194 u86 86),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1422,(R Z5255 u124 124),Z1422,Z1422⟩,⟨Z2242,Z6304,Z2242,Z2242⟩,⟨(R u107 Z3037 107),Z7426,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z813,Z4496,Z813,Z813⟩,⟨(R u87 Z1609 87),(R Z5457 u86 86),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u49 Z2496 49),(R (R Z6599 u64 64) u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3319,(R Z7599 u94 94),Z3319,Z3319⟩⟩,⟨⟨Z1022,(R Z4794 u72 72),Z1022,Z1022⟩,⟨Z1840,(R (R (R Z5651 u26 26) u90 90) u124 124),Z1840,Z1840⟩,⟨Z2650,Z6870,Z2650,Z2650⟩,⟨Z3557,(R Z7773 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z302,Z3859,Z302,Z302⟩,⟨(R u87 Z1232 87),Z4998,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2081,(R Z5851 u124 124),Z2081,Z2081⟩,⟨(R Z2864 u64 64),(R Z7339 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z596,(R (R (R Z4317 u26 26) u86 86) u90 90),Z596,Z596⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5317 u86 86),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2277 107),(R Z6368 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u45 Z3117 45),(R Z7458 u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z906,Z4566,Z906,Z906⟩,⟨(R Z1647 u64 64),(R (R Z5500 u86 86) u124 124),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2519 113),(R Z6747 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3359,Z7647,Z3359,Z3359⟩⟩,⟨⟨Z1038,(R (R (R Z4828 u26 26) u72 72) u90 90),Z1038,Z1038⟩,⟨Z1870,Z5689,Z1870,Z1870⟩,⟨(R Z2679 u124 124),Z7108,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3618,(R Z7791 u94 94),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3635,Z7803,(R u1 Z7 1)⟩,⟨(R Z1063 u23 23),(R (R (R Z4834 u26 26) u72 72) u90 90),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1880,Z5697,Z1880,Z1880⟩,⟨(R u49 Z2694 49),(R Z7139 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z324 u23 23),Z3864,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1254,Z5006,Z1254,Z1254⟩,⟨Z2092,(R Z5867 u124 124),Z2092,Z2092⟩,⟨Z2870,(R (R Z7353 u16 16) u94 94),Z2870,Z2870⟩⟩,⟨⟨Z605,(R Z4324 u86 86),Z605,Z605⟩,⟨Z1471,(R (R Z5343 u26 26) u90 90),Z1471,Z1471⟩,⟨(R u45 Z2300 45),Z6410,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7469,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),Z4588,(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z1656,(R (R Z5587 u26 26) u90 90),Z1656,Z1656⟩,⟨(R u49 Z2524 49),(R Z6767 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3395,(R Z7653 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1116 u6 6),(R Z4861 u72 72),(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨(R u102 Z1972 102),Z5732,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u102 Z2763 102),(R Z7258 u94 94),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4004 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1362,(R (R Z5195 u26 26) u90 90),Z1362,Z1362⟩,⟨(R Z2203 u110 110),Z6160,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2890,(R Z7373 u16 16),Z2890,Z2890⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4426 u26 26) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5386,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2326 109),Z6464,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3211,Z7526,Z3211,Z3211⟩⟩,⟨⟨Z986,Z4708,Z986,Z986⟩,⟨Z1678,(R (R Z5607 u26 26) u90 90),Z1678,Z1678⟩,⟨(R u113 Z2557 113),Z6801,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3467,(R Z7677 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z139,Z3773,Z139,Z139⟩,⟨(R u87 Z1189 87),(R (R Z4939 u26 26) u90 90),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2022,Z5757,Z2022,Z2022⟩,⟨Z2816,(R (R Z7306 u16 16) u64 64),Z2816,Z2816⟩⟩,⟨⟨(R u78 Z498 78),Z4076,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1407,(R (R Z5236 u26 26) u90 90),Z1407,Z1407⟩,⟨(R u107 Z2230 107),(R Z6278 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z2978 126),Z7405,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z767,(R (R (R Z4457 u26 26) u90 90) u124 124),Z767,Z767⟩,⟨(R Z1594 u23 23),(R (R (R Z5442 u26 26) u86 86) u90 90),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6572 u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u126 Z3293 126),Z7572,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z1004,(R Z4773 u72 72),Z1004,Z1004⟩,⟨(R u43 Z1789 43),(R (R Z5634 u26 26) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2616 113),(R Z6848 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3522,(R Z7737 u94 94),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z176,Z3826,Z176,Z176⟩,⟨Z1215,(R (R Z4982 u26 26) u90 90),Z1215,Z1215⟩,⟨Z2057,(R Z5799 u124 124),Z2057,Z2057⟩,⟨Z2840,(R Z7328 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z559,Z4208,Z559,Z559⟩,⟨Z1433,Z5267,Z1433,Z1433⟩,⟨(R u43 Z2247 43),Z6320,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3047 u124 124),(R Z7433 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z828 u72 72),Z4520,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1614,(R Z5463 u86 86),Z1614,Z1614⟩,⟨(R u113 Z2508 113),Z6648,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3325,Z7608,Z3325,Z3325⟩⟩,⟨⟨Z1027,(R (R Z4801 u72 72) u86 86),Z1027,Z1027⟩,⟨Z1850,Z5659,Z1850,Z1850⟩,⟨Z2660,(R Z7053 u16 16),Z2660,Z2660⟩,⟨Z3582,(R Z7779 u94 94),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3644,(R Z7811 u64 64),(R u1 Z16 1)⟩,⟨(R u87 Z1083 87),(R Z4839 u72 72),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1884,Z5704,Z1884,Z1884⟩,⟨(R u113 Z2714 113),(R (R Z7144 u64 64) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3880,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1279 u26 26),Z5024,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5996 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2874,(R (R Z7361 u16 16) u64 64),Z2874,Z2874⟩⟩,⟨⟨Z612,(R Z4346 u86 86),Z612,Z612⟩,⟨Z1503,(R (R Z5348 u26 26) u90 90),Z1503,Z1503⟩,⟨(R u45 Z2308 45),Z6422,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 Z3147 109),Z7476,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z957 u23 23),(R Z4610 u124 124),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1660,(R (R Z5592 u26 26) u90 90),Z1660,Z1660⟩,⟨(R u49 Z2529 49),(R Z6775 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3417,(R Z7657 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1177 87),(R Z4867 u72 72),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u102 (R u70 Z1979 70) 102),Z5737,(R u102 (R u70 Z1979 70) 102),(R u102 (R u70 Z1979 70) 102)⟩,⟨(R u126 (R u102 Z2774 102) 126),(R (R Z7264 u64 64) u94 94),(R u126 (R u102 Z2774 102) 126),(R u126 (R u102 Z2774 102) 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4016 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1377,(R Z5205 u124 124),Z1377,Z1377⟩,⟨(R u43 Z2212 43),(R Z6236 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u49 Z2902 49),(R Z7384 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4434 u26 26) u90 90),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1572,Z5399,Z1572,Z1572⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6472,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3236 u64 64),(R Z7533 u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z992,(R Z4726 u124 124),Z992,Z992⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5612 u26 26) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2576 49),Z6819,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3493,Z7682,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z152,Z3795,Z152,Z152⟩,⟨(R u87 Z1193 87),(R Z4954 u86 86),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2029,Z5769,Z2029,Z2029⟩,⟨(R u87 Z2820 87),(R (R Z7311 u16 16) u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u43 Z522 43),Z4088,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1411,(R (R Z5241 u26 26) u90 90),Z1411,Z1411⟩,⟨(R u107 Z2235 107),(R (R Z6289 u16 16) u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3002 43),(R Z7414 u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z775,(R (R Z4466 u26 26) u90 90),Z775,Z775⟩,⟨Z1602,(R Z5448 u86 86),Z1602,Z1602⟩,⟨(R Z2482 u110 110),(R Z6585 u94 94),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨(R u126 Z3304 126),Z7576,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z1008,(R Z4780 u72 72),Z1008,Z1008⟩,⟨(R u107 Z1815 107),(R (R (R Z5640 u26 26) u90 90) u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2633,(R Z6852 u94 94),Z2633,Z2633⟩,⟨Z3545,Z7755,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z3832,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨Z1219,(R (R Z4987 u26 26) u90 90),Z1219,Z1219⟩,⟨Z2067,(R Z5811 u124 124),Z2067,Z2067⟩,⟨Z2846,(R Z7332 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R Z586 u16 16),Z4232,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1444,Z5281,Z1444,Z1444⟩,⟨(R u43 Z2251 43),Z6334,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3073 u64 64),Z7448,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4541 u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u87 Z1618 87),(R Z5490 u86 86),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2512 113),(R Z6672 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3335,(R Z7622 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z1031,(R (R Z4807 u72 72) u86 86),Z1031,Z1031⟩,⟨Z1856,(R Z5669 u124 124),Z1856,Z1856⟩,⟨Z2667,(R Z7062 u16 16),Z2667,Z2667⟩,⟨Z3601,(R Z7783 u94 94),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R Z7836 u64 64),(R u65 Z27 65)⟩,⟨Z1099,(R Z4845 u72 72),Z1099,Z1099⟩,⟨Z1888,Z5713,Z1888,Z1888⟩,⟨(R u113 Z2725 113),(R Z7166 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z360,Z3885,Z360,Z360⟩,⟨Z1299,(R Z5039 u124 124),Z1299,Z1299⟩,⟨Z2175,(R Z6108 u16 16),Z2175,Z2175⟩,⟨Z2881,(R (R Z7365 u16 16) u94 94),Z2881,Z2881⟩⟩,⟨⟨Z616,(R Z4354 u86 86),Z616,Z616⟩,⟨Z1510,Z5367,Z1510,Z1510⟩,⟨(R u45 Z2312 45),Z6438,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u126 Z3186 126),(R Z7485 u64 64),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R Z962 u23 23),Z4656,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1670,(R (R Z5597 u26 26) u90 90),Z1670,Z1670⟩,⟨(R u113 Z2549 113),(R Z6784 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3434,Z7663,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1181 87),(R (R Z4886 u72 72) u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u102 (R u70 Z1988 70) 102),Z5743,(R u102 (R u70 Z1988 70) 102),(R u102 (R u70 Z1988 70) 102)⟩,⟨Z2795,(R Z7295 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z459,(R Z4048 u72 72),Z459,Z459⟩,⟨Z1387,(R Z5213 u86 86),Z1387,Z1387⟩,⟨(R u43 Z2222 43),(R Z6254 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2934 113),(R Z7389 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R (R Z4446 u26 26) u90 90),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1578,(R (R (R Z5432 u26 26) u86 86) u90 90),Z1578,Z1578⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6480,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3242,(R Z7537 u94 94),Z3242,Z3242⟩⟩,⟨⟨Z996,(R (R (R Z4738 u26 26) u72 72) u90 90),Z996,Z996⟩,⟨Z1755,(R (R Z5618 u26 26) u90 90),Z1755,Z1755⟩,⟨(R u49 Z2590 49),Z6824,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3500,(R Z7698 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z160,Z3811,Z160,Z160⟩,⟨(R u87 Z1197 87),(R Z4960 u86 86),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2044,Z5775,Z2044,Z2044⟩,⟨Z2827,(R Z7320 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u107 Z545 107),Z4118,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1419,(R (R Z5246 u26 26) u90 90),Z1419,Z1419⟩,⟨(R u107 Z2239 107),Z6298,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3015 43),(R Z7422 u64 64),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u78 Z807 78),Z4480,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u87 Z1606 87),(R Z5453 u86 86),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2490 49),(R Z6590 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3315 u124 124),Z7593,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z1019,(R Z4789 u72 72),Z1019,Z1019⟩,⟨(R u107 Z1828 107),(R (R Z5646 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2646,Z6857,Z2646,Z2646⟩,⟨Z3551,(R Z7769 u94 94),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3848,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1223 u23 23),Z4993,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u102 Z2076 102),(R Z5840 u124 124),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2853,(R Z7336 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R Z590 u16 16),Z4252,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1460 u90 90),(R Z5307 u124 124),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2272 107),Z6350,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3077 u64 64),(R Z7455 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4552,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1627,(R (R Z5496 u86 86) u124 124),Z1627,Z1627⟩,⟨(R u113 Z2516 113),Z6735,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3352,(R Z7634 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z1035,(R (R Z4812 u72 72) u86 86),Z1035,Z1035⟩,⟨Z1863,Z5679,Z1863,Z1863⟩,⟨(R Z2676 u124 124),(R Z7073 u94 94),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3614,(R Z7788 u94 94),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3694,(R Z7847 u64 64),(R u1 Z37 1)⟩,⟨Z1106,(R Z4850 u72 72),Z1106,Z1106⟩,⟨(R u45 Z1905 45),Z5720,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2757 u38 38),(R Z7218 u94 94),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R (R Z3990 u72 72) u86 86),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R Z1305 u90 90),Z5046,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2179,Z6130,Z2179,Z2179⟩,⟨Z2885,(R (R (R Z7369 u16 16) u64 64) u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4360 u86 86) u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1516 u94 94),Z5378,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2322 109),Z6454,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),Z7507,(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨Z970,(R Z4684 u124 124),Z970,Z970⟩,⟨(R Z1674 u94 94),(R (R Z5602 u26 26) u90 90),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2553 113),Z6789,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3460,Z7669,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1185 87),(R Z4922 u86 86),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2017,(R Z5751 u124 124),Z2017,Z2017⟩,⟨(R Z2810 u23 23),(R Z7301 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4064 u86 86),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1391,(R Z5218 u86 86),Z1391,Z1391⟩,⟨(R u107 Z2226 107),(R Z6266 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2949,(R (R Z7397 u16 16) u64 64),Z2949,Z2949⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4453 u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1585,(R (R (R Z5437 u26 26) u86 86) u90 90),Z1585,Z1585⟩,⟨Z2435,(R Z6490 u64 64),Z2435,Z2435⟩,⟨Z3261,Z7568,Z3261,Z3261⟩⟩,⟨⟨Z1000,(R Z4750 u72 72),Z1000,Z1000⟩,⟨Z1771,(R (R (R Z5622 u26 26) u90 90) u124 124),Z1771,Z1771⟩,⟨(R u113 Z2604 113),(R Z6839 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3506,(R Z7733 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z165,Z3818,Z165,Z165⟩,⟨Z1201,(R Z4965 u86 86),Z1201,Z1201⟩,⟨Z2049,Z5785,Z2049,Z2049⟩,⟨(R u87 Z2831 87),(R Z7324 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4196 u86 86),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1423,Z5257,Z1423,Z1423⟩,⟨(R u43 Z2243 43),(R Z6313 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3041 107),Z7427,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 Z815 78),(R Z4504 u124 124),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1610,(R Z5458 u86 86),Z1610,Z1610⟩,⟨(R u49 Z2499 49),(R (R Z6600 u64 64) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3320,(R Z7600 u94 94),Z3320,Z3320⟩⟩,⟨⟨Z1023,(R Z4795 u72 72),Z1023,Z1023⟩,⟨Z1841,Z5653,Z1841,Z1841⟩,⟨Z2651,Z6871,Z2651,Z2651⟩,⟨Z3559,(R (R Z7775 u64 64) u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z305,Z3860,Z305,Z305⟩,⟨(R u87 Z1234 87),(R Z4999 u124 124),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2083,(R Z5854 u124 124),Z2083,Z2083⟩,⟨(R Z2865 u64 64),(R (R Z7342 u16 16) u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z599,(R (R (R Z4318 u26 26) u86 86) u90 90),Z599,Z599⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z5324 u86 86) u124 124),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R Z2294 u124 124),Z6380,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u45 Z3119 45),(R (R Z7460 u64 64) u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z907 u26 26),Z4568,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5502 u86 86),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2520 113),(R Z6755 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3382,Z7648,Z3382,Z3382⟩⟩,⟨⟨Z1039,(R (R (R Z4829 u26 26) u72 72) u90 90),Z1039,Z1039⟩,⟨Z1873,(R Z5690 u124 124),Z1873,Z1873⟩,⟨(R Z2680 u124 124),(R Z7109 u94 94),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3619,(R Z7792 u94 94),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32411 ok32411)
