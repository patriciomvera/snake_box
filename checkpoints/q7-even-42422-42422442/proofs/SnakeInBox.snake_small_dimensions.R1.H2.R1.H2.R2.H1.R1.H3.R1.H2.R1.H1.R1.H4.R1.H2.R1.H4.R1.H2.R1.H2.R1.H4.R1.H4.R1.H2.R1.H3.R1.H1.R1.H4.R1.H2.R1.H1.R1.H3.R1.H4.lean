import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s26407 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473761) (lf 57349) (lf 57349)) (node (lf 7046766601) (lf 7379562404179991855128) (lf 7046766601) (lf 7046766601)) (node (lf 8486430125394151096454) (lf 950362886877184042) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 8707709969688055742500) (lf 15638257863) (lf 15638257863))) (node (node (lf 110512261177481) (lf 954870333587488792) (lf 110512261177481) (lf 110512261177481)) (node (lf 1071953479747289230) (lf 954849990474891294) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100949364644900102929465414) (lf 1153002877594271752) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503584177088541573198) (lf 1153029268155433002) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 14027202705) (lf 1144030866671910996) (lf 14027202705) (lf 14027202705)) (node (lf 450601) (lf 8855446063959214129210) (lf 450601) (lf 450601)) (node (lf 729111) (lf 9002749775282748817420) (lf 729111) (lf 729111)) (node (lf 8121131093) (lf 9003074060844199149628) (lf 8121131093) (lf 8121131093))) (node (node (lf 10551960982613777367054) (lf 927847086018904128) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216672799) (lf 1144037459111149664) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305045) (lf 9002749779680795328532) (lf 15101305045) (lf 15101305045)) (lf 3195139))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 1044931881915941000) (lf 8265069170114444247064) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 114912455598217) (lf 140751649767472) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404841) (lf 9003074047650059616292) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476787339) (lf 107212987891742) (lf 11476787339) (lf 11476787339)) (node (lf 132503030800529) (lf 7379562412976084877352) (lf 132503030800529) (lf 132503030800529)) (node (lf 62127843434569) (lf 8560054936911655288840) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946257) (lf 8560136023695180660784) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 954846693886673028) (lf 819738704729260056) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8120705049) (lf 918839885421969472) (lf 8120705049) (lf 8120705049)) (node (lf 1630359) (lf 6936768482219049484300) (lf 1630359) (lf 1630359)) (node (lf 17114783975) (lf 8781713142954398154832) (lf 17114783975) (lf 17114783975))) (node (node (lf 303139) (lf 112159850692684) (lf 303139) (lf 303139)) (node (lf 140200551833759) (lf 950349690724188172) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457348688) (lf 6936777493816350752788) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408159))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 7315218445) (lf 6715371534432717832222) (lf 7315218445) (lf 7315218445)) (node (lf 15772278987) (lf 1062972120223285308) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 1153029267886997542) (lf 16040960235) (lf 16040960235))) (node (node (lf 1216014781350232070) (lf 102265521143866) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 4094058533) (lf 1008898683561574440) (lf 4094058533) (lf 4094058533)) (node (lf 123709085556937) (lf 9002857859474782650376) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419363505) (lf 8707908134668730171440) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10268876937) (lf 918821195066474526) (lf 10268876937) (lf 10268876937)) (node (lf 105015911276715) (lf 1144019866925072448) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272265) (lf 7674692288364302270476) (lf 15101272265) (lf 15101272265)) (lf 68727329366077)) (node (node (lf 10847144912192706764834) (lf 6198817661073102192664) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 17248559281) (lf 140752454778892) (lf 17248559281) (lf 17248559281)) (node (lf 1990891) (lf 6494001601647080685604) (lf 1990891) (lf 1990891)) (lf 3506491))) (node (node (node (lf 11208417415) (lf 109964250185800) (lf 11208417415) (lf 11208417415)) (node (lf 11879637135) (lf 7379562407478526738462) (lf 11879637135) (lf 11879637135)) (node (lf 114912724033677) (lf 140753864745076) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057873101) (lf 1153018273038991402) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 97316511015053) (lf 109964250021960) (lf 97316511015053) (lf 97316511015053)) (node (lf 1499191) (lf 8855446061760190873654) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 6567707499954620760076) (lf 1745107) (lf 1745107)) (node (lf 9445818464106941382832) (lf 8707718990081450033212) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12684845205) (lf 92368641392680) (lf 12684845205) (lf 12684845205)) (node (lf 8389107771) (lf 1008918474770874444) (lf 8389107771) (lf 8389107771)) (node (lf 2056415) (lf 1153055654421626892) (lf 2056415) (lf 2056415)) (lf 141304358887615)) (node (node (lf 57727112241189) (lf 8855193843688383250456) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111478853765) (lf 950362886474530852) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 6936768495413189017636) (lf 15906709733) (lf 15906709733)) (lf 3391821)))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 1106053) (lf 1106053)) (node (lf 97318121824393) (lf 864774699392434200) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729796874309) (lf 1062965521945559082) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 8707718976887310499876) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379454313395251101828) (lf 89620399226904) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1450033) (lf 1008893186271871006) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 7231862342004387381256) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194347) (lf 9003074050948594499626) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013707411) (lf 123156242071648) (lf 12013707411) (lf 12013707411)) (node (lf 8120705079) (lf 1080966173204283450) (lf 8120705079) (lf 8120705079)) (node (lf 974871) (lf 6494019602851450667020) (lf 974871) (lf 974871)) (node (lf 16443654356) (lf 1153035866567475262) (lf 16443654356) (lf 16443654356))) (node (node (lf 1302681) (lf 105562780926016) (lf 1302681) (lf 1302681)) (node (lf 140200686117051) (lf 950340894362599432) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810637) (lf 6567806583544469602324) (lf 1810637) (lf 1810637)) (lf 3211529))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 15772115115) (lf 954846691940007960) (lf 15772115115) (lf 15772115115)) (node (lf 128107132035209) (lf 1044951123972915250) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108474212521) (lf 6936741474914936373286) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1155085) (lf 107213658980392) (lf 1155085) (lf 1155085)) (node (lf 102816619585683) (lf 864783495753891880) (lf 102816619585683) (lf 102816619585683)) (node (lf 62128917192781) (lf 6936768480020026228744) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 1153024870511509552) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268893331) (lf 918817896531591192) (lf 10268893331) (lf 10268893331)) (node (lf 34638710399019) (lf 8855392024062220468288) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288981) (lf 8560081960708442816524) (lf 6510288981) (lf 6510288981)) (node (lf 13872496543863466164312) (lf 8781713156148537688168) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1368227) (lf 113259362320462) (lf 1368227) (lf 1368227)) (node (lf 4362592317) (lf 1004396184787566604) (lf 4362592317) (lf 4362592317)) (node (lf 843877) (lf 7010609506107596963860) (lf 843877) (lf 843877)) (lf 3211559))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (node (lf 4094042125) (lf 7600815249972386922526) (lf 4094042125) (lf 4094042125)) (node (lf 44535388921925) (lf 140750105600060) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846282987) (lf 9003074048749571244070) (lf 16846282987) (lf 16846282987))) (node (node (lf 9731956871) (lf 954870336271843392) (lf 9731956871) (lf 9731956871)) (node (lf 7852154917) (lf 8264979114614571089974) (lf 7852154917) (lf 7852154917)) (node (lf 132505178579089) (lf 8707800026287440527368) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856689) (lf 9003074054247129382960) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3959676955) (lf 1080950781652107294) (lf 3959676955) (lf 3959676955)) (node (lf 138001260109995) (lf 918844283200045128) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007709) (lf 9002857861673805905932) (lf 1007709) (lf 1007709)) (lf 14020088513050138345532)) (node (node (lf 12282306727) (lf 7526983234382605828120) (lf 12282306727) (lf 12282306727)) (node (lf 1614019) (lf 950362885400789012) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 6494019616045590200356) (lf 1990819) (lf 1990819)) (lf 3408193))) (node (node (node (lf 40134926082057) (lf 131954482741360) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040468623) (lf 864777998195752990) (lf 16040468623) (lf 16040468623)) (node (lf 130306960629957) (lf 6493884492663606050824) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994218402152652) (lf 1153019372550635562) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 114908697059465) (lf 1080976073842098252) (lf 114908697059465) (lf 114908697059465)) (node (lf 7986470967) (lf 7379562422871689527354) (lf 7986470967) (lf 7986470967)) (node (lf 1744981) (lf 8707529812508821061644) (lf 1744981) (lf 1744981)) (node (lf 111830139851395719213236274) (lf 8560172059089269456956) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1548429) (lf 918834389206007862) (lf 1548429) (lf 1548429)) (node (lf 1024061) (lf 112158508515404) (lf 1024061) (lf 1024061)) (node (lf 1728667) (lf 7231970431693979353102) (lf 1728667) (lf 1728667)) (lf 9445881521099197104318)) (node (node (lf 2751782921) (lf 6863008534118911098904) (lf 2751782921) (lf 2751782921)) (node (lf 8412634141899923931268) (lf 1062972118612672548) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 8560081973902582349860) (lf 16443613413) (lf 16443613413)) (lf 3391829)))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 1138823) (lf 1138823)) (node (lf 128104984289445) (lf 7822320290746845429784) (lf 128104984289445) (lf 128104984289445)) (node (lf 57730333745161) (lf 140752455024682) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500509225) (lf 1153029267752779812) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1138699) (lf 864780749256523806) (lf 1138699) (lf 1138699)) (node (lf 62126769446953) (lf 9372026940224896368670) (lf 62126769446953) (lf 62126769446953)) (node (lf 8781650092566125297806) (lf 1153011673687425032) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114734831) (lf 7231925414389403238448) (lf 17114734831) (lf 17114734831))) (node (node (lf 1220629) (lf 10939760760) (lf 1220629) (lf 1220629)) (node (lf 532521) (lf 8265042170506912530496) (lf 532521) (lf 532521)) (node (lf 1777863) (lf 7231889365801174908940) (lf 1777863) (lf 1777863)) (node (lf 2023543) (lf 1153035866970128452) (lf 2023543) (lf 2023543))) (node (node (lf 12953313425) (lf 927851484065415240) (lf 12953313425) (lf 12953313425)) (node (lf 12819325111) (lf 1004399483054063624) (lf 12819325111) (lf 12819325111)) (node (lf 778271) (lf 1153014973027663892) (lf 778271) (lf 778271)) (lf 3178765))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 4094042155) (lf 1008889887736987672) (lf 4094042155) (lf 4094042155)) (node (lf 8560262138234951729288) (lf 140752455090226) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8855486620552901755048) (lf 9002803832771928522790) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9731940485) (lf 954870335600754742) (lf 9731940485) (lf 9731940485)) (node (lf 1089973376620322978) (lf 900812292504485928) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 132505178595533) (lf 8707655911099364409352) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129454063665) (lf 8560172052492199690288) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671546503) (lf 83572548370456) (lf 10671546503) (lf 10671546503)) (node (lf 94905178124558541550600218) (lf 8855446067257749012544) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120967257) (lf 6936777489418304241676) (lf 8120967257) (lf 8120967257)) (node (lf 8523833459) (lf 1153055660595642472) (lf 8523833459) (lf 8523833459))) (node (node (lf 335909) (lf 123154966970464) (lf 335909) (lf 335909)) (node (lf 12953575613) (lf 846753701330124812) (lf 12953575613) (lf 12953575613)) (node (lf 1925349) (lf 1153024868632461332) (lf 1925349) (lf 1925349)) (lf 3326247))) (node (node (node (lf 2617319431) (lf 86871082557470) (lf 2617319431) (lf 2617319431)) (node (lf 7315365925) (lf 8264961087021922041886) (lf 7315365925) (lf 7315365925)) (node (lf 59928551661581) (lf 140751649931332) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 6936768498711723900970) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671480971) (lf 105564055994432) (lf 10671480971) (lf 10671480971)) (node (lf 958525) (lf 864791192066850870) (lf 958525) (lf 958525)) (node (lf 8855446076609906966728) (lf 1153049057083326472) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 141303419314385) (lf 8707709977384637136946) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1532059) (lf 819747500822282280) (lf 1532059) (lf 1532059)) (node (lf 9224227824150619963546) (lf 8855392028460266979400) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 614427) (lf 1153029266142167052) (lf 614427) (lf 614427)) (lf 14093884496544902529118)) (node (node (lf 12282290311) (lf 8855148807692109463576) (lf 12282290311) (lf 12282290311)) (node (lf 46734412161093) (lf 140751649538068) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 7231889378995314442276) (lf 7315726437) (lf 7315726437)) (lf 3178821))) (node (node (node (lf 79791760605869319544422404) (lf 139651064135806) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12819193999) (lf 8265060166213724373022) (lf 12819193999) (lf 12819193999)) (node (lf 8707854109071898132676) (lf 8707493781512778776584) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 8560136020396645777450) (lf 1957999) (lf 1957999))) (node (node (lf 97316510998665) (lf 1008919579315667022) (lf 97316510998665) (lf 97316510998665)) (node (lf 135802505322663) (lf 8855301948771138011194) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206549) (lf 6493992581253686394892) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880243) (lf 8560226102284798001212) (lf 16577880243) (lf 16577880243))) (node (node (lf 14832607381) (lf 864793392700719162) (lf 14832607381) (lf 14832607381)) (node (lf 35738356244535) (lf 1008922873085821012) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956932425629850) (lf 1153049057485979662) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304358904001)) (node (node (lf 26940786647049) (lf 8264961083723387158552) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302198343) (lf 950352991003951142) (lf 5302198343) (lf 5302198343)) (node (lf 16443547813) (lf 6936777502612443775012) (lf 16443547813) (lf 16443547813)) (lf 3408215)))) (node (node (node (node (lf 1335435) (lf 3195245) (lf 1335435) (lf 1335435)) (node (lf 1044931881915957412) (lf 8855355973274968883224) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 110514274869385) (lf 950373882396278832) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751456828358694338600) (lf 1153035864822644772) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9597722763) (lf 954870333990141982) (lf 9597722763) (lf 9597722763)) (node (lf 16174686377) (lf 7600878305864728363048) (lf 16174686377) (lf 16174686377)) (node (lf 44535523156041) (lf 6494019600652427411464) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718415) (lf 1153019372953288752) (lf 17114718415) (lf 17114718415))) (node (node (lf 14295408787) (lf 139648916504700) (lf 14295408787) (lf 14295408787)) (node (lf 991273) (lf 7822338327135587500096) (lf 991273) (lf 991273)) (node (lf 2023635) (lf 8781415867995595816972) (lf 2023635) (lf 2023635)) (node (lf 8523800679) (lf 8707908152260916215888) (lf 8523800679) (lf 8523800679))) (node (node (lf 1581201) (lf 109960827437128) (lf 1581201) (lf 1581201)) (node (lf 17114325179) (lf 1062965519663857672) (lf 17114325179) (lf 17114325179)) (node (lf 1826975) (lf 8560081965106489327636) (lf 1826975) (lf 1826975)) (lf 3293455))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (node (lf 2885984269) (lf 9372026936926361485336) (lf 2885984269) (lf 2885984269)) (node (lf 5302231115) (lf 1044951124644003900) (lf 5302231115) (lf 5302231115)) (node (lf 1925227) (lf 8560136018197622521894) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 954870335869190202) (lf 1171471) (lf 1171471)) (node (lf 499763) (lf 8855355982071061905448) (lf 499763) (lf 499763)) (node (lf 114912858284177) (lf 7674692286165279014920) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192107185) (lf 8707800048277673082928) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1253401) (lf 819742003264143390) (lf 1253401) (lf 1253401)) (node (lf 103916399648923) (lf 1080969471739166784) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120901657) (lf 9002812825677532119052) (lf 8120901657) (lf 8120901657)) (lf 17114816699)) (node (node (lf 1026913085091496068) (lf 1144046256412147824) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 17248559295) (lf 950373879980359692) (lf 17248559295) (lf 17248559295)) (node (lf 1925351) (lf 9003074038853966594068) (lf 1925351) (lf 1925351)) (lf 3244337))) (node (node (node (lf 10134560903) (lf 102265521307706) (lf 10134560903) (lf 10134560903)) (node (lf 12819243179) (lf 7527109338470707314718) (lf 12819243179) (lf 12819243179)) (node (lf 130305886871749) (lf 1099008065611399276) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389533805) (lf 8560081977201117233194) (lf 8389533805) (lf 8389533805))) (node (node (lf 13892837519) (lf 1144021520621748288) (lf 13892837519) (lf 13892837519)) (node (lf 4093943829) (lf 900819989354315830) (lf 4093943829) (lf 4093943829)) (node (lf 8855446076609906933904) (lf 6051198665889813790732) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9445818464107210014928) (lf 9003074055346641010738) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12550627467) (lf 927833891879370792) (lf 12550627467) (lf 12550627467)) (node (lf 4362575931) (lf 8855365009061525962828) (lf 4362575931) (lf 4362575931)) (node (lf 1810635) (lf 1153049057351761932) (lf 1810635) (lf 1810635)) (lf 141304358985975)) (node (node (lf 1384489) (lf 7379454317788934766616) (lf 1384489) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 1004396186398179364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 8781415881189735350308) (lf 7315693637) (lf 7315693637)) (lf 3342661))) (node (node (node (lf 110512261111943) (lf 878307490654584856) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040583335) (lf 9371864810638310735902) (lf 16040583335) (lf 16040583335)) (node (lf 8707854107422429315212) (lf 1152999579059339272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438291535) (lf 1153024870108856362) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 114910844559501) (lf 116559172272212) (lf 114910844559501) (lf 114910844559501)) (node (lf 1107986125593821334) (lf 8265060181606887161914) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9003002018649834406036) (lf 7674584201973245181964) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727597867123) (lf 1153035866433257532) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 34636696838159) (lf 102264246075450) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823350956063) (lf 1080987064193646688) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389402717) (lf 6567779561946705330196) (lf 8389402717) (lf 8389402717)) (lf 1157564758318907584)) (node (node (lf 57727112224777) (lf 9371765728147973521432) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503794375) (lf 140752454991910) (lf 15503794375) (lf 15503794375)) (node (lf 7047274567) (lf 7010609514903689986084) (lf 7047274567) (lf 7047274567)) (lf 3318163))))) (node (node (node (node (node (lf 90117) (lf 3490145) (lf 90117) (lf 90117)) (node (lf 97318121824421) (lf 7527136356769936703512) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646665) (lf 1004406082405629994) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 8781496945983028166692) (lf 15638257831) (lf 15638257831))) (node (node (lf 110512261243017) (lf 1008913529116033048) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071961176731369614) (lf 954849990743326750) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 100948774286038799349235726) (lf 6272631650169745866760) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503584177088541540430) (lf 8560226092389193351210) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 7674638247921714299016) (lf 1080987068958376032) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 450585) (lf 1008908579166224442) (lf 450585) (lf 450585)) (node (lf 679959) (lf 1153011673955860492) (lf 679959) (lf 679959)) (node (lf 8389566549) (lf 1153051259596275772) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671546511) (lf 954868683783176256) (lf 10671546511) (lf 10671546511)) (node (lf 11732417495893935570974) (lf 131949717815408) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1843421) (lf 1153011674492731412) (lf 1843421) (lf 1843421)) (lf 3252619))) (node (node (node (lf 872488965) (lf 3342703) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 927825094175735832) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 140752455073840) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108608430249) (lf 1153051257985663012) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11476885643) (lf 89620801880094) (lf 11476885643) (lf 11476885643)) (node (lf 1080969475564830864) (lf 7600923341861002149928) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 62128917192783) (lf 8707628889501600137224) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946225) (lf 8707709976285125509168) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1237015) (lf 837753103238774808) (lf 1237015) (lf 1237015)) (node (lf 8120508441) (lf 9371864829330008408128) (lf 8120508441) (lf 8120508441)) (node (lf 2023575) (lf 7010555458514021908492) (lf 2023575) (lf 2023575)) (node (lf 17114783927) (lf 9003074071839315427408) (lf 17114783927) (lf 17114783927))) (node (node (lf 319523) (lf 1144026465202847820) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 1004392886252634124) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457315920) (lf 8707664924895688933396) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490079))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (node (lf 4094042149) (lf 6862945487022662680606) (lf 4094042149) (lf 4094042149)) (node (lf 13893197963) (lf 1098994320172548156) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 8707800042780114944038) (lf 16846266603) (lf 16846266603))) (node (node (lf 1216014782356905994) (lf 1144016570873266234) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 4094058517) (lf 1080956277599633448) (lf 4094058517) (lf 4094058517)) (node (lf 132505178579145) (lf 1153024867827154952) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507191877809) (lf 8781695110963702595632) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14563877001) (lf 927828394321231902) (lf 14563877001) (lf 14563877001)) (node (lf 105015911211163) (lf 1144019866925105216) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564270233) (lf 8560136003903971360780) (lf 14564270233) (lf 14564270233)) (lf 14020088513050675347548)) (node (node (lf 10847144904496058220550) (lf 6715326495137909162008) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1153027620231151792) (lf 950350790772703252) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925315) (lf 6936723459416915230756) (lf 1925315) (lf 1925315)) (lf 3277119))) (node (node (node (lf 13356032135) (lf 112163273441356) (lf 13356032135) (lf 13356032135)) (node (lf 16040468647) (lf 7527136360068471586846) (lf 16040468647) (lf 16040468647)) (node (lf 130306960662733) (lf 5460866824533992112136) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057823949) (lf 6936777505910978658346) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 114908697059469) (lf 1144024269602144328) (lf 114908697059469) (lf 114908697059469)) (node (lf 3691405351) (lf 1008906380142968886) (lf 3691405351) (lf 3691405351)) (node (lf 1728707) (lf 6936642381429482881036) (lf 1728707) (lf 1728707)) (node (lf 9445818463007429755056) (lf 9002866895261339729980) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1220749) (lf 92368641425448) (lf 1220749) (lf 1220749)) (node (lf 532541) (lf 1008918475039309900) (lf 532541) (lf 532541)) (node (lf 1826971) (lf 6272631653468280750094) (lf 1826971) (lf 1826971)) (lf 140204578889919)) (node (node (lf 3288670247) (lf 756688308335345688) (lf 3288670247) (lf 3288670247)) (node (lf 125908377247941) (lf 1004406082002976804) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580645) (lf 7010555471708161441828) (lf 16443580645) (lf 16443580645)) (lf 3359055)))) (node (node (node (node (lf 1138821) (lf 3195235) (lf 1138821) (lf 1138821)) (node (lf 128104984289447) (lf 864774699660869656) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535120437257) (lf 1071972721200316458) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 1153025969217847332) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379454317793297612932) (lf 107212585271320) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4362477609) (lf 9371954882630858309662) (lf 4362477609) (lf 4362477609)) (node (lf 114912858267791) (lf 7674584199774221926408) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735783) (lf 1153051258388316202) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013723795) (lf 123158389555296) (lf 12013723795) (lf 12013723795)) (node (lf 3691323417) (lf 1080966173472718906) (lf 3691323417) (lf 3691323417)) (node (lf 103367511432038938879508502) (lf 6567806579146423091212) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 134706416615636) (lf 1153051259730493502) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1302673) (lf 105562780958784) (lf 1302673) (lf 1302673)) (node (lf 12953575607) (lf 1004392885984198664) (lf 12953575607) (lf 12953575607)) (node (lf 794719) (lf 6936741465019331723284) (lf 794719) (lf 794719)) (lf 3227913))) (node (node (node (lf 1409392645) (lf 3408249) (lf 1409392645) (lf 1409392645)) (node (lf 15771984011) (lf 9371900836136794882072) (lf 15771984011) (lf 15771984011)) (node (lf 8560262142083443769540) (lf 1062965522482430002) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789159081) (lf 6567833615037838524454) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1207006482449645572) (lf 1144006675268616232) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 133603213631667) (lf 9371810772940340330536) (lf 133603213631667) (lf 133603213631667)) (node (lf 62128917192777) (lf 7231916385199915925512) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695761) (lf 8707718983484380266544) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12282175639) (lf 954846693550620696) (lf 12282175639) (lf 12282175639)) (node (lf 33539064487979) (lf 954868682172563520) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901717) (lf 8707655913298387664908) (lf 8120901717) (lf 8120901717)) (node (lf 2056315) (lf 9003074085033454960744) (lf 2056315) (lf 2056315))) (node (node (lf 1400995) (lf 1008922874427998292) (lf 1400995) (lf 1400995)) (node (lf 4362592305) (lf 950356287794053132) (lf 4362592305) (lf 4362592305)) (node (lf 876647) (lf 7674692292762348781588) (lf 876647) (lf 876647)) (lf 3227943))) (node (node (node (lf 1105927) (lf 13087211555) (lf 1105927) (lf 1105927)) (node (lf 7315365937) (lf 8264898036627138740254) (lf 7315365937) (lf 7315365937)) (node (lf 59928820162629) (lf 140752455172156) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 1153051258119880742) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671497359) (lf 1008911880586788928) (lf 10671497359) (lf 10671497359)) (node (lf 7852154901) (lf 7527136373262611120182) (lf 7852154901) (lf 7852154901)) (node (lf 132506252353737) (lf 8781587002582412951560) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347153) (lf 1153051258790969392) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1302683) (lf 86871083253790) (lf 1302683) (lf 1302683)) (node (lf 7010609527555859234970) (lf 918844283468480584) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 761883) (lf 1153024868095590412) (lf 761883) (lf 761883)) (lf 14020088509751603462204)) (node (node (lf 11342766215) (lf 7600770210677578252312) (lf 11342766215) (lf 11342766215)) (node (lf 1630403) (lf 950367283447365652) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 6567806592340562624548) (lf 1597603) (lf 1597603)) (lf 3506497))) (node (node (node (lf 9740061028098481635332) (lf 9664659523) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12819194023) (lf 7527172388865490616350) (lf 12819194023) (lf 12819194023)) (node (lf 121509793800333) (lf 6567671468958578475016) (lf 121509793800333) (lf 121509793800333)) (node (lf 131957302051020) (lf 7010609518202224869418) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 11879456911) (lf 112163273244748) (lf 11879456911) (lf 11879456911)) (node (lf 34638307680295) (lf 7527136375461634375738) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135043605) (lf 9002677717688710758412) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 8707746011679214305340) (lf 16577896691) (lf 16577896691))) (node (node (lf 1810573) (lf 1008906381753581622) (lf 1810573) (lf 1810573)) (node (lf 12953559227) (lf 1144026463994839116) (lf 12953559227) (lf 12953559227)) (node (lf 2056395) (lf 8707709957593427836942) (lf 2056395) (lf 2056395)) (lf 9445881518900173848766)) (node (node (lf 7046766631) (lf 7084369463003828371480) (lf 7046766631) (lf 7046766631)) (node (lf 8412670170696942895236) (lf 1098994318561935396) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 8707655926492527198244) (lf 15906676933) (lf 15906676933)) (lf 3473749)))) (node (node (node (node (lf 1204359) (lf 3228009) (lf 1204359) (lf 1204359)) (node (lf 128104447385737) (lf 8855337958876459368472) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485877828) (lf 1004400585250062384) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205487820872) (lf 8560226089090658467876) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1006739467) (lf 878307491057238046) (lf 1006739467) (lf 1006739467)) (node (lf 1369155863667154984) (lf 86869741076510) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 8781650092566125265038) (lf 6936723444023752441864) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194319) (lf 8560090987698906873904) (lf 16175194319) (lf 16175194319))) (node (node (lf 1677893651) (lf 13087244408) (lf 1677893651) (lf 1677893651)) (node (lf 532505) (lf 8855337980866691924032) (lf 532505) (lf 532505)) (node (lf 2023641) (lf 7674611223571009454092) (lf 2023641) (lf 2023641)) (node (lf 8523817079) (lf 1153051260133146692) (lf 8523817079) (lf 8523817079))) (node (node (lf 1253521) (lf 954873081829687368) (lf 1253521) (lf 1253521)) (node (lf 105015911309471) (lf 950357387037261832) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843423) (lf 6567833605142233874452) (lf 1843423) (lf 1843423)) (lf 3195149))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 3288686605) (lf 9371954879332323426328) (lf 3288686605) (lf 3288686605)) (node (lf 8560262142083443769480) (lf 950367286131720252) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1049465172316979368) (lf 1153018272770555942) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13758505101) (lf 107214598504502) (lf 13758505101) (lf 13758505101)) (node (lf 1089971177395601554) (lf 900812292772921384) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912858316945) (lf 1153018270757289992) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192107241) (lf 8707746005082144538672) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282224791) (lf 83572548403224) (lf 12282224791) (lf 12282224791)) (node (lf 105016045559987) (lf 1008911877701107776) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510288921) (lf 7231925394598193938444) (lf 6510288921) (lf 6510288921)) (node (lf 8523833403) (lf 1153052362329145452) (lf 8523833403) (lf 8523833403))) (node (node (lf 92370051022980) (lf 123154967003232) (lf 92370051022980) (lf 92370051022980)) (node (lf 141300197744829) (lf 950362884863918092) (lf 141300197744829) (lf 141300197744829)) (node (lf 1990885) (lf 1153029266679037972) (lf 1990885) (lf 1990885)) (lf 3195179))) (node (node (node (lf 4764803079) (lf 86871082819614) (lf 4764803079) (lf 4764803079)) (node (lf 7315169293) (lf 8855256897381701435422) (lf 7315169293) (lf 7315169293)) (node (lf 100344827939109294114947140) (lf 1062965524495695952) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 7010555475006696325162) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892706443) (lf 107215269593152) (lf 13892706443) (lf 13892706443)) (node (lf 303125) (lf 864791192335286326) (lf 303125) (lf 303125)) (node (lf 8265082710607389065360) (lf 1153051256106614792) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303419314353) (lf 9002857882564526833714) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10671579283) (lf 864783497096069160) (lf 10671579283) (lf 10671579283)) (node (lf 9224218816401005428890) (lf 1008916275747618888) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1007643) (lf 8707800028486463782924) (lf 1007643) (lf 1007643)) (lf 14093884496544902398014)) (node (node (lf 15503646887) (lf 711652312061558808) (lf 15503646887) (lf 15503646887)) (node (lf 55530505183301) (lf 140752454844436) (lf 55530505183301) (lf 55530505183301)) (node (lf 7852597349) (lf 7674611236765148987428) (lf 7852597349) (lf 7852597349)) (lf 3195205))) (node (node (node (lf 9740205152083657170950) (lf 878288798956634136) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16040583339) (lf 8855355976573503766558) (lf 16040583339) (lf 16040583339)) (node (lf 8117504253868195217548) (lf 1152998479547695112) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826572574827) (lf 8707709972986590625834) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 114908697043081) (lf 113262784872526) (lf 114908697043081) (lf 114908697043081)) (node (lf 855784546461073558) (lf 864793391090106426) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 134704470204565) (lf 6567779557548658819084) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315699) (lf 8707800054874742849596) (lf 16846315699) (lf 16846315699))) (node (node (lf 990895282450497676) (lf 918836588229263418) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 35738356244511) (lf 1080980466855444564) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810525) (lf 1153051256509267982) (lf 1810525) (lf 1810525)) (lf 141304291786976)) (node (node (lf 57727649128485) (lf 8855256894083166552088) (lf 57727649128485) (lf 57727649128485)) (node (lf 6912860231) (lf 1004399485067329574) (lf 6912860231) (lf 6912860231)) (node (lf 15369543845) (lf 8707664933691781955620) (lf 15369543845) (lf 15369543845)) (lf 3359067)))) (node (node (node (node (lf 1597579) (lf 3162479) (lf 1597579) (lf 1597579)) (node (lf 8560081976655523119240) (lf 918817894920978456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107132035271) (lf 1062965522348212272) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205487591464) (lf 8707908128071660404772) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10403029131) (lf 1008913529518686238) (lf 10403029131) (lf 10403029131)) (node (lf 12953460881) (lf 819747499211669544) (lf 12953460881) (lf 12953460881)) (node (lf 53331750412365) (lf 6936741458422261956616) (lf 53331750412365) (lf 53331750412365)) (node (lf 9372026984762366017742) (lf 7010609521500759752752) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10268876933) (lf 139651063988348) (lf 10268876933) (lf 10268876933)) (node (lf 991257) (lf 8265060184905422045248) (lf 991257) (lf 991257)) (node (lf 1728663) (lf 9002776796880513089548) (lf 1728663) (lf 1728663)) (node (lf 8523800631) (lf 8781695128555888640080) (lf 8523800631) (lf 8523800631))) (node (node (lf 1843345) (lf 927853683088670796) (lf 1843345) (lf 1843345)) (node (lf 140200551866527) (lf 140751649439752) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843297) (lf 8707655917696434176020) (lf 1843297) (lf 1843297)) (lf 3391763))) (node (node (node (lf 11074084997) (lf 3506557) (lf 11074084997) (lf 11074084997)) (node (lf 7315218469) (lf 83571206193176) (lf 7315218469) (lf 7315218469)) (node (lf 13893214411) (lf 1062952873400885308) (lf 13893214411) (lf 13893214411)) (node (lf 7449976939) (lf 8707709970787567370278) (lf 7449976939) (lf 7449976939))) (node (node (lf 43432789794827) (lf 1080971125435793466) (lf 43432789794827) (lf 43432789794827)) (node (lf 417829) (lf 8855364989270316662824) (lf 417829) (lf 417829)) (node (lf 132506252353743) (lf 8560136001704948105224) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419363561) (lf 8781587024572645507120) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1677893641) (lf 837756401773658142) (lf 1677893641) (lf 1677893641)) (node (lf 138001394393267) (lf 1080969472007602240) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101272277) (lf 1153019370537369612) (lf 15101272277) (lf 15101272277)) (lf 16846315707)) (node (node (lf 125355399856260) (lf 9664692344) (lf 125355399856260) (lf 125355399856260)) (node (lf 12953559217) (lf 1062965519932293132) (lf 12953559217) (lf 12953559217)) (node (lf 1990887) (lf 1153051256911921172) (lf 1990887) (lf 1990887)) (lf 3309873))) (node (node (node (lf 11208302727) (lf 107214867136570) (lf 11208302727) (lf 11208302727)) (node (lf 11879669903) (lf 8264979101420431556638) (lf 11879669903) (lf 11879669903)) (node (lf 112713566560397) (lf 140753327775852) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194637) (lf 8707655929791062081578) (lf 7584194637) (lf 7584194637))) (node (node (lf 7600770206283894702214) (lf 1008916280780783688) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7852236837) (lf 8265060179407863906358) (lf 7852236837) (lf 7852236837)) (node (lf 8855446076609772716176) (lf 6124985642184786214924) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9445818464107210014896) (lf 1153051258925187122) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1269909) (lf 954855489643642920) (lf 1269909) (lf 1269909)) (node (lf 68723839311931) (lf 8265096220299510841420) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056413) (lf 8781713105571002810380) (lf 2056413) (lf 2056413)) (lf 141304358985967)) (node (node (lf 26940786663461) (lf 7527028270378879615000) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681115941660810297348) (lf 950356289404665892) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 9002776810074652622884) (lf 7315693605) (lf 7315693605)) (lf 3424585))) (node (node (node (lf 92918464454789) (lf 900827138058944536) (lf 92918464454789) (lf 92918464454789)) (node (lf 16040386703) (lf 8265069173412979130398) (lf 16040386703) (lf 16040386703)) (node (lf 8707854109071898083468) (lf 6493920521460625080328) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110621361578709332567834702) (lf 8707718980185845383210) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 11879456905) (lf 116561319755860) (lf 11879456905) (lf 11879456905)) (node (lf 1107989974220062870) (lf 8855355991966666555450) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9003002017000365523092) (lf 8560027917512914272268) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852679253) (lf 8707908141265799938108) (lf 7852679253) (lf 7852679253))) (node (node (lf 10551960965571011592206) (lf 1144016569598197818) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 34638576148511) (lf 9372026976508780085344) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241820749) (lf 6936714443421567451156) (lf 6241820749) (lf 6241820749)) (lf 1157564758318907584)) (node (node (lf 3288670217) (lf 7084387477402337886232) (lf 3288670217) (lf 3288670217)) (node (lf 13490512007) (lf 950356289807319082) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 7231970443788607258660) (lf 7047274535) (lf 7047274535)) (lf 3375457))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 90119) (lf 90119)) (node (lf 92919941079177) (lf 8265006119719660945432) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259987013) (lf 950367284923760682) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 9002857874867945439268) (lf 16040911015) (lf 16040911015))) (node (node (lf 6198790635083801870468) (lf 89620399194136) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1071961176731336846) (lf 8855446048566051340318) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100949364644900102929465358) (lf 6493992579054663139336) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735787) (lf 8707800044979138199594) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1204243) (lf 123156242038880) (lf 1204243) (lf 1204243)) (node (lf 991287) (lf 1008908579434659898) (lf 991287) (lf 991287)) (node (lf 778263) (lf 6567788564747913576460) (lf 778263) (lf 778263)) (node (lf 134706416615636) (lf 1153052359107919932) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12819095695) (lf 1008911879311720512) (lf 12819095695) (lf 12819095695)) (node (lf 106115691405495) (lf 1144046255204139120) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832804045) (lf 6494001592850987663380) (lf 14832804045) (lf 14832804045)) (lf 3293443))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 10994736881380117200906) (lf 8265096191712208519192) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128106595131529) (lf 950362887414054962) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388489) (lf 1153052357497307172) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624500363) (lf 107212987924510) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 8855301938875533361192) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 1153014972222357512) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913489) (lf 8781496952580097933360) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080579607) (lf 864774701003046936) (lf 2080579607) (lf 2080579607)) (node (lf 1531963) (lf 8855365002464456196160) (lf 1531963) (lf 1531963)) (node (lf 9076798002143725928598) (lf 7231916387398939181068) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577781943) (lf 1153051260938453072) (lf 16577781943) (lf 16577781943))) (node (node (lf 352291) (lf 1008919575893114958) (lf 352291) (lf 352291)) (node (lf 9371810785588751548574) (lf 950350790235832332) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 17248821465) (lf 9002812830075578630164) (lf 17248821465) (lf 17248821465)) (lf 3522847))) (node (node (node (lf 11074183301) (lf 3473791) (lf 11074183301) (lf 11074183301)) (node (lf 3288637453) (lf 7084306415907579953182) (lf 3288637453) (lf 3288637453)) (node (lf 8634004080183119200394) (lf 140750105501756) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726091) (lf 8707908129171172032550) (lf 15906726091) (lf 15906726091))) (node (node (lf 1216014782356905990) (lf 900827140743299136) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 7852236851) (lf 1144006672785539112) (lf 7852236851) (lf 7852236851)) (node (lf 114912724066449) (lf 7674728314962298044424) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303419347177) (lf 9003056039848619868208) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 972861642219094152) (lf 954849992085504030) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 138001528610987) (lf 7600977402648716738632) (lf 138001528610987) (lf 138001528610987)) (node (lf 1008925627771322520) (lf 8707709956493916209164) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 14020088513050675347516)) (node (node (lf 88859811120682653817520134) (lf 6862900447727854010392) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1597507) (lf 950352989795991572) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 8560036937906308562980) (lf 1925283) (lf 1925283)) (lf 3350935))) (node (node (node (lf 7305658333200028598407) (lf 123154966773827) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12819243151) (lf 8265006123018195828766) (lf 12819243151) (lf 12819243151)) (node (lf 121510062301325) (lf 6051162634893771505672) (lf 121510062301325) (lf 121510062301325)) (node (lf 1080994218402152652) (lf 8707664936990316838954) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9731956873) (lf 954875284275494988) (lf 9731956873) (lf 9731956873)) (node (lf 4228309031) (lf 9371954895824997842998) (lf 4228309031) (lf 4228309031)) (node (lf 1990867) (lf 7231790286609372577804) (lf 1990867) (lf 1990867)) (node (lf 1990771) (lf 1153025970828460092) (lf 1990771) (lf 1990771))) (node (node (lf 1548437) (lf 1144006673993547816) (lf 1548437) (lf 1548437)) (node (lf 8389140541) (lf 9371954907919625748556) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 1153011674090078222) (lf 1728715) (lf 1728715)) (lf 140204578824383)) (node (node (lf 26940786663433) (lf 756688308603781144) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111747289221) (lf 1044957720103157796) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 7231916400593078714404) (lf 15638241477) (lf 15638241477)) (lf 3457359)))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 1204357) (lf 1204357)) (node (lf 128104447402121) (lf 9371810764144247308312) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259970569) (lf 1098994318964588586) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 7674728330355460833316) (lf 1908841) (lf 1908841))) (node (node (lf 7379454317793767399558) (lf 1144003925751349272) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7583703081) (lf 1080950780041494558) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125297862) (lf 8560027915313891016712) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192058063) (lf 1153055656434892842) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013756563) (lf 131954482544752) (lf 12013756563) (lf 12013756563)) (node (lf 8120623145) (lf 9372026955618059157562) (lf 8120623145) (lf 8120623145)) (node (lf 1777875) (lf 6936741460621285212172) (lf 1777875) (lf 1777875)) (node (lf 134706416615636) (lf 1153055657777070142) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1581215) (lf 1144019868133081152) (lf 1581215) (lf 1581215)) (node (lf 140200686117047) (lf 1004393985495842824) (lf 140200686117047) (lf 140200686117047)) (node (lf 778319) (lf 8707628896098669903892) (lf 778319) (lf 778319)) (lf 3293449))) (node (node (node (lf 2483134469) (lf 3424633) (lf 2483134469) (lf 2483134469)) (node (lf 1053944578863022218) (lf 8855446045267516456984) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7969930299079227113608) (lf 1062972119552196658) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1080992019110461640) (lf 8560081975002093977638) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731940491) (lf 900827140072210486) (lf 9731940491) (lf 9731940491)) (node (lf 133602945163411) (lf 7527172394363048755240) (lf 133602945163411) (lf 133602945163411)) (node (lf 12396716465226540220488) (lf 7674638242969750470664) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129722695729) (lf 1153025970023153712) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671546515) (lf 1008889889079164952) (lf 10671546515) (lf 10671546515)) (node (lf 34638576115755) (lf 954868682440998976) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385241) (lf 9002803818478277361676) (lf 5973385241) (lf 5973385241)) (node (lf 8523849851) (lf 1153051262549065832) (lf 8523849851) (lf 8523849851))) (node (node (lf 1466531) (lf 116557897203796) (lf 1466531) (lf 1466531)) (node (lf 4362575921) (lf 1004399483322499084) (lf 4362575921) (lf 4362575921)) (node (lf 106994141370981130044981282) (lf 8707709960891962720276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260711))) (node (node (node (lf 1006706695) (lf 83572547936280) (lf 1006706695) (lf 1006706695)) (node (lf 7315267597) (lf 756691606870229022) (lf 7315267597) (lf 7315267597)) (node (lf 44535388872717) (lf 950373883738456132) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 1153055656166457382) (lf 16040943787) (lf 16040943787))) (node (node (lf 113810124972175) (lf 1008913531800387648) (lf 113810124972175) (lf 113810124972175)) (node (lf 499749) (lf 7822284278442500816950) (lf 499749) (lf 499749)) (node (lf 123709085524113) (lf 9002947931467330224136) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419347121) (lf 1153055656837546032) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1269907) (lf 86871083286558) (lf 1269907) (lf 1269907)) (node (lf 9224227824150620029098) (lf 8855365006862502707272) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1007699) (lf 1153025967607234572) (lf 1007699) (lf 1007699)) (lf 2089087)) (node (node (lf 15503532199) (lf 7822131139562495524888) (lf 15503532199) (lf 15503532199)) (node (lf 1663171) (lf 1044951121959649300) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 6936741473815424745508) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522881))) (node (node (node (lf 9740205143286557491204) (lf 13087408248) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11476983951) (lf 7600977379558972555294) (lf 11476983951) (lf 11476983951)) (node (lf 130305886822541) (lf 6936606350433440595976) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307833233612) (lf 7231970447087142141994) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 14026940559) (lf 112163273277516) (lf 14026940559) (lf 14026940559)) (node (lf 105015642841255) (lf 7822284280641524072506) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632900) (lf 1153002877862707212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846332147) (lf 8781532987974186729532) (lf 16846332147) (lf 16846332147))) (node (node (lf 1810621) (lf 1080963975791640630) (lf 1810621) (lf 1810621)) (node (lf 12886450362) (lf 1008919574282502222) (lf 12886450362) (lf 12886450362)) (node (lf 1663131) (lf 1153024868229808142) (lf 1663131) (lf 1663131)) (lf 9408965512754617893054)) (node (node (lf 57727112241161) (lf 7379517368183718068248) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172895966150788) (lf 140751649669156) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 9002803831672416895012) (lf 15906676901) (lf 15906676901)) (lf 3490133)))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 1597575) (lf 1597575)) (node (lf 128104984289417) (lf 900803496411463704) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135164195684672269221896) (lf 950362887279837232) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751488355205487820840) (lf 8707800041680603316260) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 2885787659) (lf 918841536971112478) (lf 2885787659) (lf 2885787659)) (node (lf 12953460905) (lf 1144001175227400222) (lf 12953460905) (lf 12953460905)) (node (lf 8781650092016033906830) (lf 7674593206973476683784) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718443) (lf 8707664940288851722288) (lf 17114718443) (lf 17114718443))) (node (node (lf 5704458261) (lf 139648916504696) (lf 5704458261) (lf 5704458261)) (node (lf 991297) (lf 900825486644019264) (lf 991297) (lf 991297)) (node (lf 1777815) (lf 8560054939110678544396) (lf 1777815) (lf 1777815)) (node (lf 8121147447) (lf 1153052359644790852) (lf 8121147447) (lf 8121147447))) (node (node (lf 1581209) (lf 1008916277358231624) (lf 1581209) (lf 1581209)) (node (lf 140200551866551) (lf 950362884595482632) (lf 140200551866551) (lf 140200551866551)) (node (lf 1827023) (lf 6936768486617095995412) (lf 1827023) (lf 1827023)) (lf 3244301))) (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (node (lf 7315267627) (lf 1080947481506611224) (lf 7315267627) (lf 7315267627)) (node (lf 8560262142083443753096) (lf 950373883201585212) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080992019110232232) (lf 7231970444888118886438) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 13758472325) (lf 100066497888310) (lf 13758472325) (lf 13758472325)) (node (lf 1089973376418857106) (lf 9371846801737359360040) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709085573321) (lf 7674647250169005228040) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419363565) (lf 1153029268558086192) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12282159239) (lf 1143997877900525592) (lf 12282159239) (lf 12282159239)) (node (lf 105016045559979) (lf 1008911877969543232) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120901705) (lf 8560090967907697573900) (lf 8120901705) (lf 8120901705)) (node (lf 17114816755) (lf 1153055660864077932) (lf 17114816755) (lf 17114816755))) (node (node (lf 125355601207458) (lf 1144037460319125600) (lf 125355601207458) (lf 125355601207458)) (node (lf 12953575601) (lf 1004406080392364044) (lf 12953575601) (lf 12953575601)) (node (lf 1876163) (lf 1153035863748902932) (lf 1876163) (lf 1876163)) (lf 3309867))) (node (node (node (lf 2617368583) (lf 107212988088350) (lf 2617368583) (lf 2617368583)) (node (lf 7315365901) (lf 819742001653530654) (lf 7315365901) (lf 7315365901)) (node (lf 130306155323595) (lf 140752455336016) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 7231916403891613597738) (lf 1941613) (lf 1941613))) (node (node (lf 10671480967) (lf 107215269625920) (lf 10671480967) (lf 10671480967)) (node (lf 958501) (lf 9371810780636921724982) (lf 958501) (lf 958501)) (node (lf 8855378520966094717072) (lf 1153052355618258952) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132506789224625) (lf 1153024870645727282) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12550660251) (lf 900812294115098664) (lf 12550660251) (lf 12550660251)) (node (lf 9224227823600260169882) (lf 1080973869785677896) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608356753915930) (lf 1153035863212032012) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14093884496544365527102)) (node (node (lf 127005875298439) (lf 6715371531134182948888) (lf 127005875298439) (lf 127005875298439)) (node (lf 42336097181701) (lf 1004393987374891044) (lf 42336097181701) (lf 42336097181701)) (node (lf 7047258181) (lf 8560054952304818077732) (lf 7047258181) (lf 7047258181)) (lf 3227973))) (node (node (node (lf 9740205152083657170948) (lf 837759151089598488) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16040419471) (lf 918821193455861790) (lf 16040419471) (lf 16040419471)) (node (lf 8707800064226900869260) (lf 6936615357632695353352) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826572574799) (lf 8781496949281563050026) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11879456909) (lf 1008922877850550356) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974220161190) (lf 864793391358541882) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9003002018649834406084) (lf 6936714439023520940044) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9224480056519836713138) (lf 8781587031169715273788) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302559) (lf 1008908580776837178) (lf 1302559) (lf 1302559)) (node (lf 69823350956091) (lf 1080980467123880020) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321749) (lf 6272631656766815633428) (lf 6510321749) (lf 6510321749)) (lf 141304291786944)) (node (node (lf 2751766537) (lf 819738703118647320) (lf 2751766537) (lf 2751766537)) (node (lf 5302181895) (lf 950362886608748582) (lf 5302181895) (lf 5302181895)) (node (lf 1892455) (lf 9002812838871671652388) (lf 1892455) (lf 1892455)) (lf 3391835)))) (node (node (node (node (lf 1597587) (lf 3211631) (lf 1597587) (lf 1597587)) (node (lf 1044928033423917192) (lf 918817895189413912) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912455614601) (lf 1062972119417978928) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751488355205353373736) (lf 1153049058962374692) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11476770955) (lf 1080971123556745246) (lf 11476770955) (lf 11476770955)) (node (lf 16174817457) (lf 7084387486198430908456) (lf 16174817457) (lf 16174817457)) (node (lf 62127843434573) (lf 7231889363602151653384) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 7231970450385677025328) (lf 1974385) (lf 1974385))) (node (node (lf 14295441557) (lf 711652313672171544) (lf 14295441557) (lf 14295441557)) (node (lf 4362412057) (lf 8855355995265201438784) (lf 4362412057) (lf 4362412057)) (node (lf 1827015) (lf 1153014972490792972) (lf 1827015) (lf 1827015)) (node (lf 17114783987) (lf 9003056057440805912656) (lf 17114783987) (lf 17114783987))) (node (node (lf 1843393) (lf 1008918476381487180) (lf 1843393) (lf 1843393)) (node (lf 12819292319) (lf 140752454746120) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 9002803822876323872788) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424537))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (node (lf 4093992973) (lf 1143997876692516888) (lf 4093992973) (lf 4093992973)) (node (lf 15772262603) (lf 1062965523153518652) (lf 15772262603) (lf 15772262603)) (node (lf 7315742763) (lf 9002857875967457067046) (lf 7315742763) (lf 7315742763))) (node (node (lf 43432789794823) (lf 102265521111098) (lf 43432789794823) (lf 43432789794823)) (node (lf 417813) (lf 927833890268758056) (lf 417813) (lf 417813)) (node (lf 123709085573265) (lf 8707709954294892953608) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192074417) (lf 9002947953457562779696) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10330573011789929414664) (lf 864777999537930270) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 103916399583387) (lf 9372026958916594040896) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564368585) (lf 7010609501709550452748) (lf 14564368585) (lf 14564368585)) (lf 16846250171)) (node (node (lf 1368103) (lf 139647641436280) (lf 1368103) (lf 1368103)) (node (lf 141300197728433) (lf 1098994316951322636) (lf 141300197728433) (lf 141300197728433)) (node (lf 1892547) (lf 1153052356423565332) (lf 1892547) (lf 1892547)) (lf 3359035))) (node (node (node (lf 13355786375) (lf 105562780491840) (lf 13355786375) (lf 13355786375)) (node (lf 16040468651) (lf 8855274911780210950174) (lf 16040468651) (lf 16040468651)) (node (lf 130305886871693) (lf 140753327874156) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389501005) (lf 8781442906086034505770) (lf 8389501005) (lf 8389501005))) (node (node (lf 79724190736521) (lf 1080973874818842696) (lf 79724190736521) (lf 79724190736521)) (node (lf 7852236821) (lf 918834387863830582) (lf 7852236821) (lf 7852236821)) (node (lf 696403) (lf 6272559594774731063308) (lf 696403) (lf 696403)) (node (lf 8892402629997261095088) (lf 1153055656971763762) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1269901) (lf 1008898685172187176) (lf 1269901) (lf 1269901)) (node (lf 499771) (lf 954875279242330188) (lf 499771) (lf 499771)) (node (lf 1810587) (lf 9003074034455920082956) (lf 1810587) (lf 1810587)) (lf 141304358985919)) (node (node (lf 2751782949) (lf 7822176175558769311768) (lf 2751782949) (lf 2751782949)) (node (lf 97926681115943859833552900) (lf 1004399484933111844) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 1153014974101405732) (lf 7852564549) (lf 7852564549)) (lf 3457353))) (node (node (node (lf 92919001391241) (lf 918841536568459288) (lf 92919001391241) (lf 92919001391241)) (node (lf 855780697633505422) (lf 8265096195010743402526) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1695823) (lf 6936642379230459625480) (lf 1695823) (lf 1695823)) (node (lf 13503584177088541573222) (lf 7674728333653995716650) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 14026940553) (lf 116561319788628) (lf 14026940553) (lf 14026940553)) (node (lf 9076653868811560468630) (lf 918836586887086138) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729159) (lf 8707601870102859120652) (lf 729159) (lf 729159)) (node (lf 68727597867093) (lf 1153049060572987452) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10551960982613777399830) (lf 900825488254632000) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823216705591) (lf 123153624793184) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389369941) (lf 7231862348601457147924) (lf 8389369941) (lf 8389369941)) (lf 141303352131776)) (node (node (lf 7046832169) (lf 8264979098121896673304) (lf 7046832169) (lf 7046832169)) (node (lf 15503843527) (lf 1004399485335765034) (lf 15503843527) (lf 15503843527)) (node (lf 7449927719) (lf 7674692301558441803812) (lf 7449927719) (lf 7449927719)) (lf 3408225))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402149) (lf 8855301930079440338968) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 1044951123436044330) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 1153024869706203172) (lf 16577781927) (lf 16577781927))) (node (node (lf 7379382255801213173892) (lf 107212585238552) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1071961176328683662) (lf 1008893186003435550) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100949364644900102929432590) (lf 6936714436824497684488) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192090831) (lf 8707908131370195288106) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 82814444134824463330082835) (lf 123158389522528) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362526745) (lf 9371954898024021098554) (lf 4362526745) (lf 4362526745)) (node (lf 974919) (lf 1153012773467504652) (lf 974919) (lf 974919)) (node (lf 16443654372) (lf 1153055657642852412) (lf 16443654372) (lf 16443654372))) (node (node (lf 8191210140077751713934) (lf 1080969473349779520) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575611) (lf 1144046255204171888) (lf 12953575611) (lf 12953575611)) (node (lf 1810645) (lf 6494019607249497178132) (lf 1810645) (lf 1810645)) (lf 3178761))) (node (node (node (lf 2483101701) (lf 3391859) (lf 2483101701) (lf 2483101701)) (node (lf 12550758539) (lf 8855392002071987912728) (lf 12550758539) (lf 12550758539)) (node (lf 128107668971721) (lf 950367285460631602) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789388457) (lf 1153055656032239652) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7453250302387237781643) (lf 1144003926154002462) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959873587) (lf 864783495485456424) (lf 3959873587) (lf 3959873587)) (node (lf 62127843418185) (lf 6567833598545164107784) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913457) (lf 9002857881465015205936) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3691241495) (lf 900803498022076440) (lf 3691241495) (lf 3691241495)) (node (lf 34638710399027) (lf 927847084408291392) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777753) (lf 7674638245168773726220) (lf 1777753) (lf 1777753)) (node (lf 8121131113) (lf 1153055658985029712) (lf 8121131113) (lf 8121131113))) (node (node (lf 1351843) (lf 1080977169931173966) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 950352989259120652) (lf 1581121) (lf 1581121)) (node (lf 9445746397716005191888) (lf 1153019371074240532) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3162407))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (node (lf 7315267621) (lf 7527028273677414498334) (lf 7315267621) (lf 7315267621)) (node (lf 1679437) (lf 140751649865788) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 1153049059096592422) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956875) (lf 918841539252813888) (lf 9731956875) (lf 9731956875)) (node (lf 3422855189) (lf 7084387493895012302902) (lf 3422855189) (lf 3422855189)) (node (lf 123709085556881) (lf 8560226073697495678984) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057856721) (lf 8781713125362212110384) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2080595987) (lf 1008893187614048286) (lf 2080595987) (lf 2080595987)) (node (lf 102816351084699) (lf 8855355999663247949896) (lf 102816351084699) (lf 102816351084699)) (node (lf 761931) (lf 8781496932788888633356) (lf 761931) (lf 761931)) (lf 14020088513050675216444)) (node (node (lf 10847144912192639614982) (lf 7084261376612771282968) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 565315) (lf 950356288330924052) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 1153012775078117412) (lf 1990851) (lf 1990851)) (lf 3375425))) (node (node (node (lf 1122313) (lf 123158389719136) (lf 1122313) (lf 1122313)) (node (lf 16040583345) (lf 8855301933377975222302) (lf 16040583345) (lf 16040583345)) (node (lf 130306155323533) (lf 6272523563778688778248) (lf 130306155323533) (lf 130306155323533)) (node (lf 131957302051044) (lf 9002812842170206535722) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 97316511015049) (lf 1008918479804039244) (lf 97316511015049) (lf 97316511015049)) (node (lf 4228309015) (lf 1080963974181027894) (lf 4228309015) (lf 4228309015)) (node (lf 1728659) (lf 8559955859918876213260) (lf 1728659) (lf 1728659)) (node (lf 7852679219) (lf 7674728343549600366652) (lf 7852679219) (lf 7852679219))) (node (node (lf 1810581) (lf 864791193677463606) (lf 1810581) (lf 1810581)) (node (lf 8389140541) (lf 9372026965513663807564) (lf 8389140541) (lf 8389140541)) (node (lf 2056403) (lf 6936768483318561112078) (lf 2056403) (lf 2056403)) (lf 9445881521099733975230)) (node (node (lf 57727649128487) (lf 9371702677753190219800) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670172896167502018) (lf 1062965521542905892) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 7674638258362913259556) (lf 15638241445) (lf 15638241445)) (lf 3293521)))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 1597573) (lf 1597573)) (node (lf 97318121808009) (lf 7527172385566955733016) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729796874249) (lf 140751649718314) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642313) (lf 8560172045895129923620) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7379454317793767399556) (lf 837759151492251678) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7583834161) (lf 1080950780309930014) (lf 7583834161) (lf 7583834161)) (node (lf 8191291231262545068174) (lf 8707601867903835865096) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194343) (lf 6936777509209513541680) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 131954482577520) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120623129) (lf 1144016568390221882) (lf 8120623129) (lf 8120623129)) (node (lf 1827033) (lf 7010528436916257636364) (lf 1827033) (lf 1827033)) (node (lf 16443539668) (lf 9002947964452679057476) (lf 16443539668) (lf 16443539668))) (node (node (lf 1843359) (lf 918844284810657864) (lf 1843359) (lf 1843359)) (node (lf 17114341567) (lf 950352988990685192) (lf 17114341567) (lf 17114341567)) (node (lf 1040479) (lf 9002776801278559600660) (lf 1040479) (lf 1040479)) (lf 3326217))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 3288686629) (lf 1008889887468552216) (lf 3288686629) (lf 3288686629)) (node (lf 8560226109437932765320) (lf 1098994319501459506) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1080992019110461608) (lf 8707655927592038826022) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13758472331) (lf 918841538581725238) (lf 13758472331) (lf 13758472331)) (node (lf 837769598262853778) (lf 8855337967672552390696) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912858317001) (lf 8560081958509419560968) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129722499121) (lf 7674728336952530599984) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12282159251) (lf 1080947483117223960) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 9371900858127027437632) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288969) (lf 1153018271025725452) (lf 6510288969) (lf 6510288969)) (node (lf 8389615675) (lf 1153052362060709992) (lf 8389615675) (lf 8389615675))) (node (node (lf 1351717) (lf 1080987065535823968) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702576) (lf 950357387305697292) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892581) (lf 9002857866071852417044) (lf 1892581) (lf 1892581)) (lf 3309863))) (node (node (node (lf 1543577607) (lf 107212585435160) (lf 1543577607) (lf 1543577607)) (node (lf 4093943821) (lf 9371702681051725103134) (lf 4093943821) (lf 4093943821)) (node (lf 59928820162573) (lf 1062965523690389572) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846250155) (lf 6567833617236861780010) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892722831) (lf 1080971125838446656) (lf 13892722831) (lf 13892722831)) (node (lf 499733) (lf 8265006136212335362102) (lf 499733) (lf 499733)) (node (lf 132505178546321) (lf 1153035862943596552) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507057660081) (lf 7010609522600271380530) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269899) (lf 1144001176435408926) (lf 1269899) (lf 1269899)) (node (lf 9224227824150620029082) (lf 8265096218100487585864) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1007691) (lf 8707745985290935238668) (lf 1007691) (lf 1007691)) (lf 69827243729007)) (node (node (lf 100616656707719) (lf 8264852997332330070040) (lf 100616656707719) (lf 100616656707719)) (node (lf 1613893) (lf 1062965520469164052) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 7010528450110397169700) (lf 1876069) (lf 1876069)) (lf 3547567))) (node (node (node (lf 9740205152082650513412) (lf 13087408252) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16040419495) (lf 7822338308443889827870) (lf 16040419495) (lf 16040419495)) (node (lf 130306960629901) (lf 7674476113383164837896) (lf 130306960629901) (lf 130306960629901)) (node (lf 131957302001868) (lf 7674692304856976687146) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 9731940489) (lf 1144026468625399884) (lf 9731940489) (lf 9731940489)) (node (lf 135801968418983) (lf 8265006138411358617658) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632852) (lf 6272631652368769122316) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 1153029269363392572) (lf 16443662515) (lf 16443662515))) (node (node (lf 12684796045) (lf 100065222787126) (lf 12684796045) (lf 12684796045)) (node (lf 1564735) (lf 1008922872817385556) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 1153029266276384782) (lf 2056347) (lf 2056347)) (lf 141304358904033)) (node (node (lf 3288670245) (lf 7527091320773662916632) (lf 3288670245) (lf 3288670245)) (node (lf 1630279) (lf 140752454975524) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 1153018272636338212) (lf 16443547845) (lf 16443547845)) (lf 3359063)))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 1204363) (lf 1204363)) (node (lf 792726454291169416) (lf 8265060162915189489688) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128106595147973) (lf 1004406082808283184) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807456308923179341512744) (lf 9002947946860493013028) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2885804043) (lf 927848736225869854) (lf 2885804043) (lf 2885804043)) (node (lf 11879653521) (lf 7084369471799921393704) (lf 11879653521) (lf 11879653521)) (node (lf 1712209) (lf 1153012773199069192) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 9002812845468741419056) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268876947) (lf 139651063988344) (lf 10268876947) (lf 10268876947)) (node (lf 335897) (lf 900825486912454720) (lf 335897) (lf 335897)) (node (lf 1728711) (lf 8707628891700623392780) (lf 1728711) (lf 1728711)) (node (lf 8523800691) (lf 1153055658179723332) (lf 8523800691) (lf 8523800691))) (node (node (lf 1843353) (lf 1080973871396290632) (lf 1843353) (lf 1843353)) (node (lf 12819325087) (lf 1044957718224109576) (lf 12819325087) (lf 12819325087)) (node (lf 2089183) (lf 7231916391796985692180) (lf 2089183) (lf 2089183)) (lf 3162383))) (node (node (node (lf 9463472261) (lf 3391869) (lf 9463472261) (lf 9463472261)) (node (lf 4093992997) (lf 1080947481775046680) (lf 4093992997) (lf 4093992997)) (node (lf 1663051) (lf 1004417078730031164) (lf 1663051) (lf 1663051)) (node (lf 1080992018976014504) (lf 7674692302657953431590) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 918813498284261508) (lf 900827140340645946) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8929061901273685835922) (lf 8265060171711282511912) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132505178595529) (lf 7231970428395444469768) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107217) (lf 8560226095687728234544) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6715326495144419672198) (lf 756691608480841758) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103916399648939) (lf 9371954901322555981888) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973286937) (lf 8707664920497642422284) (lf 5973286937) (lf 5973286937)) (node (lf 17114816747) (lf 1153055660998295662) (lf 17114816747) (lf 17114816747))) (node (node (lf 1026913085091496068) (lf 131951059992688) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 141300197744817) (lf 950367282910494732) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876131) (lf 1153049057888632852) (lf 1876131) (lf 1876131)) (lf 3178801))) (node (node (node (lf 9597689991) (lf 107214598701110) (lf 9597689991) (lf 9597689991)) (node (lf 11879669927) (lf 7084387480700872769566) (lf 11879669927) (lf 11879669927)) (node (lf 114912724082829) (lf 1062977069569114216) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930637) (lf 7674638261661448142890) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892706439) (lf 1144019869408149568) (lf 13892706439) (lf 13892706439)) (node (lf 958485) (lf 7527172402059630149686) (lf 958485) (lf 958485)) (node (lf 8855446076609906966672) (lf 1153055654153191432) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 141303419117745) (lf 8707718984583891894322) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12550627475) (lf 918826692624613416) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 1080973870054113352) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 8707908114877520871436) (lf 1810643) (lf 1810643)) (lf 14093884494345342271550)) (node (node (lf 8486322021408760414342) (lf 7084306412609045069848) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 55531042086981) (lf 950352990869733412) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258149) (lf 8707628904894762926116) (lf 7047258149) (lf 7047258149)) (lf 3293509))) (node (node (node (lf 92918464454791) (lf 864780748853870616) (lf 92918464454791) (lf 92918464454791)) (node (lf 12819161231) (lf 918821193724297246) (lf 12819161231) (lf 12819161231)) (node (lf 8707854109071898132620) (lf 7674485120582419595272) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438324303) (lf 9002857878166480322602) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14026940557) (lf 1080980471888609364) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974220161174) (lf 9371810782835944980538) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8117540287063797563540) (lf 7231862344203410636812) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007157) (lf 9002947960054632546364) (lf 2007157) (lf 2007157))) (node (node (lf 34636696870927) (lf 102264246042682) (lf 34636696870927) (lf 34636696870927)) (node (lf 35738356211743) (lf 1080987063925211232) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321741) (lf 6493992585651732906004) (lf 6510321741) (lf 6510321741)) (lf 141304291655872)) (node (node (lf 7046766629) (lf 819738703387082776) (lf 7046766629) (lf 7046766629)) (node (lf 13893181639) (lf 1044957720237375526) (lf 13893181639) (lf 13893181639)) (node (lf 7449944167) (lf 1153019372147982372) (lf 7449944167) (lf 7449944167)) (lf 3490139)))) (node (node (node (node (lf 7158066364012550996100) (lf 3244399) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044931881915957384) (lf 7822347312344609701912) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128107132035269) (lf 1098994319367241776) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404873) (lf 8781713118765142343716) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624254603) (lf 89620801847326) (lf 13624254603) (lf 13624254603)) (node (lf 16174686353) (lf 9371783751342576058408) (lf 16174686353) (lf 16174686353)) (node (lf 53331750412361) (lf 7674611221371986198536) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946281) (lf 7674692308155511570480) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295408773) (lf 756688309945958424) (lf 14295408773) (lf 14295408773)) (node (lf 8120705065) (lf 918839885153534016) (lf 8120705065) (lf 8120705065)) (node (lf 2023623) (lf 6567833600744187363340) (lf 2023623) (lf 2023623)) (node (lf 16577880247) (lf 1153049061915164752) (lf 16577880247) (lf 16577880247))) (node (node (lf 1008911880251703440) (lf 1080976070419546188) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 17114325175) (lf 950340894631034892) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457348696) (lf 1153018271562596372) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359007))) (node (node (node (lf 10000375941) (lf 3359103) (lf 10000375941) (lf 10000375941)) (node (lf 7315365931) (lf 1143997876692549656) (lf 7315365931) (lf 7315365931)) (node (lf 13758980235) (lf 1062952873400983612) (lf 13758980235) (lf 13758980235)) (node (lf 7449960491) (lf 1153024869840420902) (lf 7449960491) (lf 7449960491))) (node (node (lf 1215988393071165446) (lf 107214866939962) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 958515) (lf 927833890537193512) (lf 958515) (lf 958515)) (node (lf 132505178595473) (lf 8781496930589865377800) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419363537) (lf 1153035865627951152) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10268893333) (lf 900806796556959774) (lf 10268893333) (lf 10268893333)) (node (lf 138001394393259) (lf 105561438748736) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564368537) (lf 7231970430594467725324) (lf 14564368537) (lf 14564368537)) (lf 1144052310303654074)) (node (node (lf 10846928731713944436742) (lf 139647641436284) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 17248559293) (lf 140751649472524) (lf 17248559293) (lf 17248559293)) (node (lf 1892515) (lf 1153055654958497812) (lf 1892515) (lf 1892515)) (lf 3391803))) (node (node (node (lf 11208351879) (lf 107215269789760) (lf 11208351879) (lf 11208351879)) (node (lf 12819243175) (lf 837756400163045406) (lf 12819243175) (lf 12819243175)) (node (lf 130306155323589) (lf 140753864646772) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016824881924623630630988) (lf 9002803834970951778346) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9731956877) (lf 109964249989192) (lf 9731956877) (lf 9731956877)) (node (lf 7852040213) (lf 954863184614424630) (lf 7852040213) (lf 7852040213)) (node (lf 679955) (lf 6493920523659648335884) (lf 679955) (lf 679955)) (node (lf 9445818464107209818288) (lf 7231979464182001549372) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1548443) (lf 1080956279210246184) (lf 1548443) (lf 1548443)) (node (lf 8389107771) (lf 8855446073854818779212) (lf 8389107771) (lf 8389107771)) (node (lf 1827019) (lf 1153051256375050252) (lf 1827019) (lf 1827019)) (lf 141304358953199)) (node (node (lf 22542605918217) (lf 8264898033328603856920) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747322053) (lf 950357388916310052) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 6567833613938326896676) (lf 6778560549) (lf 6778560549)) (lf 3490121))) (node (node (node (lf 110511187435657) (lf 927848735823216664) (lf 110511187435657) (lf 110511187435657)) (node (lf 1071961176731369638) (lf 8855392005370522796062) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 61028331806735) (lf 7674512142180183867400) (lf 61028331806735) (lf 61028331806735)) (node (lf 13503521126143666995278) (lf 8560172049193664806954) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 114910844559497) (lf 1144030864524427348) (lf 114910844559497) (lf 114910844559497)) (node (lf 532535) (lf 9371864826031473524794) (lf 532535) (lf 532535)) (node (lf 974937) (lf 8781388846397831544844) (lf 974937) (lf 974937)) (node (lf 8389599349) (lf 8781713131959281877052) (lf 8389599349) (lf 8389599349))) (node (node (lf 10551960982613777399822) (lf 918839886764146752) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823216705567) (lf 1144037459111116896) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369933) (lf 8707601874500905631764) (lf 8389369933) (lf 8389369933)) (lf 3187075)) (node (node (lf 57727649128457) (lf 837753101628162072) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893165191) (lf 950357389318963242) (lf 13893165191) (lf 13893165191)) (node (lf 16040927463) (lf 8560136017098110894116) (lf 16040927463) (lf 16040927463)) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p26407 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21043f7850a98ef1c7439085cc904b138463b47cf8aa63f62265c593099615042d347cd8f9e1f323f2c8250fc940263a98fdd0b3d3f9e21a8fe6a00f13942b84fe787220d3c1a882ab1fad200e25f84928f3f1f1c3e58841100a1e7c4018fe702f93f567ea8125100e05f43d2c7cf0f49401616d8df68f3b20bc3ce50038b063fda800c839106e1d227ffc7c70f962104402879f100605f42a5859e9ffb1cdc39a85cc9fbf139439a86f48f471e8c7ef83ae9ff7165c39c839b0ed93fe6066848e89f313842c284f89fef138427c44f587be13d27fac0b30b1212cc21d84729fe715e42c587c70ff620d41d785a10d5e1d227f8c5e10ccd3fbe21b84789fdb138427a4feb900a200a047c1251f9902360468009011d3fa639c836c9fcf14042cf4fe58d2a1a5c2e64fe38e5e0d6c3a34fe18d0a1a2c2e64fcb86ca3f2a41fc58f107d3f0e1af8746907f167c3fd88410f3e20fc7e142a78b1e0a9a7efc8050f953f763fd8fdb908220fa7ecc58f0e360e043a94fd78452173217ec1d305f93f56299859e9fa70de42c882a78af23eec7e2883709fe20e43fe859e823705243978591024e0a9c1bd832f0f7e20e43d0817c822f046c08b801e9fa33d5c3a34fcf907220da7e3c52d09ba15d47e34fcd8b220dcc0a4817c9f8f04547e347ed8fda201441d87469f971d1c7ab8f409f9313742948fc789de1fa47a04fc58b1e1cb47dd8753106e20e44214fc382fa14243a94fc187321d9a7dfc7470b3e3d5e7ab88369f7b20143d14fbb8e5a1d1a7dcc53d0b0e13da7dbc58507be13da3d3c06f0c131e9c41887868c0f182430385249f6b1ce47d9c7230ecd3ec62f0862e882f179420b8632991717843344c7f8bd219b2051c0a30ae106ee0dd8c8b059a32e40dd8c8b05a631fa7d7c5c10ccd3eb636485e10c06082c3174783835a1e0a7d5c1ad0dde0aca3ebc7f90fad3ea622e846f0ae13e9e2f4870698ff059463f4fa588b615c27c4c09d1f113e8e1fd801e9f4314f42924f5f808e3d7a7cfc7b9102720a44094f9d8c82199a0acc15902ae007a7cdc6b50ccd1e4e41987928f031e040034f998bda199a7c1c6a70c29331e663829287db0f2423683ec9ef30f1c2ee84eb07b93cee0d38f3a88d311a422c85709eeb15ac23b41b9834e179c0dc4ccd8bda33260d381b8996b0f241f641b3834e01040d94cad8be206d60d381b48f57069c7ba478382121b9a0e0c8310f4d06ee0e081bb1969071e3c187aa8377069c15e82bf18fe333402285f1037507060e08cad034e071c63f8045021206ec2d985ed056a332411a824b1ef2327a7b9c6651997190c3228570998f1e9c41887b683ab173400f81d50b9a007c3928c95826a0bea0e3c1c7193e069c64a85b10b6617c466682dd19720cdc15a8017045932560d381bb0016003464a82b50b8208b264ac1a7037601040888337068e32e416e8ccd1336161c0b94c6f834e17c437781bb001a0aca31cc6ef0e0d071e0e08cad034e08cc6378041037617b411a8cc88383069c7c18c7f057a3dcc16b81c7196a327c66681d90406084437781a50be2325466381bb0bf6003402086e7056631bc19282e1038218e4662c7a90f6720cc3d941c7836e33140d381b5038e06ca31cc095044a18e431f863d1996332435c86669f2f1b343334f9582a20d3a7c9c5f11f1f069c7c74f91834e06ea7c7c04103753e361e480490be60fa23b0c7610ef53e2e1e480490be60faa7c4c64704593e1e0d181c09f0b069c2f381b49f07069c0228f83199217b40dd4f839f06058c6374f83834e09047b98c9e88f7145417d447588f6156423a4f819eb205ca7bfc53d18ef161c27c47d58f2a1dfe41487d48dcf1bbc15a41c7808a31fc0208c6f004200341e381a70b66173c2f385ed0be2331c6648ccd08a213ac1ee87d10efe1e9c40481c70482327a0e3c25d04b6095c6658c77192a18ec2fb8055034616b40e386e705c20acc65a4f7d834e06ca0dbc1a7009217cc0db4f7b8ca202941164f7782121bbc19b82b49ee73dcc7bb8c7e9ef30cdc65c4f77859e0af416b8cb9196a333419b8f758be21bbc15a800d03753dce02281bb0b6617c466682d1057e32e465a833702120ad2337c6470cd919ae33585b10cdd3dc60d2805503853dbe420879e934f17fc316499b8dde1c2a4c8c9911336129c24c89a69323266c4cb849d13213db6186832313d505360d6814d02a20ad27b5c9ad0e0626ea3eec7dd081a3c5a4cdc99b133e12844c74f6980a217ec0e14f67962a0c4c50a414f829e3d9605285709ec71bbc7aac5e30e091f763938cd68c6f20943ee46358c6e16bc31a44238b2a3d5220bc423082e14927b0c6490d3510d639e873b0b9910be21a8511085d3d7e1e484f30bde0fb27aec1a70be606ea324c64b0c9215c27adc54302893d660a6814f003d1fa63fe861d90721fa230dc61d0b52186a7abc8390ff91d662cb85250eb215c2282c5090a0a1d4a7aac3f709253d4e39c87689ea310ec2384f4f8e721bcc15a434d8ea61e8c4028846867b0cf4051822c86970d342b7834a9e9b17dc31f867e9e9704b40a981869e93020c2184f47878e12ac25483d89e8b0ddc04f4f438d4a1a8477d4f418b1614a42ba859e9e7f3cfc189830315a13cfe50482ff13e9027e093817c8137026c04f85709e7b17142d88f3b808a06ea79cc1090565) (q (ReplayFast.packedGroup 6 0x43bc6f08cf1047a3722877d0ef19de09246e650f3845e091c1218e72a1e308dc11d8ea2a1df08cc1188cf4a1db08bc1228d1aa1d73a9c696823d1cbd43a602290e78be23e42872c5490b3d109e2bd84ee8837109c20d8524a1c715d427750e18be21c2a86dc23704863982802d0db21c2401476a50e1858a0b2470350db9c4e436c78350df8bda3e4286ec54b0a920d3286dc2c11db943660a890a4a1af132408150d59f9e1e827aec2951eb9434e050801ea1a3036424a50cf8c8e3e62866c4bb0d261b82865c723218143263488768813f027c3fd50c79e720acc0b990c5802e003405b50c3879a15c2860c6910ed542fe1c490bd8d223d4a85dc36b21730a741c383c2a16f15d42ce50b58e063f0a859c38f0d321daa858c1c9192a0bcc154801ea15f1bfc85150ad82920dfc399883ea157072410c46238c4618a42e641cb8396085a854c5e9214f19042e64fc38e5e3f0a7c0c00b1f01429639c834e9f0316240578f80a1471cb438987430e521a7c3a850a184520d4284fc5890ae1427614a83c2a13717ac1f450998e5e1fc284bcfeb0b3d42563768706a1271ce43b650918a3e10ca847c3f7091942362c284f909ee1bdc1e78838a0db195c8368452a11710e43f850878992421a844c56d08ed20ce02185ef07d503561f8883281a3061c06880d5003d421e05984769ea312c47a85085872a1db2841c693100542062888521028941fe2f98cb490031f94400507d893620ca83dc37b029240d283cc6410cd141de02d8218a0eb1a643bd507380860fa2838c693091941be04c80b6882b1f6c20a506d8a9e1d0a835c57d022a1c0c27750698e460e843b6506780ae021a832c3a320c71ce43b350618a9e1d4282fc5530b1d209e11383508f9f026c05b409f9ede3f6c3e7809e8d0f14ec413444188821a1c246505d8e5a1c4c3a84f0987223c2282dc5bb0e09416601b80b70022021a82bc73320ab1c4c2c7505387a2412217ac71305e941462f48666a09f10f42b84823826a208a826c6930921412e3968742a09315d437e8f410fd31fa427648318aea20c2823c5bb0e0d04b6096801ea08b1c4c821c72d0b1d410629985a2a07f17bc1f4470f88761232384c70f0b661c22418c59d0ffa1874418503d8b3a1fa4277501f825a043a3fac0070fe93ffe39187669f9717941f44fc983920bea64ac1cf192920e641c87289edb1bdc27d4f698efa402a7aec1c9043d21060248f5c9073141c209483388721202418c70109dd20be02383e88197032c1c9482d83920bca22ac4550ae120a602e8524904f16042d34823825e007a0bdc58d02f520862bc8fca9037162c7ff479f8b161e7a40cc149203d205e2ba8fc8901b01047ae48038b2a200a402c31f1ed91d4e0f68f6882ff16440bf41bf834606fa2d1c58b0b45070e0d181c2844b069411243d9878e0f621edc3c707b50f761e383dc8907163424144ef89ba13ba276c4dd09d916862c585a08b1f163c3a941818b2206023aac58f0ea91d462c78750890f163424344818b1a1202242c58d0909155640285548fbf20143ef478b90521e2a3f9c8330fe51e0641987808fa720cc3e9480b90662062404c82f10591ba641c86e88f3720e43cd41079072041a3f0c8390fc11fc642087f08f7b21043de47c58f8a208a3fcc7c5102d1f663e287d88fcf1fe43f347998ff21e623c6c7f90f191f0e41087c28b5b20c42d647f79062206a3cbc8310f2d1ba641386e88b5b20242d647f5901a16b23f9c80b0b5915563fb85548fe31fcc2aa479b8fea1552285c7f10a15041e3cd8106a0771c4c80ec7330292407281cc5fb038b068c0e250378bc61c1a81ac12702fb16440be459d8b161672819c017056913d629e858509e91d5e2c787569e8b16447a24fb989c23ee27bcc0331ef1406e2f8899a8dcf06b43734f538b2e3d4a7a7c1ad1e9d0f9e1e483e687d70f241f546f589ca1bd219ec1ab0679043e273810e83af06a40eb45a78b26169a27dc4e109f513de27084f6888b0f3422243e987920fa2247c595091d10061e58400845b06ac11644918b2a1242246c5950919124e2ca8492892b165424a476d8b2e1db23b4c5970ed10ad60d682b4856f06b415b42b3835a0aca157c1ad055d0ac60d682b09e7306b479c47678b2e1d9a3b5c5970ed50e4e1c9901a9fbf1c747ef4f8983563e227bdc1ab1ef53d2e2cc8f4aa06304cc1ce81878b32061a817c4a90cae3c920bdc17b0aa2120a816c037010940ae2f187050b7618ba814c5e70c613f062cb87391f81167e2c5859ea03f049480f502790561ca2812c591024a05f27fcc7c7075d1f6e41787da907f20fc28084ff06993fbe32a8fee9f6716641fb84b91ff11e162cc83a11f65001e00387f90f093f562c88fd4813f16441c0809ea017165c8055023840232423f1c8410fc513d627084f49f6f13847db5021896e108a80fc72f0e2640761bf834d8b1e0d3280dc599026605540c34fb58e46165c7da5019887615c27dac3951f6940563969014a02f0d6c39790158dfe3efa7dacfb50e721db4809c6910ef9402605a817285eb162c2bc872d20110bce179852305e920de3fe8839106e404639786ff1f850d361a6817ca01f156c2ae834ea01b137437e84eea0170e547da4fbf8b1614c42bc8fbe9eff13847bf47bf90721efa7ecc037016d1a5634a8c768fdf) (ReplayFast.packedGroup 6 0x14b48354f77835a3dda8dec53b23793ef63968379107d1f0619787c10f7e3ef442191d0a233124c24883ff22313f86390871d1ffa3f843b44fa189c23e823f8cf6f0b221cbc7e681490a061fc28f7c05d083210028ecc3c90b8e16d42c391d8a3db10e48b551eb86b643ea8efc3c9079616f42da853d23bd479e8f382d11e020b5470051e991d223b432d890ea3cf38841668f00a3cb1c0437f88fca3ab170c2da91d50cce478e1e483cd0b1202cc264847289df1c0c27748e98cba196447451d58b124752852c36b02a20e24852515b8b0e456a8f0c53b0b023fb28efc42b085a020431751dd8dfa3cc28edc3c90b8e16d429f91d98e0e3fb28ebc73f0ae120de2bc8837100147561e483cd016611e278dcf191d6e1a8c78d48318a6220c28e9d135057636028e4c20f19913aae7558902a2a3133c8e4514fa2a2453a8e8c149239f0dfc8e6c58f239714240be41af835e4504128914c86870d0c2b851c38e46470a8adc53f22b547261e483cb00fe150c21651c7842246ca8e2c58709ed470e0958524a38304cc17d48e391de238c1e88900a37f027411651bd8b0213da3a5c1c907220bea1f5c4f307d51d163a285490e9546ee2a485531fa946d6424875497c746d45f18c0304862f625f1c23117c546d660b8bdd046e2ff262ec3871f1130762f1863297f3002400880b697ef46d45fb824304a230725fbcbdd04962fa21f6c0430bd60fb25f2cbef1896090c61146898d1e1a242e64bd588be3e325cec1c905f12e5e62e8c4b04a22fba5c6c1ad03560d4a329c6530b991d4e0d1875297172e2c3698bf917de077c5ce4b8b971a2f545f281ed17152e365fb8b8d03c22e5a5fbc1df03f22fda8dcc05b010946de0d5822d0b86007a5f1c22f17c546d66208c17048e2f8a608cc4b182208fc62e4ccd808233328d9c5e72363010466451af982208e45e051ada35a2eb45da8243174546b68d68bdd04922f8a8d6c245049e305a8d5cc23178208cc60851a9829240928d3c5970b261dda8d1c5e7234546960b28144a347084c8cac03b19910836106919494b30dd452c51a18b7219a28cfc5970b261b343bc519d8d920a8a302c60503ad3ec63628fb0a33710a404451998c06075a8cbc37312f546563018bf380b6075a5c8d19517e62e440ef8bdca32b46540ed81e5171546565c681f117a9464e23f8f4ca323100c22384d0948b165c2c987789487165c2cc8a430b2e16648c88a4506fe2aaa8c8c5970b320dcc1ba8a4ea31f01448c0518d85ca3e1a8c5c0510389462635391878bee185a8c2c0552301460e02d801e8dd301540df450b8dd2142a521ca9d14862a7e1bc8a9ea30317f40e1517f8132036a8bec0550bf6070a85bc529216d45ee3c587b8a2f3070c8bbc61722eb1fe43d8517380ae036a8b8c2cf05a638123eac02f07b21f54055516f8bda19b28b6c7d90f1d45ae1f8849f09052d6606c8392969b2d345a3849f16b12d1625484a309562d125a6c49b094a2d328b4c68d07fa12328b3c585087612c433183e308e1211e21285e5007a0faa422c52f093e1672400c52f22451f9629785a289fb128c33a84fd0ea213fc283859d1002120227ec845108e1f947f5848109fa16728b2cd211bc2094c7515163807a179421283e8a2c3191c2f68668a2bf0c0418189e293ab0c64182831b13a94576182831b13e1456e08e84f6a2b310245a35155a2aa3aa46f7824f1a5d455e6f6824f1a5945568aa8e07048a352a8aac2430492340a8a9d1531bfe350c1228ea0a2a7454c694824319f5454e12782491bd145168a28ddd1a3a093c73c5145a28a08f411b8d02a28b45147035151a2a237f411c8d40a2a308f411b8cf8a29f39bc689824f1ba545068a791411a1a08ec67a5141848245028a7cd451c0208e4739514da29a08f41278dd6a29b345c11b8cfca297090477951498d663ec2755c9070c1e236a6f1cde31d5638241258df89d57090c1238ee09bc7378c75582511d35451e0188035005a339281ec529207945166a582391cf1450e6fe8d41048a3a7a8a0c2531b9944fe74c82bf057a0aec7668d9f21d237ba89ecd011c4209346f6513b859236fa89ccdef1a0609347115137841e3df26e5cdcb226e3a541178df2a26f08d411d8dde9b97399472782471b9544d689a8df505ae35e289ac2d505a63692899d13319e608bc68f5133847208cc6ef51319a16393c1228dcaa25f17b40da512d8aee1672895c26d043544a6022804909ed449e2c38feca1bb049c38a85310702437404fc09f0b3d4496310868f0dc1448e2bc859ca2431a647a9511f8dde3e9a88ec7070bde13da219c62b0865446e26c8fb709ad4466221801ea22f124c24885210ada061a7dbc53d1f6d44563228444a22714f42195111807e010c27b510f8bc2086a064cc770ed5031e06380c9003d443602090dea2171cbc3a351099ffa1a563b386950ed1441e299859ea20b145429084308e17170438550f5810243d21afc275030d046e1af811aa03f1c0c40b415382a6407a881c1991259440612282531b3543fe30b806f21fb1e3440a4131893610e4242412d826204b287dc6570e5e1d223f6c6ff0e5e0d7c7df45558aaa20ea277c7ed09dd43e669682391cbd43de32e8748a1eb18ac267842ea1df43bc87b90f51ca2093c68450f7845e09141218d0ca1eb08dc11c8d20a1df))) (q (q (ReplayFast.packedGroup 6 0x1c8c8424047808e0faa971c28f075d4b863cf83ae8fcb1fec3f247c58f8a1ec254fc373153d41f61f887e50ff61f8c83e4ab7863e2ada84bd0970f954b7e0228f7c903b202c40e52dd8c561dea96dc1e5231d3dfe82a8f7ea5b30fdc5c852d7835a06ac1a55241808a4902841c0cf21051dbe39487130edd4b561cc8f52a5a717ac2f48feca5a30c144f552cf8bd6199a966d0d50e914b2e307861115494b262dc8666a58f404456352c58b8a199a3d1c3690f454b0e1b08748a52b15f494a49e9860a27a27eac5791fa94b06575903b164513b637e84eca0db15fc8364cc5998a089295fc4c908e94a1e391839f250d4af61f184faa5771ce49545221a4421ff295cc28b051e257a04dc09b08891e8e32c874482fb1e8c0be40d589320352906d20d12424ade0e48723073e0bea956c7fb255a0d3295ac5170ae14ace1f187eaa56315f47f152af8732436220ac4150ffd4ab62a5859ea55715e42cf52a98d224a6a953c4cf0dc54a962cd8fb489db129c276529f8d6a424a940cfb50eed1dbe18c8aaa8af70c144b344ed8af60f4430784ec863f0c7c0cb876ea3e74a942b851038722072414c82848fd731dc24e45358e460e5484943e78bd60f9a276c53509d90c7e8f99103130a1fac18f895c8fd747cc88189850fd61dbc7e4830912d547ce0c9876ea1ef04ac0418f5a96e315fc1b390f6907315fc7f147eb8ede1fac0c989b323e626d2415c6ff0e022dc23f5d1030ede064c4c2476fa2064a7c94041c7838e1e5225ac541096a169a31bc723073e1dba276c4ed0fd6187431b882b10714a9639c8f6506a219463288444a54710d42b852a1833624ba94fc315253d47ce1bc91f2a53f0c6c0cd8924a17b0e6485e4fa387963e8a910cfcf0e8944461b39220a00714ec8889002a53b1e4c3c4529b8e460e7c3b652998e460e7c860476f8ede430294bc6930db94a5608a84eea5271c8c1cf876aa52308bc703528f8bc218b2916c57f24594a363a980510f4d4a0e2ad9282a0031bf43a347c98f92154c800528b815a02c441152898ada05ca943c76720261db2812c39105092cde7b78fdb2049108e25c8422960f2cdc5778379160d2cde1b9837f166d4a068819280a50b16dc2e48706a50715bc0b950478b5e411a940c3150636281293fc6ff0e022dd2303c60703ad46862d791a0a3af171c2e183cd23ad49f62da85bd0c5949961079264a20706548814c3197de2f4c1638c30a0ff012483f4429885218d293dc04521bd41de08482b4a07f41dc03c8220a00714ec801903f237949e67bd8570a4ef090c7114ae58c8e08b2564cac906fe0dec5724ac9960e0e045645275a21a05ca7e5c5130a2a0be220fc41f1f9549ce2f98f3a9e571ac479552718a26145417b526f8dda1cfa936c3fb00f210c2935c5b10b821c1a934d0991f4d278618c89e0a4cf1bb439f85b12129021602b80849fff0e347ff52658be246c2931c2f305f604bc15a526183a20bea92fc69909ad440e0ce9102a4bb1cbc3968b0ca4b71c8c3b55259a0f627c292bc50f0ae149562cb8f7b013a15c439b822ca4a7072413e52518dde489a927c5e90bd613ea84cc5b30b8219925a7c591213114ae2958535169d49360cc894ca43b126c8965215a42a189c3108fe6a42b072490a921d0431492e04e80b6a4930da47df5247833224d2922c6ff2485485690881c91fda0bcc10c82ab0be64854344827ea48719741b48744a48317c4664521b8b0e3dfc90d523f8bd21c1291ece791cc2090c6ee523b871e3b9291cc199128d48de89b8e06a2070c6c88152358e26407288ec587104b4474412523381420a12918c0d7003d249e2528926a45f0da47dd521d8be2487283bd077044148ae29885772455411682288349fc33f84860522d8e5e48b223dc51308f541de83b8086a417482c743505786fe415a916c36121ed432e1c687712195412e37e865d209547d625b91f4a4571c043f45225a45648940c98986a4574894503c31b140d48960ca9224a453016c04447e9894a0f443f4859ca44f17c438350459fb6411290fc5710c92487a7b2c5970e723d941a852258636066449752238cba0da478152218cba1d1290fc6990889487684a870705560d3a90dcf8d09f548662528996a3a314fc8e85217a3e2010401b8220a42b06ac0eac229044e0752909d1bb0b1d484628985150e954076092901ca41f3f3c1b286ff0e8d4836148891ea0ab046408f801ea04b41542a990249daf196c732c65d16150cae6f590871cb50ca637f870116590c9e1938e7b1dae0cac7704327865239cc1938e6486530cb41948ed0a4171c9c7445209845a16c47c8520784c6097c3b6520584b2095c17d52039a5a13ac66f52018252043a8ffce9d1bca094475951fd99d233641238cdea3f7146427282b505f147e674e8ea709d636528fbc3fb00c93f0602b8037011112761cc8fc12026424a03ac4a9093a2692039c073000201d28fac693211d47ce389857f0dfe0d947e25099829242627e4c39f0e4604ac7e451f1844e02da8e8c11d10491c2e2d8870a9723033c34c849297172e2c5c850fb8afe43ea829c52f20a520863818820969b191c3344b45968a2d3281ec575207945c6323916ea1e30b5c8b85087845e43c2824c5292091137e2c49086820f137c08343eb8bde0faa8a4c5ff229144de01d9136a0d7) (ReplayFast.packedGroup 6 0x1ff47e7859b213a1274388871d15da17e4194924285ef14c460887fd1f9e15342c88af518aa0e4417b8b2d24560c6458b90f715510bde0958aed0e3e0aac17b45918a6230443fe8fcf248a15365908b230af21bfc91743ef8a6230443ff88090ffa3f3c3f087fb1ede166c912877d0b2215e44bf84a90cae2b2c5748ac70e8641b40938715061a154c2a683cf153a40d43f7915b07de2b32565c59b0e720e64335876924be40ba2fcc59115962c6409385f898ab2d0c86e8ad298234aac2cf857716412bb629f911c940f138c8614967847a3982418c36502d23c1a3eec49f1e110f7e18a83de8e8b138432a84691eda1d121efc53107be4aac49087dd0326262a3eec9210a620f7c955868a8ea3496c4be468588f211d421d84d889bb377471182411a050f967808e77046a3a9a1efc3df0d0a064c3fe8fcf12ce162449087510fba0f9419484dd165a15e450344dd92e213744c543e58e46165c095858909c2474429f915b023a476c1f183e5208e447429290950b921bbc4188f5900c60be2418c5970ae210ec8f790808fbb0f7c34287fd0c3a1fec7ed8967124214c42cd87770fba1c241948aed21c60b3c1b68f068fbb474429f811d223a0c6438f86ef0fba2a7482b8aaa8fbb04ac5ce475187be1a140c9892102ba1d442cb87dd06523da44c547dda3a2456c1f1909520311d46490816902ba0f7c342859b0eee1d4438483291e0e3da43b7c35d15e91d4605791d122b649ac933846d045a304480c43df92ce24842cd8fb502a20f7c34281930ffe20243fe8fcf0c3a1fec7ed89210a62166c3bb875124b631547a4870906521dbc3ee811121c620c45968b2f0af2428a3b7d2cb0edd3d262c4853123a204747a486f702e6183c1ab8b3b25e62cf262ac19324b605440b1816918aa4bc292dc4ab130d1d46490815107be1a140c987fd1f9e18744b3858924b61d44384832925ea05cc1ab83190fba2aa49798aaaa5eb248419481930a62044487189828fbb166c3bb8d6118be31840a8858902e636fc15e82d31dba389c19b833b1d1a08cc1208ecd1e6a083c10884690fba3cc2979c5791f751d460a8812b0b12474429f811d0dee44740b9871f06ae1d4418c874b1551496e2cd87770326058c0b4925b25e31c241948f07059e36fa92dc1510b12474429f915b23b63154935911d07c6116c230849f0b92496c4c04aed965e415c57652c38bde11e2900c2a924010f7e342819312420f7c4c5508d86322a72503cfc315d90f7e49089670d0a064c1ef8329140e4a947b4c685032624841b48fbf0e5e25c2503c9210ffa3f3c342819307be0ca41b487518af23eec4c643dfa2b60f7c4be46858d0a2484345c31b14151a163fe8fcf0af240443a8859b1242259c84686850d3a1df4961468582ea166c490819f12ce1d448468a071ed10fae8058739072a4b5c1f586b5069e1a2c342847505560f8c2e64f699ed22bc2503c5790ffa3f3c2cd92870e5615ac96384de8ea315e40ba859b1242067c3ff88090ffa3f3c3fd8fdb0a621d34389872d0eee1d4433890af140e1ff47e784c9258e1b7c15089d6a58f19541b48748a587402c202508d863628327f7c72b250d3d263ed88090a7e4232574c6f70dfa474457644dd8e5e15e43fe8fcf0ff6137437e9049169e1d0c1e78fee8967033c25989fb88761242202c31b13f50fbe1f785310dfa412439483cf080a183457485431e91492639792478af24aac7ab874898ab1624270915b23a20f8c230845b212a31542b852158e5e1964961496792420c6c4b38193062a4b4285fc3151315259e18a8966a13b0c149634967860a24844b350198b1213847d2915aa00f0d9c7df492183320654490831b12661cb437f924893e70e1414e92d70392485415482f293d313842ca843b096245a480345f98a624aac3ff88090ffa18743fd86fd0bf1248618d81951242491a4f0c5952031248649081950ee2278485f853113e615e495587fd1f9e40444f449f3860a27da2fcc30d0bf21ca24f0d0cb1243065449092f1063628e486e89f30b361dcc51b872d0dfe3efc1ab909d13c126e60cc89b8a5e30c6c4908195033214c449a89330af24aac37f87fb0ffa1ffc7ed8fcf1012428a918c3c10441034e0699230a5df16242b6815d08f143660e982848bf315e429884dd201a41243f780330baa17e420290b18c2e0f647b2c7d31021325686c82ab0e720fac391858902a20d445c6859709c23d942b883cd04de0bec28a813520aa4472490c19503320c6c64a8305124132560cc8195063614c497892ab0ffa3f3c30e857925de0dac1c486ff0632247c64a9243125132563918c950e72213c0a88b8d0b1242c4088900d125613847b29054a16316240a88b8d02e602d405790b0a5e306540cc831b12654bbe0ca81990a620c6c491893325d64aaa976c5a325d71ff47e792a2a11f10ec257908ea54715e4808509d8716427292dc59522d21daa8b3c69924b5401e8b392a28ed7173421a9006871b1c8c1c6876a900703dc07a86e287fb0ff44015289a51211ca841c3f72105187e30f842e882b127c20a8844906320c459452e9873e481c17d41bd837a19c4140482782b2209c00f42fd87220bf2566caed06f62b32973c1c9042d4b960a88b8c93af0c6c18c89d6a10b3df40db811f09f540960e4902493e30c2419089f087d7)) (q (ReplayFast.packedGroup 6 0x4592555c24b15552b566f58cfd04923802566c3a7062a3cfa565cdbf05a6389a563c4e109ca1c32243c7230ed9121624384850a0e418251fc5e3208e18ca511c11507b52856006800b066e27a611685c10569211601185d108a220de20683d889df13bc27f8fc482ff0de47ed8f6f02fd206e2bc921487030e3c1c0415782ae4802295c5310a551fae06e8fc08fbb12ac41b4757829a431a3a2c57f23d5154e96784728aa346b42b8452782923f6c7b78733239d13f61bc867509650fae0938acc818f1a6409e409f818e0bdc04f8193032a0fac2cd877d201625bc17f898887d70fac0638739013e064c17b92a909f30bfc4b743eb85ee027c0ca81931311031e04f819503260bdc4de89bb0e5a26241f591d10dee031a26fc19311ad0fae41089ac82ff05fc0c085530a090f8e36886c508e9031e1b28fd2813f0bdc04f8a3b0626031c0cc809f09bd04f61cc9092818f235c04fc0c707c6066404f82f707d5031e1f18199027a027c17b80c70e7228245148f4110421fec2a98f6f1e8a4aa44fa40c7813e1ce42c481510b2e0f8c26480b3033204f450382f714120d9427c8165023e046406344f98e72165c27085710876288c442843d0af2281c2cd8fb7142a21143fe8fcf0e8a4acc23a43e38e1e04f62bc809f05ee441c3fe861d20d604f40cc83e309f2166c595877d060e402c56f44f98af2441c3fe861d20d61ce4595830725522b7a1f1c13d0332027c17b83e307d7166c3be900b1e7d0f8e09e80b30332027c17b84c906d20fac0b284c90166162439c81510af2441c3fe8fcf0b2e1d1423a83e309c215c4189843d0e72165c503859b11a21faa1f5c58902a21ce42cb8a0707d63cfa09ec579220e1ff430e906b013e0bdc2cd8175033e0dac1c489ad05ee0c0c64a896e813f04f4189809f103512ce7b78fdb0eaa1d5c2a991ca813f1f7409e8379013e05d42cd83a7033e0c4c2bc83651f7a1cb42a8882109f2289c27e8ff3143e3f6c3aa8671096513e609e83650b36027c1d3877905fe0de418982f709f20594772839113e913e67e986f706f213e451a8527051e13d41d7409f827a0c4c04f881b85ee28f204fc09f0fbb04f418982f7147513d61bc87c70f96206c7ed8feb21ca141204fc13d06260bdc3968821145204f41b28fd30dee0de40ba859b074e067c8f184c9062605442c482f709ea027c0b2859b110a1ddc50a89e91df2127c511409f89ea15e42cd84f9110a1ddc50a852713d2027c51187dd13e904f609e8a3f05ee2822555c24d19e91e8e38187a2947f04f40cc870f85ee24c209ec13d0e1e04f446bc2f713751e7617b89bc89030ccc17d41d5a1ce4af47c8413d890214cc17b857925561ff430e8fcf20d628fc0cc813d15962cba09ec1990a664aac3ff879d0ffa3f3c2bc812505ee2b1c088811f023204f4181831700ce2c6446c88d715aa07545554b1983322b2e39683690e92196459c4ac7968202cc2c4872d15962ce251fc1750b36067c1b5853325561ff47e7857909020bdc1c38317147d2b0e1e683c908f128fe3b983c3052a2b0c562865906d227ce3968748890327cc240870f8332137e17b8b3e890327cc0cc81510b120bdc14f848111a21c3c59344818a664aac3fe861d20d60a7c29992ab0ffe1e743fe8fcf0ff61f8c2bc91e3099202cc0cc81250b120bdc2cd8b4116561ddc1a6872d15a20e4456381651f6e4b1c58a84df0dbe0fc424f84370ce212024f9c2f7137616240a881750b36067c1b5853305ee4aac3fe861d20d628fc58c8173062e0dac0a8886d135a258408f89f2963305d42cd819f06d616240a8838725ae0a7438782f7163226a2596c2471c0d2c6617b853325561ff430e906b02ea166c0cf836b147e058c59687ff0f3a3f3c2bc8125062e42e41b48b1905ae3eec4de4b19827a2c646d54b2d893e26b47db89989633019c3688f5d12c128fe17b8a3e95d3139c27282b28e370d9c97140c78e722e341cc829f0d221c6c0638351050a089c8c14ad39fd64aaa563c15102e64b5c088811f023204f4033871b853e2b1a1c0c77121910d36299812507021c6c04f91bb0a960d32566c71b06992b2e0a8817306ae19643a44ac7818e040a51fc931137626f4563896e8e1f1a4c51f856b09621c3c8b483cb086a198c23885e50db92b1e2bc8533013d28fe2ca843b09624ad4387408381060f7a505c39121b23f9a38ac2431c311a2e8dd81250a621c4c59b92ac8bf3148417d459189724b62202c51f09250fbe020924a87bf150c882814485ef101417b83df12420c541f744279f6a28fa1f7c1110a62304459087fd0c3a0c6c505811d07de109c5964405862a14c495587fd1f9e0f7c490831b080a064c9228a02880b248417b85790a62044495587fd0c3a40342cd8175033e04744c141d587220a5c0e480c7042e0bcc10f827d0556179c0ea42f7862a248417b81930d1624841ef853118221ff47e7857905ee064c2a685910bf2064c91684048bf3404457545918b363ed42c8454d86364b421f7c6f723a20ca217bc1750b3624840cf83df062a0bdc4c5853125d6304217bc59b05ee1df4912854d131625fc1f78acb1f9242322a6c98b05ee48942988c110ffe20243fe8fcf0ff63f6c2bc90af13190bde2cd82f70a9a2bd424e8723060a2b4a2a6c2f70d3a1534954873912e115362bc85311822) (ReplayFast.packedGroup 6 0x121c46d88df202e2382243d1e1090e21fc297921d0ff615dc21c91350a8e168c3a38749831622823a3c7f11225168e0c5852f243a1ff47e790dd254622922a3d1e1090e21fc297921d0ffa3f3c43692a310dd121e43f91e12022218c43f913523c2404424f923306b20c942e1801b045a21fc24f852f0b46201c3e68759090e0a243a483af25320dc442b448790fe127c29785a30ffa3f3c3fd87e30d22006c00a82830172036c8b584870a9e151c43790c10e8e144c8ec8a928eb30e7c436830910ad1d2636b86cd112d121e34885bd002a06241d18749090e0a0c143829903ad1d262c48adf0e56052c24f852f0b461ff47e787fb0fc60f241e684e3079602e40c1916b0eb2151c2a2886f0e8e1d2437b865509f6058c5615233864a1ddc1ac836d0b86006c11685890792138c6258e791df2475c0ae92ef1a961b3c1198ea8a45f39e475482351e05404624f91e311da15e440087fd1f9e404447551e1a3c2239c8f18866a43f16148ed51e190ce241c18f818b113544d689a885ea37b14f48ec513591a6062c44982f70336233281ad1bd21d24782243c3a1090d14ee29d91d8a04f1d1c7e790268fd314a43f446838d060afc89a41af835e40d258ccb1905a2417a479c37511e5480690f850125561fec3fe87bd2401487e2bc835b0e5e0dcc0a48fcd0f421efc900cfcf065e0afc7f148f38e6619d43aa489787920f342c4847090ff23cc44b831b10fd23c67e792b0912f225c0cb88f0912f23cc17b8189112d47be3968820a3a714fc27b4a078b3205545034683a26a0af48e9468186d60d2a2d5c6810b561a0a8f5c373161942d66658ff0a08709c41e14dbf8af236fc85a44ffa55613fc8214827a5ca209a8f2c57108ae1f3a8e7c72325d1472e2808fcc9ff3149c7fc45558aaa43ea894d12921cd42a637190a90dc13f5e7eb8282906f00a441b5085995a4212359c5e10d66199a309c5d508121a941ec8f650c25472632086b90cd1107e230841ea387179483951bb8276009403850f78bee185c87b880e9f4b010c7d287ce80db013401485d9081601b46d2518d8a7e3fb28bbc1ed22ed1fae01b80f101321fac1348085211e02da8c1c1c1102a1e3c8c58619061e01c28bbc5fb081a00a42ec8c550ea6196c8bb51798bce3e3a8b6c03b1ef945a60f085fb00aa45e2423c847042a10948e8808c8c2b17ec02a8614a2cb01c43c4878f0fa61fe41ec865b0c2d322e3648c8a9447204440a8a230f1a01c28a6c5fb0c29451e01d91c8a28300f484d512d8b8217a41b6870d0b0e054466551078046113441b51058c3243f403850f783821d4a872c44d131d438e935866c9f8717b479d921a95cf17043364ae195c22d9417b8a790316268a570c19b134514b62969294908704ac3a5450590861e8439985051f99294e08e853f028925b64b68a5303362b82529c18b15ce294a325c64b08893cbe7e1883510763dbc7f58fcd0a024aaa78ac1491fa92b9e17b8ae68c7317c431c834a906f175441b4e7d82aa1ce41cd83508c2b070c8ba861499ab3354797840d1e29327e73e840d193d437617b831ea1933dec32380a30459431e0d681ab06a9430e27282b4a1734ae44a9828d130d423618f897e952747948464a8395062a4c3818a8095071bfc3808a8280db1f643c7806ca15f10343ea50a38b2e470a2bdc57b131142761208dc8a12f16bc9644f6b8e164142595cf6b0e022512194c329167e1c0c5955093883a0174200508d91f61c0c4895087835206ac1405081a4fe2e0c3818b72a0db165c3ad921e9bc3378487990871ca137866f08e01046a3732831ce0703ba38fa830cf070e4e3bf282fc2bf05aa37c280cc2111f0926b60848f39070a0ad24d5c0250ba6103427583db1eca18624c1c337056925164d69019130606344a282f713552b4e569883a935706744d550578a5e12949168f5722591f06399814906fe1f0217ac53105e9413e84b83aea0330c544d6479fa09e173227ac7c709ea1e7c7ed84ff20bd3d461ce90189beb3c0c7038993847639e2220c4b11ea211048b486630b99105629783f10829256e1c3822c8ca7138c27285650ace194a495c92b12b601a44c94da58896102c1ec44ad8d4211fc25642d98022002c04442c19bea0b6482b82db058236926fad0611bea38141658df09beb0b0c16e8df4a0c335e46bd82c51b01415e16c8da1059236ba16cc2df05b20b1c7695035a282453412a823f19dd021604280570312036a243c133090e15bc0c346338bca18ca817c6930dbd406609980d9201b052c0c34fc985a60aec6d34e3383be07c47194fc19f823f246c182c31bed3f2616c82c11b4d3f067038db1058e3b527deccc3081a3bba7b6c5ef20e53da639c87729e9345ec039435f873605548318f530a460d7a784c5d5081a01cc8b683d89b7f20ec7f590b69b5701346bec02300dd32562e885fb081e1aac30b4c558baa1d4c608c3d915ab1f4c3d44a238bbe1f4c5114aab95aa2aaa5c6c7390b2e47ca5a0d23304592cde0f1918c965f193c1164b19963237d41668ed296330ae415d8e0495bf16640a58a06890b1f8c7ed848481170cdc50a82b5002e4822019c05b040a022a015d147005633640198cf6805700ac0178d7c95ab2b5456f8243048a351256fcad51a56093c8b24ad584a2094c1238d2095572b545558cf104aa)))) (q (q (q (ReplayFast.packedGroup 6 0x233644e913717ad1af62eb81e10bf6185a329c6c90d7a194a457c6a50c2d227644e82df178a0b6c0b28c008e9310343a4489d913a23644668c0d113a13847b5489d913a30046048253115d23962b488dd8aae05ca46ccbfb048a2e9c0b482431801138e27284e30bc2429a466c6cd181d22fe026806e9167114460448af82d22e9a454c1410241229627284e706660ad2450c89d17ce08fc5eb489d84a208dc604489b979204ec5ca48998a1a495a449c7930155222e2fe91850f8a19fa441c05508fe22068c287af0f32030243fc40b089a255c315898e90fb08c46a2487b90f621f4684823f1a4121f612a82411ca121ee6958e5b047a3a8a43cc879048a09341198dd690f321e467e822f1a2d21e611a824719dd21c61b282a690af1b5c26d485588a23132425c5e9158d20fe2278c4e9013393479881ed19ad201e86e8b1a8feb1fd46a88f11089e3c4a402c40b21c91ffe77c82d11e4d1fd63fa8f25089a357a3fac44b08a235523f4cae116d51f763ee90f11af60b546d747e39b2204ec65247dda1e20b341688d8086870d141a147dba406349220cc3f90832424c2384759881a0f6a3a7c6c90cd513d61bc84f48e9300a462a474780523c22394c5d91b491ace2bb87e88b3f139c2cf4019803600621eec5df07b919e632086b2806700ec01940a5814a194233bd08714151876004903e83ab16140ea459f8a3647ea00cc0191f010bf639282fc8b030c544eb45738b02400a1eec03507b914e60a4857906b64b82243c1d305f5120e6c3823919bd10e609d8070882b16242c38cb48673010c1f6846d2226426a086c339021a1b9a1fac91f060625421f9c2c70596389a0f7c1ef03ba078c0f58de883df0fcc0f781f71c590fce6e081fd1b890fc63238c7e878b44ec6c143a9836a3df42d8800b04590d7e493892c82f733ac15f8ce082630b1c76d40bb82f604c405d819d03322484433417b86be05ec466819b10bd0d7e05d82f702610bd627191d682630f140c6835f026202ec17a8883064223321afc18f078904c61e2818d078a121c098818b10b50bd60c483c4826302ec1e4813105ea456c18d887885eb04c405d83c922b6062c3ac413186be04c41d483f105ea0f5e0c5894485eb281c39582f48753062c42f42f581761bf417a83a91f7d04c6098818b10e10d7e098858906be0f5c1f8c18b10dd0f5e43f80bb0a620f5c90e87fd1f9e15cc396904b16e223221ebc0bb0b1223b446388e507ab1cb437e900686bf2364477887f017614c490e87fd1f9e246c403911082631ce45038587017a171c05d85b50e0a4a942cd887f07920f2c0c483d5093604c428a852320ca3fec3be86710d7e1aec83e842b10aa0c3c456413190fe02ec39c8a070ae614c42cf87fb0fc64a941cd859b03120f5424d84390b8e16d438287ff10121d340aa85c3030e062c0b680b91cfa12741af826d0cda1c443be869d23da04c424183f307ea21bc4a2853120921bf440283d70e52185c40781c10fee460433e863b1c910f56457830f10f90f1605d83c5062a224a1e2c19510e60c6c05d417b862a02ea03fc07f1eb5051e05c910281ab07f40fb8c84817721b43a480bb10da121c45f819b013e241a05ec7390b2e0f342718151213d02ee436819311d621fc24388bf10da066c48388870a6602ec46f921d0ffa187444383c9122602f47dc906b11f502f61e4800f0b8e00742da87070b46048205dc3f111d6066c483849b0aee221c299884b078a06640c5921d11a622843fd81251ede1f8c7ed817b01aa02e405e80bb0ce210541ea83d3060e22cc29a89170cee19e41bc92130e2e1d3c41f81470fe910564438533243a1fec3f180d50ce21ffc3ed87fd0fc2234c1f8849b0aee10e420a8453082601a434f88a9121a440c56644878a72121c44087470a721f744838913090e21fc0a4857910ae221c8568fd5122e0dec43d48578792456c42b8dbf11f51d1e43f85390fba241c4868747122522060c688a08e8f128c2bc87470b4121ee86588b290af127c436915111bd21561e4887d10f6222c44084990dfa0f4478745398a72121c3ee884f8332219a29cc2f70a71201e48086fd1235200647b86fd121d1f760ce84868a73121c43f88010fba14e40ce889b100e126c42a91e31129201e1e4915b1132067444d8dbf114914e63ee880110fe21cc29c88550336478c44d8895114a4bac90e4801890e067443f87dd11362274251853125da22923eec18d090d1d66190884e890f44d418a84868b4714f4893452f8a86428a243c52f120e21fc24384a3093621b448691e311d5121e2978907090e46f447d8dbf122514be0cd886c8a57226c18f88e6890f14bc243913510fe168c3ac852b120e244c47d84a31b7d14ae2e385b50a5e44d4243877d0b461c1493e852b1d56242c8ee88f48a57171c2da852f10fe44d4243877d0b461d64382927d0a5623843078a931e6114ae43f9135090e14bc2d18759094614ac2bc859d0ffa3f3c5498fe28eb323744868903121e23dc24f90b70dfa23c43fe45a390fe168c46e890d1206243c24f872f0af2200490787fc8b4721fc2d1890711be244c25188010af21d1e3fe8fcf2429168e2c3832123b6220c43d87dd11151556397858d08721552297c52f2269151e7118d5f04723a2a243d135090e14be0cd8197109e0c844364487a26a) (ReplayFast.packedGroup 6 0x3d2e7a582b287431c8c1d091c09fc72ed4754439b873605541aa4fd588ae11942b846138bee184a7e8cfd125553f2634c80bb1fc93e7e41a89f29f37197432d8b749f0715ac2b6834e9f031c8c8594f5786f648ea5aec6e71e0d2d6e2ad856b08e529be13a810293b7125405d4485894612123ffc7ff1df20b341678e19248236d21ebc9db07ae29ba4edc9db16b60bdc5ae49db833625124ecc9db13b13c3e7878f571bfe095467d4f5784a2094c6a14f0f9aae386c1278efa9e1302941a1468d8b8a16dc7cd43fd8d1a0ff2771c1ad034e0b02767cce31b5a09046c541f99986381c0fc8efc9d57352c7818e7d848239e2733c58106260c444f14e5b8b023cfa728ce511cb6090c1228d489cb7455c7534e519c0a37b41248d009c5b0b7c74b4df399e6377c1268df29bd744cc8984de19aba0b2c69b4ddb83ce37226ebc0510bf643fa6e4ccc722f9259e5da8ea912ce34ba247c3cd091d371672c8d29047a3a826e0ce9d1a4a08f472a4dbf9f3e0a4a6d4c233049239c26d2c40d140d2ed65da8e7904923472564c68904fd2a2e91e8a8b25223aa2545d0db046237ba246c3cb079a123405d432b9bc20cac54582310496375a545cdeb047e3722195cde121e609441954a5b87960f3405d84bf20e10df65648a5114b60df4545448f8796123c05d4d1b998e071268bccc71f0d1a2634980bb0d11305e8758c171a9208cc73b4c17849208c468d4c0398060b3c15e8e8e9807365415c8d92976b08cc1188d4a90fb21f460b8bad047a2ff243ec87d180609245d4487d846608c45da487b90f6369468b823310f9345e6d28e730492345a6d2c24b049a08d46864c13982635da247c4bf091d2b8601d90de90f321e45704d8f846636266c982bf1b39360601d82051ef934ae6958d8f057a399a695c2d7057e3622684ce5f1a3609347444cef99de08cc1208d9a99df337c11a8ce899d73cec2d9907699c3301c50a8f90996b44a47f64ca5845e091468e4c5598aa37ba570cae1194a094c84e4ca599e208ec6844c2d9a0208cc6ed4c1397fe08d46bf4be997d2304c5d149019f9224046c14c139826091c15d8c2c98270aec6094be9994a2fa41268bdc994b0aec1298c2c98ab398411c8d2e989b3b2c607c2531a5d2f7e15f8bde981b340c6f782331bb9270609d89c098170efc565cacb18130b5416b8d82980f16c42d99033045930161038f8485630ac415785c1002e08b2600c23b1b352ffe6c68d87048e35d25fdc233046a33b45f8d10d1b752f5e1449139048e09146af4bc58b5e416a5d3c3bf07763b2a390c15106a118be2f3862e8d2f1a5c390813c971f011483b85b3199127766fc89dd05aa0b4c77187831b5127766fc82bb1d9d276e4ed83d113b91d962b5876509292dc639c835495c321e46f58e5b047234aa3e5c3af0f8e1f2c27fcfdb1fd613fa561c28b12c10cf619e9278945728ac74b82bb1bd928ae16a82bf1bbd287e2ec802f07b11d9e3b686c10ecd18260358609231d224e4498788941708e411e8be0940f07b44ebc023251926ae2c289e092a3179c1088630924f02ec884869a8e6f01443a9840f004a1e9a064c7350e6e3f940644921a0a2199c2f68b18923f1f7483b8b18922f3b9448b8ed4923706a40d5827e922f0cb473c4901857a37da478c7091e0d23be7ab874291bb4b4c36d85e50bc63fb246cc53f104923362f6910e916717b42f487dc8aa7154c335485589ce430a271c4e310aa314a44ec24d187920fe5e78c5909d6313a329c1e722f9138e226883e875b17dc2e981fd0e4e3e0a0e2c5fd1f0d01c60e2889d17ae01c45fd88b3174e17b432941c5913a2f5c0e284e3119a303401d8cc9040a0eb415f8bfe919b139427090e0916705a40e24653849a30222facf650c2d138e0e2889d17ae05945e284e3174e010487382d71819138e44e8bd7108201c45fd8b8f09c6301c0e28165178a04ec0fd8c050e8e114460482d710963032271c89d17ae07140b28bc509c6081c44e8f8517ad138e0e283ad057a2ffa1d6c4e509ce146428d82b509020aca162c1c125b50716600807117f622745eb85690ace139427084e7058a0d441a982b305c20bb41c28bf1075a138c5d385f5022222a40228121171e064c0cb894505a2194c4c28c05207a102c0e248a989c2139c01d88a88beb30042b488dd09c701c45fd889d17ae44341258c088873146c286816302890b1660084e509ce0ad45ff889d17ae138416290e1181907160388bfb004610e460381e500a222745eb81a700de1e1c3c481c10fa6071496d85f50b52302c1ec84e3116510e60388bfb03ca014444e8bd709c240e43d7878d00de100c2068f8b180901c644e8bd700e232b44668b8f113a2f5c03890e9178a00940ec820304222fc460380510bf6194c602840d08721e1c0e081c505c20b8c6378bfe8ca722744208bd680e3233444e8bd7181a194c46c81d9040608445f88c070ba61c9c9398c070bf62e3c0288c050052103430c880f102a07043c681c5060601c246cc89d25be2f5a329c8cd171e2f14012889d17ae138428d850d0276051432981d9040608445f88c0700a217ec2e98727135630147c584032209194e4668b8f027622745eb81a70ace159427085170a3206dc60284eb13ba07a41008bf1180e179c130860304c6481c3298c0b092a28ac5138675143d)) (q (ReplayFast.packedGroup 6 0x169c14084bb22fd104e0cd81970ce6049438c89888247066c49e819b032e048a1f5c38b0c6e023a1c5c08f0336065c1c583eb0b1e0c84183896e87d742344c4438b833624f41c58321060e29521c5c197033624f482589d2811f0fac0c9838b08260a4429381490a6e15541b98125011e241448381cf063a1e841d287bf25322dfc3e0901d0b1a0a943888d4b25162e721f5c15b07150e9655b8ac087172a1c18a8a6486f706741bd9239082605240ca83a516fe0dfc39983eb07150dee0ce811b032a1f34293841321960dec7ab8ae286f70c7c1bd47cd832a273c54390cb061e29423a2c31f1339073e0a481ce8e330c7c960467394060c7c504458f92620c7c49445558a6e2ccc2a0c30715c514de19088068a4f300450b43d384c638fa1d2d0dd16ca2be491a8a1687173b941c58ae28237046c1e9819707490f4e08d81970326056e4ce831f1361046e0ad811b033a48e20adc11b07a6056a283c66b1f5e3c0a1e9c19d07a612d65b1831f16f90f4e1d383d3244a2dda1e9c3d308272be418f8b0287a706646228149133a0c7c2bf90fb0aaa20d47b7907b16da3e04571437b861e2b6a08dc37b0236066c1d2ca89207629e21bdc37b0236056c0cd83a5062627f45188a2d06e61d1477288351ede0e7c92c43a595f2285c1b98ee5060e0e7c56d437b82360dec0cd8a6486f7046c0cd829196360c7c599411b82b60a4408d812392960c8448e411b86f60c7c091811b146e0f4c585411b82360dcc584411b96123b9408d83a482470dec506812306e625da091c97702921d1441a883d1ede1f347a291a91f9a0ebc091920c87a70dcc1838ee5074b0e7c4b6437b86f60dcc4b9437b9dca24a4183839f12d10a4649e819f12fe0c7c59c858305222cfc1b78c45074a0f4c579837b22ce2b421e9c99109aa3be21d2c4b515e615fc0a48555164d0a4659f8ee515e643ec41a8f6f235241ec1cf89ea82b72a140cd815a838b3c0c1f38eee82b72c1c542815b038a2de449d41c582b624f457f831f131a0dfc579415b94b2056c0e28ff905222d9c51c8b87161a46a492e857f25990a46148831f1612149c41a8a5d062628da148c3131431071658e8b3d15e2299c5c08b3a82b73b941d282e114b23c0c3f48ea90a8224f4148815b128225344a7885310a224fc48e893714ba1cb42538537039220d441d8e3f1fb61f7c2c787550a0e1c5c38c86a70ce6071420987a907a61fca2a0c8190a82268c4df897b126a1d1486a91a88a83150418f8825141b0c4c499482594ba20d429389768a830c4c494415b8b06150484c8c4b24d23c1c0ad8b2a903320645918af7141a2d0c58091a89033206418f8825106a2cfc52ec57f13e52096293897090332c845758a0310322c7a0adcf7302b6209252cce6514ba2c3c5b08b5f14b12d86531865714d12c3e57f865716c22c3c1b98b429ccb1fa47548ee51f3e39945338ff993a20c845464e659d52261c7328b67063e2e12732cff91cca2bea7fcc1490e6614143df823506613e7e3518f0504e608d473c47e98fd229e63358f02927724ec1ba894e94b3296453c4b7986f2465a52eca5d16f247ac59e4b5f8cae253257fcb5f16460dcc57f47e98fd2421c5bdd093064226da52eca6715220dd452e4b7986f20dfc57847e985121964843865b0fd22bf47fc8a7696c30dfc1bc8af496bf0de41bf8aea960f06745424b01a1aa43ea542cb0716c2066432a8a8512ea26d44d98947214e2672542cb7b16be2c045428b79170315fc2938f9e96c33c0c5c0903b21462d9457c8a1710322d8281dca850cae29c25c0ca3115122e04582812520762df2851c657063e2dda7d7d0a316f2196c5b14b078cd63c0c8518b069827285c4e78c01863e28ba583ca3115122de459a8b81160a2c1c0478ff90e661e9435191b48e7f16cc7d7464f8c9e1cfa5ffcc1317fe08bc60050b3954a20b44b650a7a1f6149c41a495b887a3dec4ad8f82a147196432e8b5ea13f4b4c81e509d83ca371a573c5b315cd14fe29f884122524632243c725090d424e8498a370cba2862849c6590cb6287267eccfd059234da845ce0105763b42843d0870cb2196c59050879676197458e4d479c06351c11c8e74a09314fc8248ff693df03dc5c8467d8c7e01442fe81c30f8a19f233ac7271d41121633a848493db27b41e889ee95930734564453986e614e220cc3f7083141f62fe867ea0e3123488c4e67874e399a3acc5d50eb13f5e3529192992b07b464a4a2387963f5a1cdc7390735287e2288a1e8e5300a439440198022006220fc043083d110621d8440806300c4511506b83da43da832c5d722d1416e2f490e28a0b0dfc282504b86120c844e150498dde23620aac68921b20552096c47f1115034609680d0a023402c8368534952b0c4c51e4a5f94be2a522c6c73304660cc2281cf6f0b1a140c7e6448b891614927ebc5b50b8e404234ac3cb079a276a064c0c90d29073e1b9817c826b04d40e782f882ab1a247eb40d182aa0e5c0684fdf9fbe3f22068d0c701a11e7e21a879e9ee713849698f72a07f06a40d5827ca07b332c33350338626274a2c6c58d2115297e1ba837914bd405e1388ee09ff30de47fc50118d120f3486880ba80e7186c87e8072a00f096c73c500387563b827fdc70316f90dc6571837116053f961d58ee48ecf1c8c39c83950ecd) (ReplayFast.packedGroup 6 0x12ae315912e8717039c1c5858309561636367866a8b070e2c6618d4b01ce100c78185d9143e1f5c3ec88150f1e090473c82571c7e406477e81ed0bf636ac30b8d6d0d3e09d478244ab879e4064217438b9986352c07384031c0e177c08d8f03034a03fc77c86cf047239e45a682570bc238fc77e81f913ad03fe22687d481d309846b640e7871603fc57080e6811303a4044444588120f62073c0e722a90e2e073844507163be466180e71d52352c1268f0309561a742aac6c70d6e3bf42938f048957352c0738ea9049a3c0c8aa916117690f9e02680c0871712ac6a58cc3000e062c2aa8eef1f1a160c1f385eb2136161c417800d02e605446d8838b1c0d160e70385739a96094c78145558816113453582f7169112ae0738ea91a96330c003859b01fe12ac77c84db0d8e1adc34e8efd1e0a1114293c1ff046639e4011840d0baa46246eb88151c7e1e346d584cb84da35b2255cd4b100a11167778f8d22a90e2e16f8b5d1f81071622284a9243103fe6a580e71d52093478140e79a96071425580e70d921b3c0d28efd1df245042a08eee81cf12ac0e28d4b000e166c78180e71df203fc36184d30236083c01d808d0112017402b84950ab215b40a0817281cf3c0c1c580e71ada024c2938efd09961506204854087170e2c78185271dfa263c20484ca8a4f094c8d18e06895707146a580070b36149c77c838b0955149e07f84da895703ec22241c59a9607142558f03053e149a2a0c44d0a6f17543ea452799861b3c77c86c91dfa103c4c7844d1dde3e340fc84bb85322552255c69d198612ac77c86d50d8612ec78245078ba2114485744bb9dfa330c26585f70ba2103442287d7102a080430b44ab889e141c14f898e838b001c2cd81c51df2040426d41c59a9612ac0d284bb1dfa330c0038497168a103c29384a9089a07144cb8eef0b0e17ac41781730ada03ac83c84908a4f103c0118b4701561a943ca8f050efe441c77785eb20f1069604a8093034912ee2f08b4d1cf208e48d089511c0d12ae6618d4b000e3c0c25584bb02023be225dcf03089e12ec283c40b09973bbc1298f8d1c0d12ee5a38659169512ae2cd84db1df2113c222c99f0956263a209c5eb20e50fae207840b1dfa470c777438b889e113478191411ddd073e3348647151506968038d6c8237094c703407585ca40e2003c11b0336046c2c1807502a2073c1f584cb000e3aa40d28413199a0e2c54544138b0605cc93d91548717065c0468cc303f647c401f80430ae63bbc209892a834b3c0c754838b245d001e0cb8583099602346618151188e312c14e80070d9e1b2466586871df23bf41f3840f1dde06948b781f8834b276455883211541001e0cb8583099602346618151064a3c0c22284bb1c7e098412f826304ae35b47828e79009a025c31d81a5044a1ed428381b70c723bbc81a8f07078e00a4120892b000e352c2758105008204846d845078476381a282c44b1ddd12ee0ef81ed1c0e3bf48e392df02e5111666184451cf208ec1208e071a9646cc0db8efd1f7a2acc32e8aac888b1a746238c4b0452089c12b825b04ba38fc6b68f050c76222c23e847f088a3be42b886d506923bf476a91771dde06dc15d8e068827255c1e8895487d7067415190b91d510dc63019028839f046c2c1807502a2311c62581cf05320dc41f5922f1516332c8b743eb85323aa4114838b1e060fac8b7915487d70a64754819d07163c0c2c182290996065c82c866d23e2010c3138efd1f7a25f21c5c247049a381c6a5804123e10dc603a811b039e0a642c18151188e312c1b88ccb071619b42f68a8a8717160c0a88c471896332c8b7858302a2311c6258ccb053219b431385e9219a02942b8834920090dc608d8075039e0a64754858303b23c0c91783711fc90dee7778cc31c7e45dc77e4375848e3aa21b8cc4718963c2423e8370839f046c03a819d039e19ac8438f02839f065c0e78ea90cd63c0c1478b7a86e309c41398d6d1e0a1a8c139826b1e0a38fc31d888a839f063c0ec81970b0605441928c471896073c772837506e21ce48f943759dca063c0cb912106e30dc41bc831515290dc618a9032839f0994133825f04b235b47828e3f1cf218fc8c280971989056e10782110245046e0ad818b0a0e056c03a811b031206344c28e6716b20b8434e81d9039238fc0e784030c563bf42fd8f870f621fe435e86171c0e1754148c8411ddd073e26981cf1df1046e0ad8189031a0a4408d433184da2a2a148c1890249056e03a850702b6023c14f8ea905220cc41c88fe486630a44047819302490a461488a64838b113c22681c482b70664047c15b128d01d6047818f00e9088e2ea906a80eb023c0c5808f00ea0634111839d1dca26144ba83751369088e0478223066225ac183892c8663063408d42238312023a03ac0752532023c0c483a31dca063408d89f106e1073e4ce89a509322652091cfbd1df901d6047818f024601d40c5808e8247048c0474135894e2672091c18d024606247a88125824a27c42a0412593e228ba091c1891ea2046e5678303140901d64d784d71df201d44ce408f82360dec047838b07d6048c209819b032e160c5bc858f064225dc4de91a9024a05240e785050e661f0480e87a5063a0a243df8331054a1c444248961044604d45ce858d0eaa072428a8d4b0ce2))) (q (q (ReplayFast.packedGroup 6 0x9c400f8ee51fca0b944b690b305524822044cf03009e3aa40738031000e06e47818efd0ba23aa4356803b188e312c232846108ae03cc044922f013a09bc13a864d1c7e35b4139822d03ce18540a891e50e760d247728e3f1daa0bac0d382f320c225b42f8868881133c0c77e85d11d521ab478286db0c763604917809d1e0a3aa471f8efd03ce03cc01d81a7188e312c0448d6d050a1854445834320c211f411690e90e1640d488d4089813a03cc7548c471896015c13890431dca3f9446782e51eb2007c4b690b323ca0aa4597404f81ce468c018403d80ae0222018cea9000e111c661804f006200f477c820b1a962ed416c8efd03fe103c1c58d6d04da275c71f438b8046024c4498daa85b3330c0038ea9009e00c401e8ef904162ed46028e3f05b219e478242d983ca001c1058d4b0046111c35492db0f5207043c987b701560a4c049838b1ad9082e223846d199a3bbc0ec840b04163bf435888370e8e1f5c40a861b20c204ec8748db0841700a40ec82071c7e014403787870f1207043e983d90b5217748c58f0705c20b8c6378ed4807b17b40d38007088e117c2338eef1a962ed40148647007a3c1435b82751ada013404980ab0f2a1e443bf8797106e3bf42ff80c108fa09cc493403d8c8e001c2338d4b08be3bbc01e8efd0d8e3fc2018cea91e0600c40dcc24d1a9500c6781804f19863aa491782d91df200c41378e3f22f23bf43a99175192900c666182d91df21abc00384471e0a18ec0dc81b703b20f3c77e85d1081e082c407881503821f9c96d84ad00610f3e0ec82071c7e4b6c02981c108fe1edc6b68293071709c47f242d99986001c22384611dde06e4782826f1c7e1d248bc8efc83733bbc2ec8cc3000e111c8bc8efd03fe03a67de88371eca082a027ccc3000e039c8aa8ea91c0e07c4013844708ce11b477c8eef0bbe102c1ec8a8b0fb21e3c45f806f1ada014402740e19fae03a201ec6a70a4d00c62658e3e800f001c01e803101c206e416c8e07041e333216cc1b901c200dc07880b70e9e3bf404c924b1cf20e2c16c86b90cd50b662eb8ef91ada3c14352847f0c7e3d3440f881303ee17dc44586171c7e100c10482d8871716340dc43758d6237220dcd10d01c203bc070803724962a2a070c1b901c233348e385ed03b2080c77e91c91e0a163477c86a501ea3c1471f8041249602dc73c80990c7e07e60968d6c81c306e46618e07004e0dd477c838b1dfa07e420785d7079e03846b6804d00de1e243c787d30ff20fac77785eb23923c142fb88ae87d7103c3ac8f470c2e186c2fb87011e0a3c1c2f491c8879f0e2c77e81f906ea3be466181b9188e312c1e7842f008617ac20a87cf0c8619b21e7c40f097607121c5c74f03710dd62c681b9a21a06e2198c0290baa073e45f90fd231106e67548cc3188e312c703802703e2073c05880ad03723be41ba8efd0d62103c2eb8dd71c7e06a4198842f07920fb42f58339082a14841fc83fb1f463d6482a8f7f1996043c37785cc86630dd477e81cf1986381c01380b103723be42078ea903e2175c3588dd71c7e104c1c583311ad906e66618ea91c0e07c401380e31ada06e477e85d7071617ac84d8403099e22fc83c85830f1d0e2e70385d719863aa40f880271f7a22fc3c3878f151607043fc8653231238fc1378f0486eb17843378a8a839f381c545924b007e0b4c6d841b98bc21b1c0e74031807a00c40dc91371c0e3c0c01b80f12496264a0dcc03d006200dc073811b1d523c0c1ba8ef90d5e06e48d18efd0dc60e2c04081b70a0a2ae21c5cf8d1dde112c8ac41b9806e06e21bac03701e606e6925922e81f300dc079919a81cf3c0c5968ea8806300f401880f901cd046e0ec8f7c81f3330c78191c71dfa03e471f9177101a3bba07cc04104063df2073c03d006201046618ea901ce07640ff81b91df9039e020922f249645e407380f7108210ba073cf031dfa174475486ad245e330c7c68eef1f7a00a46eb8e3f04de1b6c5a3865d16ad014e96d87c520f900c6781803d000e381c0188374809f09b471f40319c0e330c781823b1cf200c40ef804e80633c0c703823b1cf2330c0188403047639e412e8f05004e096c6b6804d00de1e1c0e09185009f095c71f40319e060974782863b0bb6009c0d0859b188a312408d8ef901f2492c26d84d3007e010c34e86d508fa36c47778efd078e039c20685f7101e204401885ad0fee1f4c02780530cf60b7c1ed87170e620b1c294850a8237097408d8eef008603d4925411b87d63c1478186a1092e112c3948aad168e1f6415086d90f1e492c08d803f1b61082e34f91868237082c71f80512375039e34e86d50d863bf4782840d230d00f61c58eef02360f3c01e90df07163bbc1e791631dfa039c2108ef9023617ac2018d4b1c0e455411c91c91cf23c1412d86a51ada095c8328e3e879f0e2c777884107163bbc08d80e722aa352c2f584031c0e330c11c91c91cf23c14323825b169a322c6b6869d1dfa07e42eb85f71b5643f430b411b9e060e2c7778d4b1082046a1c5cd4b07160f3c01d85551d52093486f8f028b1f17b48a34555879e44dc1c544ab812615021e7d1551a96046c7818e07034a08e473c864719163bf42a0858d1df10e2e1e780e71a96330c1c58ea922aa09347818fe322c21a742aa84ab085d160e3fc91891e09) (ReplayFast.packedGroup 6 0x266403489308c6f12a44bf461592aa40844ac45db8882176a2eec5af0bb917d628988dc8bbb16e433642af816619aa085c10b055d176e7788cb9081a3b9a2d6c2331a8116a62c492888b4f1224052458f813a3f622c6cbe1182a09145d9458399c634fc2758d488aab338c15e8d30828b146c0a2453780e2282c5d945279bfe350c11c8e708a431bac913450b998e4b6a283c13b1b591416737914b1a81016602c8828899701446be44bb8ab63dd2256c55d211103862e383cd1f920382222c0f1006e48a21eec2d51ded0b6616c83dd03ba37fa220c4411dd2103c65b44418812102c65d42eb85d63bea214cc87197a08ec64d43f987d637c415e8d7a87d70aec1698da087bb07ac16c429185223bca1e9c3d31bfe080464343d383ea07dc65d43cf8b02399c18b8a08866339ac6fc823b1dc10bae6ff823b1ce10b6671c81f71b850ade7798dfd04a63502148ce6f047637f2131c40d20c908960ae8649013508567cd83d68417024c283409b82d6026c01841f9859634c20e3c3490de60ada0dcc03b237105660498158834b1464018415b8c7604b208dcc43186613ac5e440e9848e3bea073c5f70bfa38e2070c3cb13b5037620683308113100c20591c31dd50216052803182d605742b84007835610d45974001800200c404280890b1e330c80c8efd000e07b41e94007800200c4042808920323bf42c78cc3000e111c06e8d4b034a008c1318e3f00a2038422f8ef9081e02ac94e806e81c3001c223800100620214044858f1986406477e8263037238fa06ec58f1986111c23691c7199a3bbc77e820302b6175401488371c7e1f443eb87d900a217ec8c14089806200040428e07011207641318e3f03c2452477e40899c0e02140188001000e038473c808904c638fc70382691ada19e477e85fb01ba2b547b840898472352a042c007000200c478180891dfa02140738d4a810b0214703804102360214703825d1cf218f422380e91986098c71f85fb041e06dc77792651e0e098c71f825d1cf21fac1338d6d012e3dc43d487b30fa608947bc8325122e2e3c6d840e9810a381c22382631c7e071c0748ef8838f111c23081b98e923bba074cc9510221f4c41b829081133c0c01880010112352c000803101cf097473e40e18002097401840899e06471c703808584ba264a018c001000e111c78280850062163c66180891dfa038471f81ed01d2352c0d2802301ce463a0acc023037103a62fb8cc3088e119c2368ef91dde3ef435285d50bea20da070c0891dfa000404280310b1e001c2238203199a06dc6a58eef1f7a069429b408980024064018c0851e0a00040038e0701123bf40188e3f01c235b412d8e790472352c233846d01ba3be477787d70d4a102440a86bc81c3381c0448efd006238fc0f080851e0a00040038447230a1ea43c987d301ba352c0d2802d015503762eb844708ce11b477c8eef006a1112018cf0501123bf470385d7010a00040038447006239e411c8d4b08ce11b477c8eef006a10241ec87d10fee0382044ce07010a3c140008007088e3eb471f80891cf208e46a5846708da3be477780dd19860854078919d0fd60ed414340dd8bbe00d40ef8051081630448c040898002021436486471fe102167828001000e3c0c04280891cf208ec91b4089a26e3c0c31d84471c0e06842ed82531a96096c12b8d6d1c7e01542fe80891dfa1a7c0f0914d038e460477787a9078e202c3e987f30cbe0f7437c84e911e1022670382531a96095c71f825b1ada418c02a85db0c76111c8c087a901123bbc0e384610d423be2044c7d30bfa068407440859e0a3c0c0008007088e330c04480dd1cf209046a58041238e3bf42e8869f02b2046c0424159a38e3bf40db846104063be471f840f20d503766618f030c760004003844704ae38fc0ac8efd0ba21a7c0f68085038e352c01180dd1ada024c0dc4159a0320002044ccc31e0a3c0c31d8001000e111c70385db04a608ec6a58e79011238fc0ef81591dfa1a7c04281c788c2096c0fc8ef882b33c142fe81df1e0608ec73c82531a9618ec00380dd1ada46143d481591dde118477c86a1025905663e98f030bb6068431d844701d30f1c1ee87f309d21bec3728f551e0d037612d800081133c0c703823b006239e2042ccc301d23bba027c2150daa10a2018c2570003001c2238ea90062013c0448ef9010a056401d85ed01ba3bf43588cc903b2081471f80011dde11b41058bb4800317ec35885d5081200020e1c5fb0003185c407881103821f4c0e1800107b1056604280891df2013c75480071c0e037477e86b122aa2a2c137827508da38fc6b68eef0812419206ec04f0cf202160448ef9009e00c4003848d15c23c147548447188e312c7039155151611b477780350bbe021477e81f308120f647b29188810b11bc22e8f890686191c0d5809d006e11b42f081c7050a015c06e81591f521dac39d86011fe211043108084838f17840d5805b041a09b401b8f8902b219da0dcd18501cf071c055408980620224570804e8113013c003846722a9013e7548f0303723c0c0278efd1d521ab404480e71c7e079c917820b84ea35b4139865303821edc7f2829281cf09bc9174089809e02243718ef91d523c0c77e86ad01ce00c4782848d0c7648bc04e8d811c7e079c0968d6d0076069c75480572086)) (q (ReplayFast.packedGroup 6 0x24641a688b4819f069c0d68e0705763b5205ec1ab035a0d2c14d88588177021c1ae81ab035a0d2c0d3832d13b9021e1ae81ab034e06b473182bb1b99007600781ab21a5006e8978f7d008221ea00ac24f1ba9003e00787b3002a006c1e4915b0a76033c0cf401594b6003e0c880cf017a02ec2e185bd0b6a199400780150c5a021c46288d5118e233c253860f0cae3c6400e8f2c810f003c0c880bd00360f248ad853b031614ac17b832110e5007625e877c802b006c1f580ba801f006c1e4915b003614ec0c880cf00361df48ec801b0792003c2de85b5002a14f404381350c5a136c78f8f11003a333a0c8c0cf003602ec1e4921f0a763fd40cf80d9003616141e480bb1fea033c90f853b033e2b7c0a591d90a2a16541e581870eca0e5c17a40cf819e006c29d884e819f02f400d83c922b6063406782f710e5033e18d80bc819b0eec3a940bd817a234c0cc886c817b006c1e4915b0626221a00ec40d10c1006e33c80bb079a006c00e80bd019a235446988c9118e1bf435988c523ea0c5a066ca93003a02f40c883170f6612dc05d8693091a125c2bb87fd1f9e1f841e691f5019a123c3a1854f0e5a114c06788e2896f23ac17b8894891f0c5c00e801b01761a4c1e691f50322171c2da8705091e1ddc067c0cf11f61acc46f448f87923c5c22888311ac10c5e00d877d0b6a02f42e186650322171c38288e90971064618b801c819f00740668531091a125c2ce87fd1f9e20e418480cf0d6622e429a88b0819f22dc29a88ac817b24ac2e185b50cce02f2066c5750af223f205eca9300361df42e385b50e0a3cd405d83c9001e16d47fa885f1d9a1a54746823b1f22389a00ec8f51216219c48380bb079a475429588e7019a3ecc24788db09da240a00dc01b003a47540c8852a803b219c00dc317096e006c00e91d511d1007600d85c30b6a12dc33385cb10c6033c3b9401b896e0c5c00d87730b8616d433385c70e0a12e432c88688037170c2da84b70cce0c5c00d8897017a125c00e8659121a23dc45d90b70e5e0d8431c87fc803b15e400e890d11ee22ec40090b70e5e23ba00ec86d0af214c42ce87fd1f9e206c42d401b896e006c00780b70b8616d433385c70176007400a886f127e46dc34c90a50a6a0aca470c7271d9121be25b85c30b6a199c00d800f016e0c5c4748863077a24ea431c5c70b6a1c1425cca931e6912de18b8a5b01760f348fa892b10c221b44a2905310c50c5e18b88fd122602ec49588ed097212dc91588e0897324a405d4317862e23f43b9886f121e170c2da866701760f248ea91e911da3c4c25483d11e4a12e44704317862e21ba49dc951127514ae295890692d33d440cf495b84a237ba4a8c295199124fe00785b51f2221e23a9c3bf0ea524ee0d78695155524d66ef8ded059635da42fc869051e217a457c8af245e398411f8eca8aef15dc2d0492b817612c4494c6930919249e2bc8f2e923701047c981d5243523c61c884871fcd214614488511115237612582351ce21c9c73b48afa45e08c41258e8a912737d44498e23047e3772449c23704a23a2a3e3c7c71d6e3b043508ec28f8f1f1c35586a51d8d1f1e3e38eb891173c6c35486af1e51214635386b11e41212653182f7163d21168d78bee907b08c466e84eb1a2120be124823d1b0e13ac72a482b84aa3b2a414c23d1ca5209642084c9257e1b8c3138f8e903f090473048198bce269a408c84119691a5612e825b0d290fae25c91de862f172c06741c586360c5c54d4135838a265409a89ae85730fac16782b91af120360c689d290170e143904807831a24720facc9703ea371a3f4c303145d1f9e4158ffb16dd1f7e3558ea08fb3317c62884eb17a11f5682292a28fa3077464847cf9c3a07d466845778aee15d41eb47458e8a251a3e6c9ff05ee271225ad2851dc5076e0ed84b51c6642720edc4b51922076c64b44b5996638cc6f743a5896a2a22070c3a51495033e05d80cf01c11f261268e9e81c316d407047c78d3e3aea3e2cc73040235623e0c4e113551efe6ac87271ac10f3e0ec83ce8f6b10fc4ad40ff881603fa2fac29d0be91536566854c87d70b341f540dd83fe0372222c6790ef908261048444837308140dc441388da104a3d9c5cb1445055681f81548a07052428147a583da375a3cac84b22591cde0f687368f2343b4616477f8e7a42823acd0ef15ca2aaa1d7c379075d1d5632785708ea744e45eb8c0f174d1d3e5eb8c4d22711d1e27f89f28a9731546528c0c89ff20d427f883a8a9334741298ddc89eb091466e43af875e1f1c27a8f6f1fb6152c2a491cc865f0cbc28082bf0e351cce6cd8eb309d63b22398c16910f11ca62bc8fd08e3715e439446f98df21c6c05d472995a6442a2fac691071e246c3b8869107020e3c86080c90ab617d238dc699252518f631e89888e1734bc3858eca8e330e64890471787263d2a388cc5118b611445df470b88a23ad2380c1971262067437dc313131119e60cb819b033a19e434346f9873e0322375c2990dc11b6e32c865d14e51b0e5d5823917b51a2639583548d0f1a1c492454d8a9a3cfa343c31b13111926324898c8cf7138484f46498c9224f231ccfcf0c7105f632c828f0e3605f42a587c8873b0e744b64679862619de18a89308ce70e645b8464986fe25c231ec313126118e62be900080d3) (ReplayFast.packedGroup 6 0x1f6e51b8369202a28d23e8d22516711f3e3e787b30336261c4db8197064224ba3e7c19d0f671ecc4d7438f86d20002064c38f01911ece0cc8b31062a2dda3cfc3910d660e4493044ef8afa1c0c1bc872d09dd1dd65098b1306422d523b5c0710ed608c41178be08ed7305411b8bda8ecb092c6ab42c38ea20b0c6c3823d19bd1d4e1618cdc861b0bdc49b430b861a0c2c51a462f8c0618ba3a8c7511a3e08c46854751849208f472747338e6609241188c668e9331cc6a88d070e923562399cc69047a3262034c06912c119ee6728cdb18c61d2467346758e4e3bea1b7c36f0cf609241258d4f1aba13ac6744583982e19d48fc85830466362c2758e6c8cf71ccc12a87da8ceb20bc41e87da879719ec1e5823f0cea0f921e5ce5f0e4e39621b7d1f90b0609346d68eeb09d63c0218bcef31bfa091c74f4253858e0f2c1298316865b0dbc19647438c9a151a0e2d15f038a27d2394c3bd1b05003e00788f081a3003c06840d3801e034a2fac00f0be9001e00780068e37003c3cf4155801e0552385c00f1fc1032600780c88db7003c85446b3801e209a34ac00f0ed51a3600788228c47003c3114117801e045a344c00f18ed17360078ffc8a93003c7ac4435801e10d22a3c00f0b99007e007801e89bb151c26e823b0a911a0e118920a8cf7238476046738b6e4b121c6c38d1c3608dc743438d84a208fc6ea42b7871a0ada332cf1903d6390a1c6c38d04a2095467c46578f9e07dc81140e98cae37fc0748ea08caf195c12182511d81195e70d824b1bd118b63168ec08c73078c31c81fd1c8918e612582351c5118c67608ea104aa34a2316c1eb1c5d0ae615c913c863f29f418f8b6e8c1f3814710824b1bd9006e1d4801a86030c0418c8ad08b9706bc2e4c25d15550f762e483dd1bf9172616682d11c2d171e0b187dc8b87100c31845bd86d20d8c55445b58ef224022cec5e9133516062c08e67154d15de3a889848ae71df47a9454f8a9e2f7c5f5454f85760b54617415f877e057a27ac4f51b0d12362468ba28a7b2fcc0f7453b9a560b5c0fa452b8cf21f9a280c2bb05aa34e227fc36b1f11057e39f8fa702be13b60b28aca897b2fbc5e082451845057e1dd80cd219e44342f686670c8619140af44b99d1a36442758e8082bf12dc8d5858902be15c225bc071184208cc5df44b59c4e08e46b044a7a5a619ec33386471089123e2c28fa709f512361198bdc83eb363c0bd41e983ea07a43e8445397522f641228bfc87e735d41198cd8876f37641278d1887630ec47038d0304aa388a1d8c57304a2093c6af438d9c2a093c6a943898db60e2210ac3f305ae0af476c40cd819a19ac10a83bf06d605946dd82d7057a3cd43d58eda842b0efc1dd83b1019a19ac1b5816902ca06541db909306060f147ff838d0e461cd493192271b0209bc90d87e3042a33ba1dbc19521260eec1df816906360dac1db818d02be05b40b283b1019a21043358453046a09345e08bbf1a3a33b47bd82150ae2499c90d44538e163ab453a837f16d50fe66778d8c87e736e415f8da2879737cc74a82451a6d0f164b6865b0cb22b72066c16901990ef688091fc85730ae41298ec9048a0ae2066c66b01990856849811504290ede76b8afb0cb22bf21cdcdf3057a360a1c4ca8f0cb629da1b7c24504a63b241648e94865b0ae467e82c9062f091c68f42b99aba091c69642a7852a0ea205ec79121f237b2043c2a7010e234404382a7017a0c6c43b40bd8312021c153889105ee02f2153c389078a0c5c1ab80bd05720cb4153836f0736405418988850312227a1cdc8a702960624446853307361bfc48a439b835606b438d87290d12230a153c32d017a0f1418b81a7035a0c4c15383b70a520e6c47f43b7879621c21cdc32d0b922bb444642a78af20d5c2e481a7035206b4827828906221a0c37b9037054e0864455432d817a0f142e4832d0e5e1fb441083f915da23e2196c2b9065a223c1cac15107790cb60d581ad07360cb215cc5c9034e16dc0d682b90e1a1a0a15cc1ad034e02f41e283b7062e0d5c18a83f305720e5445e43f39fa60f2e37b8682872b0f2c0d681ab02a22dc41ca80870a990f2e2c385c911b10e260b283178b92069c2db81ad096a0c5c1898889023a1c3458c4317862e02f41e58389031202f418b83f307f31fb4189888487e721d418d88bc8797069c0d683b706590e261c4888e862f02f418b92d706de06ac0d383cb05fe0e4445a43cb86ca0f2a18bd2e50e560c5c48c8821062612d447f811d11190fae1178d82879b47444a243cb89fe15e44f987cb0caa0a2419543c98af205f41478501209d0f1618a8910877b06ac0d68672876f0d6c49386f720be0ece0b2868287131fb444f432d862a22f218bc73925c90bd636b877485730c5448a40bd8cf2021c05e88ca83230fcc1e240cf85720fe205ec315120902ee0d581a721dd021e04380bb07660ef40d581a9017a1a3413f40bd810e02ec1de81ab034e06b46e5887902de0af45ff40bb810e02ec0d581a7035a152c0b7890081770eec043c1ab035a033c1a582f50b8a069c2db8191017a021c05d89171be208ec7cb832685eb0da41ae88c0832306ac0d3832b035a033c1a585c91f4e247a067c5c90356069c0d680cf06563e9c58c40cf833a0edc067836906ba24244608195031a0e241c288891146))))) (q (q (q (ReplayFast.packedGroup 6 0x35246fc3c1077e237c473876b21de2f8c47485e91f4e42547d48ae691d30f041df815d21dd2386470903c91cf0f041df85c721dd238e4d68b1891c311bc33548df87820efc19548db815e007a467c6ab0d4a233a1e9cf0f03ee080463283d304aa323a227c06704aa113c220898e91b3250c251894691ab191c33348ad8a36145c27388ac918705447b485708663230c19842918522235411f82511ba5235674282371c29234e641823f191d23461008cbc84130824914803b035d149e01a81f7105d0e361c68d1504aa3a1a1c6c23f047a355a00ac527002a08f41c648cf9ab63bfc1278e1e871b08dc67d42eb871a0baa465c2311a51232611f8d5e918f425c9474015802a3452457c8af15152316021915a9187230c11f82371c11230e6e782511cf520ae754882b1a5d22be457910d12cd2306137832a917b029488a832a91731dac88688b8916f0e44929482f8d4a20ba1c4c0cd07110dd60f383748b7f16fc45b48278052209a03ac1eb00e91be60d586f8913f1bcc44f474383561d0a21ac39125ae10d41a7877f0556151a45dc1ad0dde151a112c16b044905f61b3817c82ab0e440aa45c58bda179c36c45b78b6e069c2e2866d065522e603888b9046208fc60d48b9982a08d461e48b78b7616bc14c8ac8916b43bc36681ae910b221465548b190f649ec87748ad80ca007a450c1b3114122ae23b8f7b035d229e204840f193a08dc64448a3803205cc0a884ad0d9a1d62450c1b7225e11d244fc3490c9d225e38487dc912b223c5ed889197ce092c5f0488f911e090c1288c1a911f30f41238c14847722840388c3d04762f8202cc42f085640b428f8058911b0c6c4de488b91163ae2444c88d111e2224642488f848e092c643488d9962323c1218cbc911709446f3488984a232a2443c2431c1d22161218c889103090c70648778c8e21d62f0866c86df0dbc4a248739aa6092c693483d9f22437c41e486f80a21e9c96d438b88160e2a433c96d06061fb242fcc2b057a2f3a3d1c8411f2643a4928870910ce217c3d1885f077e44fc42182331b220af47344867908243a438491c524a232b40e48fca90bf456c2a648439a760af467648259b2e36148bb8d988f97347411a8d5e8f47439c005836b10cd051628681448e8717fc3a1479da4d64142309caf315de0bdc52b4581905a0f3e1e785808a031404309474787662c62391c05511011c2e94f870a821704cc0854637862a0bfc31b9069153518de09283151499184e67982bf1a0115f622686128aef0bdc4c4452b8a5624da2baca97060a2a9a2a7c9350a9e364c1648d9c8a9f0b1c716452b824a254a231c8550a9d115623184548a1305940c8c1911bee142476e45299c323c9c16f8db48a130b7c6d344a9895214242bb44a9930a12a44c345098a12137c84786371639137e26f89868a131ecc58d908f09bd127e24f8a6c89df14cc924413d8d1204f226fc98509462602259c67914e2049458d44818cf2251c0928984884f1c2446c915b0dda3e92158c33705610e268438125071106061478948828f05a426e4125824a051c26f8180828f06040a3814906e60d5c39785792401060618a8180875f0c4c51841818cf206041898a2e830319e40c989b0828f06040a383af074e21ca1d7c147075e04941d3867906ae1ddc21387090a560c545be8b7f16de0de42778f0d057a0ccc76e442782da059429f904912010ebe092814703020ebc1458357084e1c8c04f819305ee26844dd879d0cba1d1a213c19305ee210c4b043c989020be21d7c14703020e9c33c9281024a051c0c08357075e402c0c9879c8303060417f867912d60bfc17b896e823b047446c4181832604920a3c1250326051c17b8976828f19e4092819312e9049643783c90626051c092817f85ee28a20a3c12505fe0c4c188814702fe21d44fc417f824a3d0418881470ffa3f3c18983a702fe0bdc3d187ed257628f20bfc679084d051e7a087fb062615d429482ff06ae0de425991ef02fe413c33889f713ca02e41449024824b19e4092831314490496092867906ae0c4c51887030afa1f2c1bc8fbb1f8a20d47b784b30ce20c444ef85090cf20d5c0be87b3028e06023e5c679024a0e9c7da8679062628ca18fc31f07ad0f2643783130cf20f2418a8a2e824b19e409243c986260f2418a8a3a87930e9c33c835705ee161c43a8a3d0eee0de47e9874707921f2c73382d705aa1bdc32a865d12621fb4144885f143620940b7874e90eb0e9c17b82ff13ea21ce33c8fb48e8f15e41bc874690e3332c2f5866c90df0e9c1b6486d9bd602f416582c91aed21a66ef8deb05be05bc6c94867a4d608b2431cf7b08f1218637b91d11505217e27d88411b0517462e885fb03da185a42dc64d045921667648ebd0d563b12428c5ed1f3910f623a84730bda10f4333484f9a123b241208d2c8f8f1f1c42886ad111520f62f386dc9073210423848319d3634f41198e6a905f175420485f72161209e2ea840d0f49208e69d8ced05963582410cd9f1d320b2c766481ba5a619b2400cdd319f208cc6f347ed8fda27440c5892e8fdb4a843d982f714691f867a0870324411f6e3e787db144e1f840c48a7e8fc30bdc5b947db8fc21f6a3f1cb8305ee2a3a3f0c1950fc22cec18a8b828fc306240ca87e123a21bdc3e883151fa62a323f0c3650fa1) (q (ReplayFast.packedGroup 6 0x5a408d84390236471c02081a702c6051408a823f00e2095c04e825b1159045608d8163238e045405384e1074a3e2c6278c5717322f3c206813b1421051605384e1074a3e2c6198b95113630e42068a10823719e408a80a709c215942ab83a51f1611e41eb81450a2e046c26884db01d6125483a83a509c23e2c388414589c215942ab847907ae046c36b87108237138c5db8bbb08962ee208ad27b109604542228bd105ae317a08ad12f014e13841508944814f13841d28f8b014e0454425811b028a029c08a83bb109613841d28f8b088a1f62171cbd102762e6a0a2c115014e15a42ab927482371b343ec4115a4f6029e0d384e509c2139c28c851b022a046c022812120ee0acc0b281630282029c12b834105f5029e2b485670aca1c841768265014e22b208dc11b022a159c27284e70a32146c42a82b3028a01043cf414591ca046e08d811509c20e947c584e509ce146428d816913062294159807105f609041018bb7173e32b42758bbc8237045427083a51f16046c80d883e823713841d28f8b189e15942738557008a04840b18141032e064c23c8bbb17322014629885718b5045608a8c2b10be0afc8748c58822b046c08a820304ae01c496f8cad048214ea08ac11502ca045428c851b05f215942ab84e1074a3e2c08d84790a7a15f487482e3028a095415f8c42828b13841d28f8b176e0fc456e83d115b1045689b811b0aca155c27083a51f1611e40a285190a360be480c81150606160c2288bae8b070af41718bc288a313841d28f8b184e2e4c6148451081a283a08ac4e1074a3e2c2c1859f022a0af44f68c268b3f13841d28f8b17962f345c48451081a2b5a2c1c4e1074a3e2c5db8b9f022a27b22becc2504aa2eba29ecbf504aa2e9208dc1a70ad2159c020811b226e05a41a9834f04ae027413288ac8237058c29e8071008213841d28f8b0236439c41f411b82d208fc08d453d8082069c12b809d237e096c2d891471159046e02084e1074a3e2c873811a8983130461e82411765143628686ad0d62314a286cc190d56306a1d2c841074913d627a8bb31776092c5d544f589ea227460a44f58492095460d44c1847e08f45dd43f197661d045de43a587e2130427a83a50076439c86f83c98afa14f45cf82d717790e962868517086213d41f883a50ad2146428d855702e63e14602862b1eb603342a683c90b3d15f65e782d718b114f61268bc705ae307a29dcb9f177a0b2c5d744f58a2e143402288a90862179c7c844c18a2e143489b901908610fc628b850d07e2471c89b843087e3145c28683f122f210c21f8c3a50a2e14348d1842b01e60fbc0b488b8874b069c273850d074a01040d98f8f0bce49b446d43a5874a130426185650a2e155c286847921be00ec218901907e2057c1ee43f187e2433c038442d80e20fc61f88bb304622eaa1f8c23d046630521eed0cf0efa12da1d2c5170a1a10b48d1842a82c308dc5d040218cd60a740b0802106d6191c3368c070bda0fc43a3434d91f21632010c1610c8e23ac573866b0cda17b42f487dd074a0f0c0cc819d032a06340b386b50ee21b2c48f86470cda17b42f48e510bc2454c39387dd11e217ac2ee834d09ea0b4416a83dd004233d4701857d1bf513d6323866d0bda17a43ee88f102422c6440d889f0a2614543cf434d83560d34110861d044e00e400f434d869a14f406a434d93c62b140708a4d069a2a6a1d2c8e30fb90b0e27090c90bea193a0b0c8eb02c20e9487784f521d24a0c2c187910ea214ec3a98791074a13d4475816121de43a4941858304920b0a3c8c53b02c20e9447590ef09ea43a494185831a1a398c15e890a8a7705841d288eb21de13d487492830b0614ec3c8890904620af467147918a7605841d288eb21de13d487492830b060b0c69045838f56202c637453b82c223ac1d290ef09ea43a4941823d04663aa41dc87210f56300a280c02f0d961b1435a85010a7609242d68e71105e39d229dc02f1cae39644178e5c8a0300bc11e82330b5a3a944178ea089eb0e944758161116223ac1d2816121de3f0c83f8583033225120bfca2502fe2732246c2d105ae338a0b0c3a511d60dac57381610bda49ec3d18f91001a0ad40fac53b1a5607d4483823302e30af474b4161874a23ac82d80bd02c205940b882df09e905c616b8d7482c30584119848d15ce0dac1d288eb017a05c4434907705ae35da0b8c3a511d6058411982a502ca21b20b0c48d074a23ac2298ae706d62e843c8817102c241dc6658c7f0a011e4647583a519e2416c66c82d70f211236573836b074a23ac11c822f091a416c24182df1a5912365d5845302e2058483b8ccb1bd631fc1648d2c88a7114c2468239045e2eb2486c3c10001242e6c582331b29239e6e08233049239b2414c8e7105124263a88d30920f14ec482c17b12070af469c48ff9b8208c468848cb9a2a232c6a148fd9062239c69148fb97da2fbc2b848f99756090c5d047bfa0c21efc1278e270e4e387247bce510e4e454a47ace9f049e379a478c7dd02122c62417c44d105d23be1218cf68b5b39bc2d68e9e876f351c1db823d046e33fa296cc8d046e32821d2c29d0cd50c7e1d28c13063e0da429648ed97da090c61048eba21a416c474c1690b8d12e625c89448bf31c942fc860a9073437c41c48e7849208c468740d58402) (ReplayFast.packedGroup 6 0xfb421786570ffe25542ba83630881003e29883ff028201b41ff812b011e00dc0c3829f010e1f742f480cf0dde043c5fc90c50a92003c373410f8bd211bc23691d30e0901b62be806587fe04e40478187053e0a7414c81ab04ba096412d8257013a0b6c17e84390da61b541e68531025618dc2c1806d0bca010c20a80650a92045c00f81570886043c156855688872e2c5214065a3ee0194300863288730bf416d808f04ae096c12e8187053e1a7421c86d90b1a098a21cc679011e027421f853085fb0ffc047825d0a6204ac36482db04ae096c0c3829f05fa492c46281ab011e02741ff829f030e097412d825705b61b24366853102560bf45fc81170d9e0a7414c83ed085e19bc2f48529036225542de8440836306c429542fd9f12054404e81ab0cc602d421a88ad0e4a0bf430583490a3a3ea216dc08f04ae096412e8187053e0a6421c82db0d923e2433181510a6217e421a42db87fe023c0c382db22b6058c44b42db8a62097416d829f011e163436c809d0cf210fe14e8777250e1d9c59742db811e0a6414f825904ae097421c825b07fe061c36986d505b6109451f884685b71624223869d22b611c47bd82db1f0510a60b58ccb1f52026a1ffc29d05320f3a1e9c42911a6094411b8ca2827f330c1288cd2811f19e414e829f027e023c4c285771279052e4248b1a827f061c14e82990312052c09f88b504b640c472d413f830e052c1e9864e811f061c04786cd07a6197c0c3808f0d9a0f4c36786b9053e0a7414c813f06c6381c7828ef91ada06c423f8958827f021c09f43d384b64512047c187053e0a740d781ab04ba096412d83b10dae0adc0479117027f1244249819f0ab215b422183ff022e05ca047c187035e0ec4369825704b606ac14f829d0532125c32f819f011e162423b88a3087e050409f811707a6019417f83150a3e481454d408f830e06bc12d865f053e023c4ce894105ee2682047c187035e0a7c12d865f0b3e126c047465f8296193e81885308c83356468181e11a0d18f69418f948873163c21c4637988e2fb41288c5a8c2b3c046a482411ced184e0b591e48bbb184c1b08a69167e0bdc59a413d835608a409e45d1873205443bf813c8b3f26944d482f7128501b62cf806d1c46334c7998d731c963c4c792840b08fe077c30a406d84a2384470c8d6500da32422cfcf031df23bbc6b6806d19850b6e7b182db1e063be47828d6d1c7e18ec831812c85b71a7416d82511c4a384470c8dc71aca389c31d85d90bfa11fc3a0867f103a197a16dce2305b63cd2131c58b06f609446698d731c963cb41318f128b1b1184021924a86f70dec781458b9c3a38446e38c9122ee388a2c1ce0b1dca09447854223881e088a1a6c363069915f60c38892889f096412d900c87af0f5c7778cb70d9a1b4c2278eea87af20142268cc118fa13ac1eb457b84b606ba2bac29f053a0a644a945579ef61d5229ec73906921ddc4494531853a0a64180c30106220c5417f8a9a86030c042ba45238a464692254c33706d9061e14e829f030e12a4260452b9c3a371c0f68c908a37208c1208f350a333b6c1658dba89c739a46c882cb1d19130608d898c89531a4414e8fe92536061c14f857a830f0c440c344518cf21dda1fac11b024a253a1d1c58721090e8633c811b1369061e1d181890746061c130829f0532046c4b283a107e90e8e14f829d053214aa0c3c29f023604940c3829d0532293c3488fe9253629041828a4c830f0e8c14c829d029606240c3852308a21a447f4876c88a30c4c4f343a385320a7c25484c107461142260c267024a0a7414c8a4f1fd218da254c29f0235114608d896488731fac143410b830e1c5c08543f18f621fe43d487d3081a20dc32d85d087a3103440a878d09950f3604e82590ed23d4c597437f9e6a1c9c796434d86d21dba105cca91a423a8c7508d6704163a7218cc34d0b1a09241278bda85f71934320832a85db24c41bf8807033a1c3c49642e3902e2512153c057003d05d60ba867706ca0c541718fd3129505d60c4867682370a9c08d836b07a20a9c1b582fa823705d408d831505d905d608d82a706d6062449e411b854e0dac08d8357024a262c171817525e50b8e37b8703079905d641d8feb106a3f6c08d82a706d604944c585790e5a05d433c83570e9a26243bb85310e261bfc18c905d2246409c2958671092e183437584a8854f0b8c4bb82a705c60c544b842e3854e0b8c17dc31b0df50b8e17d82e287a324c41bfc31512490bee08d857906ae4054856893105db06244a542e3854e0b8c0c490bf0c790b8e15382e3127a0c544a542e3823604942bb42a7823606341538979129a0dfc4dd868b032a24ca153c18d032a046c15382e306fe3c543ea893085c7247418d894a854f248c18d8976823719e408d897506d626142408189062624b208dc679064a0db40ca818d125a251c91a89b0822b046c08a82f710d505160a4858b0af22d3c39787fb0f364aac3d091ca8237046c153884c8237046c0a242a78312214a08dc18d10a5045608d884d022a0516189885c8237065c4324115833a2192053c115032a04541dd81150ad2159c27284e70a32146c1da80a706a20d3c12b82fb0565029e2ab8569022a0a9c053807102e649ec26040a7822a0f0489b84e1014e058c0c6819d05c605fa08ad1370236))) (q (q (ReplayFast.packedGroup 6 0xb5c48140d186d605b44314083816a1e8c015867906da05440b4816502da042c19a8337067e043c29d81310b2e15cc2b8833f066e21043d18087044e24147ef826f0d32192c22384750bce2104041867b02a60b2c69a40839082021c33c80fd22da00ec26c80d10106067a0a9c67b1bc20b2c6998d0522ee31aa098c6790ef2208a087c36d016a00ac0b481650f46042c19b810f049a04c474b82bd1b3904c605a836d02d20594015810b021e093419b83350cf204c413785730ef244fa098c0b506da05a40b2802b0216043c19b833502623e144168153210e0bfc1e2415386da02d4015816902ca1e8c0b6884102160cd419b8f85105a0f248d18229067e054423a89e102ae0f340a94157898a03b440c828482a7021c33c819f09b2150c29186f50c4504c61b680b5005605a40b287a302da21040858151067e043c1268227066e021c33c813122da00ec1e480d1071211d44f080fd033e020c26c40d182a60342098c1310596209463d41319d2238ac65391771d25043e1b680b5005605a40b287a302160cdc10a410b8f46042c427810f02620b5c1fc41318f46042c427824105ae361a087c7a30216213c16b8cde82171e8c05e810b19de08d416b8d5c82171e8c05e8d0905ae337205ec233049a0e32015c0b50cf2057c1b6802b02a205a40b690cf1f3202f41ee8cca817b165c3bc91aa805719ac22380b506da05440b4816502da042c0878131017a0bac85a903d0b9e17ac9278157067611540158183088a37ba0c1c2df090500ae0b281690056091411782df19b900ae0b48165005602d4400818319b233dc67d84eb08120f6435887d716ea2ca437f88150516186a0c1c2331aea37546e884eb0d6212ac20489451ac62d44072842e82af02f42a78deb05920b2c1f9413186da059405a815102d205b40858445066e0642087c36d0cf2165c2298779066e30c2085c66b062217a4828903d0c8e114a05ac3bb02ca05a40b680b50216043c09881358f2a4142098c3bb088a05940858aca821f0db40a8850f0abe15848cf88fb17a60bf416f8c608217042c05a866b077605b40b4836d02a2059433c8f990bda44bc80c8841014e1cf421e903d13c2040426c808306f5042e05a83bb02da0db40a8859902163e640538cca821702d40b283a90f3a2b2a05ac10f075202d41dd836d02164b5205ac0b5077605a41b681650cf204c2087c10f02160eec0b4836d02ca19e41cb857302630f4419b8156821f0eec05a81890262043c2a641318cf20eec085836d016a0e5c2b9818b0546080c0c48841226e40640b6816902ca0a1c0c180d90262494433c877906da13ec2a6874b2422147c21884d90d0a04d425c8f2504823552098c5810a99042e1dd816906da05440b2826704ba09a409883d3244e0ea405a810b0a36138a05ac841226e40641dd816d02d2059433c80b508ea04041aa43d384ba05a41d484dc87a31de426e4355833e0f7c342413187760db4133825d02a21cec1aa82ab02620f360c4854c826309741dd836d04ce054439d83550de2170427285bb02da19e405a89e1093a1a6a05ac3bb016a12cc4248125062a29d205ac66b07120eec0b4836d02ca19e41d481310202135c05a871907e90ea61dd8444826336ec3fa88411c46137419b8130873f10342fd83d10c310e3674482d702ca3632050c0a1013221e21bdc593033d0cc62f486890b2e414486483990e150c5e140876104f90c462b28ac710964b0a180c3f509810bf62f4873f094e1c32175c0710d8608bc1198ba08547019415142db851e0822168c2d1057e3a3a156c1a703560caa14fc4b51d190a761028bf28533183c1218f0085230c5c445824b0486385212fc8f51a4d08264c482090d0d0966104898883f3162480440b5931202d40c781f8841306240cb893d05ee26120fcc98503f2062417b893c83f30c6c176415580ca05520abc6790b6905064aa84a512b904ce47388fe80cb0a64007912f001e0a640d985310532003c03283a9030e0a64007813325be0a7403281410dae1b540db915b04ae096431e901b22da0dec1b185bd065220220a0c13300ca0a64007819704ba0ea4113843f0b8a06d2099c67900ca0a7c14e8531033e043e099844e80cb043c0328299001e061c0d98eaa822f0bdc534410f801e0a7414c81b306d20d741b1810f15e9019600782990366019414c800f030e0a7c08786d70a0a06dc23a86d3036a32b48b68f7d25be0e8c2d98615085e003476783d7056a07e2087c00f030e0a6429892df0722034e9418720816b24f486e898880cb0a6414e800f0dae1b4c032408f81a641c2036c04120dd01960db81b322da0e34217806c801f0a7414c8301001e19e414e8065073e1dda032c08f00ca061c00786cd05321b0405a828702d6058c0ae829d0fd60cc433c810f08860ffc11d829f084e1f72087c10f069502d60478163053e023c05a90c5053a061c33c8065001e1b3412f87dd019e1b9c087c53d0e4102d61ff829f030e023c032800f0dae1b34043812b04be074419886d305d608ec14882990b1202d4057801f022e055c08782090282473c297856b083105061ff8189053e0a740a083110c91050614c8575153e0c5452f410f87a63d6c207820112a901b61b483630b7a2cfc3088b16801f14c403683ff0256003c36786c9011e061c14f829914a6) (ReplayFast.packedGroup 6 0xcb626684c707d10ca6045882a86471f740928aca8623019401540c5a37e1722061c1ab0b6d0016061800501890c36753824d1a910bfe1248c7085fb092c12a8c6885d71b4426c423f8c7218b20f7c24b047e361a0e2c1ef03890b8e195887b236246cc2f8821685bf36341188d9a85bb0b7435787de85bb3bc43568e9e85873a8c77d86a71dfd085e1e581ef11ba1a0c33a41c587ca071476441ef87ca092c1188e88838b08fc72f418f9cae08f4693411f919636a46e2410b80b2443403440d3906220a447e406980b200840348125108249ec89790df03b2034c39f810b059207e2085c3c1024a305c246850111cd034e02c90df001a49ec09282b505660e1406990df007644bc0c78f5c80d343a437790e11082123a02cc3c1024a042c02c90ef1556191c2f4904711750166085911f02c6042c1e0812500b201a206ac95d013e24da034c125078222540cc816b02ba2fdc46f822f06923e942b8822902c606540c6819d0772042c377858f111203542f188bb0e86180c10b82850b4e0a440e28fb900d2047c191817b86be05ea0e2cf6302150356085819d033204941e0889502d605745fb88df045e0d247d2858f1112058c0ca818d01d2485c06a81ef023f01a418680e08217237c0858021024a047c1a48b2f0de641dc00c411f82160b240108589078204940e2811f0b8e116418c8550838b049408487dc823f042c1648647023e00842c48195033a0f0409281990b8e05cc16581110242454c01c80d5246225144ae901f12c5047e08580210b12065409284e111be191c16482c309f63fb4084811f0a1e144c28a82db0772066416e90c90f3e1acc1e0812500420b2c47b861d03890b767a7889e85b73e241a48fa885870b2432380210b0a13841e0812508da116422f91ad0ae20d2437982c30aa506b60d682a90d1a1e7a165c3e31fe10b262b785630ad215741a390c885731ce4597422185ba0b7c700410b878204942e38aaa81a31e8c0688221021504961df81248563165424542998b1219aa146c6bf14dd0a1e136810284d3126c4e542678baa0e7a12cc3570742046c3f089be824b19e4092877684a711a443841258cf204941b68fb50a9904960c4812503261202092c259032609a413386790eee060433c835704a604944a542698326049449c8125060a252a133c1250326253208bc1171669060637b91d1030109660c9825884a73fbc7df4221866e33820f7cfb90e11072e59582e2831f1b14867413182a2162438d40bd82620b5c05e8d7683032184092832882f7304c50d82f713910046008801313d104c616f83bc821f008c035410d840e18ba068c215021a0934068410d821e05ea045c28917ae04c43e58d5f0496352c3d18d61021a3e442d9808b057e34ea098c289049a09241198f031d161e8c79a8131008a285428c4131849a092478182890f463cd41198e8b1f2216cc04582bf1db504360228a15104501663778589029a05cc7c9911f17ee2254195822f069202cc7d28fd50522411c043871b0bc603a409880b523fe102402c8349068204343b6851309ee1c22086cf9304de08640f789551f6e1c2202cc14d1faa1624059810d019a1dec0cb85a50eea0164855886682631bbc0a6858902e63e4c88f808717ee2254195822f208e1c6c2f183491faa02cc1a086dd04de08640f78131032a1c244b0911d08f62752098c953062a2582086c7c70a1a27847b040b5826202d4066c199031e26da05ac1310332063414680b502ae0a24086832b17ee2aac0b5822f070e06740ae83c3118615ac7c180cd006e163c309809f0876236414840cd831a06540ce8199051204341958bf7155608bc114815d055a072c9738217044209bc06682910c263f5400684db026e188c378841a82af0c344b040b5826206340ce819913621d14144810d06562fdc555816b045e04c41c3819d0332058c0ae80b50876055a05ac289021a2fdc5558387016a0a4422b815791860f0a05ac9a513620a24086832b17ee2aac35786b1019a128407485ff132a3d847db80b5128a3d8c4d986fd053104c6144810d1556094c098815d17ee0cac11781570e723f54148816b13c20e646f180b30756137a0abc2891556094c09880b3021a0cac5fb822f05b61ecc04f826702ae0602133c289021a0cac5558bf7045e094c09880b305b61ecc04f815714cd094e2cd819b05b61f3a098c289021a0cac5fb8aab013a05ac117815d026202d48088399171a05ac063851f0e3a27bc3ab422f813a3dec5978030831f06740c687b305ee25220c1c9b91679033635786a90199055e015818f02631de4000824b24ed04364478890819b3bfc1218e1e816b4abc92a402b8cf202d40158083019a05a40ab40cd816a00ac04180cd077e05a40b2839b04a61ca2066c131010600ac05a8679021a1bbc0c180cd077e1cc47bb833705623dec60385890df205a40cc84770e1a227c3e0911a83070db419b873082af1df43a741318262020c01580b514561cc40b2815682e305a415c413182ca020c01580b502621cc40abc083066e302c1b6413182d20ae41968df3059602f68fe824d1afd020e01580b5010603340b480bd026103466c482d702e102f642087a302ca034405e884f05ae33bc6c341538a262042098c0b50056020c09883bf0f9634ba098c083019a210401580d0821f)) (q (ReplayFast.packedGroup 6 0x243688f02851b002416a8cbd0542085c43d8ea3001e183410f826d1ad6040c2678f031f1a0a3415542d58012085c6a2800f0102084c7c68efb1dd6002407280fd1ad612ac77942a781ca35aa10bc009042e09ee0778cbc842f002416a8efb0d3a085c775882704f638ea10bc00906220b54150800f0d3a3e3420184cf0dba009406f8d6a804b002477d8ea303b2376c71d826f053e00941498dad0f7243a440982170c3509ee00482d51df60a84751827b01c63c0c6b586bf054d09ee004802905aa3bec206831105423a8c0ec869d0dba0a7c13d8d6a8623002416a82a11d461a741868e3b07563b8407b82790db90c3600483019df6209c17cc8411dd50b5600482a11d460764007862b2346081c8e18cbd1c763bac02880291e061aec3688eff1de64b6c20587a685773bfc35d8f0285573bac153c0dd1dfd0a7e149917b117d003e059800e800b01ac3c3878d03821e5c3fb87bb230a00142d582931c760de414cc26b1dc1003e0048299001d090600480271de61a7477d86dd081e175c3d28240853703bc55542998166210495f426783c60b9468d425f80123c0a12cc2e50bf6345a129c26d1c7509061378e3a847300241868f008323002455586c522a9060600481812285061e642824f18d1028e00485e921d2058c87791ad0632191c33681870322028c2ce87b504720d0c004859d247e1bb47ca4239801243a40b181870146455400480690772403a051c009032243a40b190ef0c8e17a43368319235a02ec2c480a2844700248aa4191801243a40b190ef0c8e41442f4866d030e13cc278915500121b2c03487b508e5028e32385e92192028c5e285cc830f0024874816321de455418c80bb0c8e17a433685890cf21c1c3bb86ed06610606004825f0486092467c417180122a2a0b7c00909ca1dac0d586470a8d05b600486cb0d6e1b1c07981699dde3aa46b68efd1e0a037466140a780ca05a40b68199014d05b607b808702da16c48df90bd02a217a42f086e104de09d434980ef001202b405888ad17ca401444f8428814f00240b685b1237e066c05980a7112a2fdc07b86e30dbe178c802853d044905b62f685e7100505a600488ae828305044ab4165801223c20afc29b12c1051e00485e3000e22ec1a741378012488a09ac89517ee08ba092c8e901fd04760048b968237019475140ff8012003a068c0090761032e0048892815338941288f32814f12fc817400f801e2aaa04ace8b04aa3472045c23d1191020e00483288057064c3f640098056002405480cb0056020c1dd87a281070c4400480a901060494045927b012a029c746409585ae0252004c169001204946b08165023500260b4800902bd032e1dd829e80130024092816921d21eac42140a784663b3204ac125181202546cf8233046a2fc408d40958012020c09282d705aa0afc6c88ddd19d639a2015c36d001305940928009010636440158d830472029a015c02b0012054409a8083024a210480c81651b2232046d98db70baa0254053c16919d902565e980a7048202546dd80ff0bda36d43678299207903266698f131e5a357c725837f04cd00ae01580c902de49ec04540c98056002404181251b222fec6cf402b8012020c092829f02de36441f58d9e8013051c3848009022204741b5854c80130024088811d024a402c06580c880130604092816901060c442a585ed010e0444068833b066605c40068009225e21048d584b7028e04740a8836b0cf205b4015819f199643d433689e10b7e1c6c20086f1055604dc2a28524830305a4188808a828f04440a88083024a13842c381811fee13ec287884103220cec1298146830305a40888587023a0dac0af83a310221e8c92885210406145417c854c82bf00ac0c3829e823b0544041812502be1c2427085870326456c08e853f20921bb46188fa504a613720afc36b0312060409a8083024a3a3466b819302d200ac0af8d610d3a210411982411e2e3b3479a901905461ae43678f3104063cdc79382231c990346041812501a108061008f2c826b05a412c8135024a020c68182d50576358469d911f09b9096689b8258806f00dc04c82a6853f020c092854a82bf020c092829e826b049405483010106152c03281250602020c05484dd108a057c09a84ec82bf049405483010106057c26e4301a26e02a412cc03b02e3437c045411b824a0b5c676408b810604940458ecb103e34ba068c4e3104608cc41040c985da046c44640bd8fb62a42041c31102ca020c3d18125120202f42544083817a020c1b640bd817a13fc05e8021010e04940af86630192034405e836b15ca002c86f8647113e49bc1d940d1817a00840af836b15ca002c86f85890c8e04941c080d1109612f405140d1817a0dac572800b21be00842c48647024a118c25e833c817b05a405e836b0e1249ac2708587045a005c37380d1014617d401540d18f462fa205ec16501a202f40b8408382ca0cdc1ab835f01520964114812501060194410916f011509661af80a906ae210419b8125010605b427d8065217a20841268301066a09644a2433586ae049419b80651042022c86f803b066a435c13682f30a990d7e19b812502d2208a1abc125066e1422180c18903260c021aacdbb1b7a1a7c6db43478a26424219fc09d02ba00c47ea8650814708b49378f7b0145) (ReplayFast.packedGroup 6 0x22455740338012008c5558e011d4607c413d402380123a8c0198e3b004607940f38cbd23463bea011c009002635ac02a8ea3004a3bfc8c287a90f5e1e4c3c6879900921aa41618ef300c646cc07e802280c70024779821301ee008e0048cbd1de6004c6b5800f1a8a024c0118dab0cf20304201847d00fe1342024c009002635ac0128eff230a1ebc3cc805500c6351404980c108fe3bcc024830d01fa32f2024c009002635ac0128eff00aa46143d787991a8a024c060847f1de611f43c6800f234632f46d581590cf24642019c009001e025c0aa807300922abc1b88efb00d632f40c9803280d700242068061836e3baa024c00900c2025c0aa887b04d63b840098d6b1d46009477f800f187630fc103820503923bec65e810312da037424b82e905ce01ac7758411080e01242f9832d0fde1f943d940738012018404b815510f609ac0f6820700e507b60048ee11d46003c0cc83ab154905560048025180a0b0a04bc009004a003c04b810d0585025e00481d91d46003c04b837103fa3bea04bc009004a3a8c009800f0846025c07e8cbd03fe043477d40978012009477f8ea3002635ac0078ef308fe06641458b2480c3002475180611df6025c0ff827a812f0024012806105863bec0098d6b1d463bfc007809702aa32f406e8eeb1f1a06dc23081c91de606a64b6840f00d50556004800f01e608147798aaf036e102477540978012009403082c31df63bfc75180131ad6003c2118073036e2aec775847f01ba3bcc0798cbc80e70024201802505863bec751800f0102072465e896d00d701ac184830f1e920a4a035c0730c360c1c6df4061840e46ca012c00900c238ec0358025040e09bc8d9887a804b002475180611c7609e477083ab00123bec0308e3b00d6025c65e826f10f603dc779840f1d461ac40ff8199002635ac00780251549025e004821680d7002403088c11c75018600480131ad63a8c02a809701ee03f443d8cbd03ca01843c381c1037e09cc1728ee080c30024030809701ee2aac2f38d4501fa32f40118ea303ca004c6b5805500d6051e09d8f3b1b59025e00480610026025c1538102811300240444097801201842ff809706560bec062809d04e605540a8814682ab00247808009044204be0b18dac8237178c45d4097a2f20182031c00901de32f4007819302c6141c3f640618012004c6b58ea31df6194c2fd81e70f621fe4031887b065603bc07b8cbd1de61cdc20786b11b5a018430b406380123bec0318cbd1d46004c6b580fd1de60dd41d582731dc1018e0048ea3002635ac32987af0f1a1ea43c981e700c635145558023012636ac6d284031dd63e3403fc4470155018e00480131ad6194c3d887f903ce17ec07b8ef30e6e1ac42078dad20ca185c70080618ba6017e8748f00802703b4009403583ca014430440138012039465e80df1a8a008c075887b1de63a8c01a8eeb0816004a01ac00901d6037c4208aaa802709b413a8e3b1dfe0794437400f8012046c00482a1197a003c77580131de6102c01481ed006a017c6b5806300c23c0a031c009197a01341448eeb1de6102c014869d1df610bc36e81ff117e09e413786910f0e3b847398ab50f2e025c14f8379017d0186004869d0d763bfc23f81fb117e1e1c3c687970f760f9c149809707560a64739405f8512004c15081ed01be0a1a009c009001e3bac1508cbd05563c0c77d86d70d7e3a8c77f80dd01da35aa007c06500120a8465e8013051a07b401a800f1882017c031806100fe04bc7008241065504be7c6907f068e3e8203fc0f70519017e021805f0c0a075c36e85af099e0fa202fc009008606a40db832b013a007c34688f11ebe3db4067807f254e01641e74013851a037c00482a1197a0aac14680430bca097c3698ea3187a31040f682d5006a004c8cc81fb21061aec77f8ef30c0606a46b5847f157a017c09784170e3e0bc40aa822f0505017e004801f013a0b8a009c00905560a34021825f0da63a8c35d8eff1de60a8465e81ed035200d4009805f20e235ac23f81d103f62af454c830903322a8a146c00905190a1e004828710f50a8603280fd00120a8436e80ef054f468c55542a1801207b410bc26f01de21ea0f6c0091c7607b465e80ef0012085c775828d80ca00d40db8aaa842f002471d81ed197a085c07d80091df607b465e8ea3054e00240f385d50bf607b465e869d0ca61ec43fc8617081203f47794217801238ec0f68cbd042e0a8414d4217801238ec0f691a3197907b6004821703ca07b4751828d1df5085e0048035001e0aec10b8403058a3bac7c682d51df6103c7798f030dae0c4607b8aaa85ab00240078f8d2386097c3698aaa858b002434e882708163bec1558ef28577002401480270575085e0048051006a1a74037878f0ff2085c77d88270d7a0aee77581b71c01085e10b82a180120a363698f02842f0024751886f057500d6004800f03b20a8410b8e0115560a3477d86270c560aac8398ef31dd6177c01a82c5197a102c06f8d6b117e1e243e983db09d200248f3899b21150b1600482a1042e0a6a146c0090542085c55580ef00121834150821715560cac7008cbd01ee090210bc009042e0a3477d421780120b5465e82a1042e21ec6a28ea303b2003c31582071f1a38ec77582ab1de6040c205827509963bfc16287868557)))) (q (q (q (ReplayFast.packedGroup 6 0x99a016c00900ae19c4011801123461b7401d8ef31d461aa4007809900da162401b898707563b840c280db087620e2013c00f002600240088027197a008c77982111e860c02013c011001e009a011c009005a32f4012800f006a19e44ae802302c636b409d804905d9008e00480231d46009401e800f006a254c1d58ee110f601341358e3a809b0024012800f006a3c0c026895f0da23bec0168cbd0022209c030404d8012008c7518025007a003c01a828f12a500d601e800f041200240118ea3051e00240118ea307563b8433c8f03007a00b465e80250022003c02686d1040e38ec96d80510f5e1e3401a8d45021e04e4183839d033d00d6004802d197a008c751841f02c63bac6d68029027600d2026c00900463a8c1d58ee1005a32f40088efb043e09dc6b580dd05f101260c48156807b0024024803d032a0e9c0168cbd00463a8c012800f05da142c09d8e3b1b5a09b40b1887a809300240ca802d197a008c0088671001e0b0c2f3814705d900f600480231d46067478183b9032a0e9c0168cbd004a0044338800f1ad60bb409d8dad008a43a40b18f011a8a00f414982c30bce33241038284807b0024049802d197a008c751804d1e06009400787b90f6e204c3c58797075a36ac0608efb080611f4175402d8012008c7518011001e00ec01691a31df600f46b58195037200cc71d403d8012008c3388011005a468c16183a71d46003c01b887b032a09c40dc8ee104ce38ea01bc03b013201b401b908f031a45ca01bc19520cd00b60048011034e008c016887b009200dc007803b007a419c0948671009e026402b8c3d188201b42a4819708ca47947818189028645cc158827f09621d8c3bc403d8012008c3388011007a084c1618efb009e38ec024802d10f6009400784030842017a01ec009009e38ec0248057004600b443d801100760094338800f007a03e420184211df60b0c02fceeb0baa070c223806c809f002400881a7004600b443d8049006e015c01d8ea3004a003c61e8c41040a06e4914854302521074303852504ee0bbc770834b064e0eac54e40498012008c0168011037a360471d402d8012004401d80231d46468c77d85f7005a081471d80331ad6012478083ad101e070459b90168093004401d90e68067002400886530f621fe41d690e71e0100b68b68010804f083c0094023801200940088023041e08441018cbd1df638ec0738051231e1ebc3d8878d0ff2009c77585d5081a18648dd867500be36b2013c8410021009601280090022009c65e81d922d9009e0048ea303b200440ff8f851df500960ec8023801e004e01982a2802300247008013004600440128cbd00ae009c2bd8aaa804f00240ec80f903ee3bea012c00903e2077c01340118012004c0128aab0656008c7008c3d1882058c6d682c71da2004402480d9005a08ba024c00915560cac0078c3d188245fc244804780620d24117401181ae0044016c349067d00960048e01004a32f401180130342003c130825b04ca38ec73981af0bfa463c31f80990f5200b477583c70bbe1fcc37280870066479c151821d21160b4c2f18dad007e3ce43c1814d0d1a121c21a402d88c2010c8374025804a004a013cea304c238ea011c0090026008c65e80258012015c700908b05a6021c6d680390212007401b81ae804700240128ea31c02004c12d8023035d009600480671de6004c7008671001e0a2435481f10656009436e912b12bd0096004801305120cac129800900260a240508aab065638040f88ef30d52009c61e8c4110de142c2058089074e3bac22d825f00620ae4228400580123a8c6b5802500123bcc354847f009a0012012c009027604ba009c00900263804011c2d3025d004e0048d6b1c02351455581af0046004c0128cbd0daa0024026802d0126003c12b8e3b03be1c8c8c2847d0f5e1e34037840309aa111c0ac402580122aac0278013801206bc5558e011df600940f08012804b00240d78aab04ae00240128eeb078e38046a2802d01262aac0d086711c7601548c287a90f02041401991e721163eac373853505ea097a019c00907823c0a012c0091df635140d78aab004a32f400980091c020b4c5038dad23ce100c02340258012380421082d323ce011c6d64023801235ac6a28ef30126095c71d81dd1105004e12b8e3a801f002400780490012004c6b58023006606bc00782571c76097477f8e011a8a024c0ef8883004900ce004800f004a00240318cbd001200cc0118d45001e004c6b58297036e3bac226838a80c703ec00740338012003c019804981f632f2019c00900663bec80c800e8067002403388d0804b0404779402381ea003e00480251dfe3a8c0118aab001e1aa4035400f8012008c555832b004a3bfc75180131ad6003c0318cbd00e60124779847f033200cc03f8b25084627ec0448b1280670024011803300e601247798e0100c632f401381d91556009477f8ea31c7621bc059808880ff0024135900280e700240118e010066018c65e802703b22aac0128eff1d46004c6b58efb0bae073c207806b81ee3bca031c009053500ce0048023155638040128eff1d46004c6b5800f00663bec0f980491de611fc55d8423155e103c13d404980120c42019c00900462aac012803301de32f407b80091dfe004c6b5800f1de611fc55d842313f6) (ReplayFast.packedGroup 6 0x2476f40e780123bba071c0091cd903760048e9c81b7002471a40d980123b9a06bc0091dd9034e0048ef48193002475240c1801232fa05fc0091c0d02de0048cf4816b00246fd40ab801206ba053c009190d0286004832a813300246d7409780123b4a04ac009186d024e0048c34811300240b9408780120d4203fc0091d4101d60048ea680e7002474f4071801231b2037c009192501b60048d2080d70024654406980120d4a031c0090695017e0048e6e808f002473840458012326a01fc00918e900ee0048ef8803b0024661401b80123aa200cc00907850036124824d0009000e004800b02a2006419483b90332006c006819502ce00ec7ca8841031a4abc7c180030e5611e408881cb063d000e004816708f243a40228329102204642d1851124e21dcc01f80030d7e134c24a80d7003900fe0bd831b007b0c0c4b7403b9e7616cc96f80451e72042409092111021006e0048151108205cc31e858720360dba00cc009004249ec0fc90de801b0024457887b00d20ee4340400b8012002c031805f008e00fc420801b031a00041dc800d004249ec08580190b1216a406986cb007600f40fa400d80be003200cc009004249ec00c8ae4807f002401f9154808f0024005805f00c6011c01f8e0715163aa47c48067848e0012023c009008e018e004800b121a017e1b4835d1609002e004805f00c60f0401f800b008f44340b18f8f1f2616c48df81c505ae0152005c009007e21041e08369001a008408590df24f6002c2d48ae50d9607d439f9226801b0024002887b001a011c6038f90807f0f0402c803f00c1018e004838f00bf017c0cc88d680c3002455581350655017e0c6924c80af00247cc90cf0c86191443e842d0ae101560048055000a362c11a8d9480ab07bc16f405385fa32c2001c00300a3002402887c91a81014612a88728007000c027ceb90492354a026c00909e90126125895a808f00240068f910b62439c02391bf038a0b4411a82bf1cc5011e004823905a20afc1268d30801b0024005800d0082011443d822d0b820ad4601824d0aa900fe00480cf01462c6201ecf990c8621441dc876d02a63daa01dc82d06f900de0048ef11d0608dc709402f80121c82016c00900e214dc11e816080030024000402980124512012c0090066455454581ab17ca00b401780250dc21a3c34980a515ce1b6c013c00902c6011c1604025801200a4013802522aa2a2c0168021007600f407181db0b7a05b2014c00922aa2a2c7c48033004e00945f2802d0b1e492c0ed803f006e17a41608341069200a435b82850b4e00bc018402980124554545924b008600a42178679028100de0048a8b0c8e00b4336403380122a2c323802d10e900a600480291df1009e004802522aa2a2c32381ab013a00b401b85e10c06151c01386ef00661f7201bc009151609b41379155005a1b8401d803d006e05a201ec413099e163201bc009005a4554545826f0dc200ec1368037059a37ba01bc2431c22324470e8e2501ba3592012c0091516455401680370d8e009410d803b81e6163a012c009005a45545458647004a072433685b30566029c8624037801200b48aa8a8b013a191c0128033224a00dc13786e102361f7201bc00922aa2a2c016866f119a029c2c74033807e02dc053866c804b0024012402d801245545458f8908ba2f9423780330cc619840d58467005900ce004915515162f94017802705920b6a016d125005900be00488ed188d00b60a8869480531c5475f4027801244bc012d00501463f02011c2950046095c04a402380461f1412a820119a5008e011802504aa32b406440259aa2357c6ac8c731a0e1764206802900a217ec8b24023804609546a88d5918e6341c02883f100ea0ed46a6402399a6032409d90e91b75004e2e68776801f002477a863b001d00462cb81a50ed9003e0048cb91dea38dc0298e9e800b19e4001c009000a3c0c1dc8ee1031a003c0ca82ed07823a8c1d38003065621ec0b180411b5a04ec65e91a303723bec11f8e3b04fa0964358906f0132419c77984af22e5000e004800f000a3c0c1dc8ee1032a0bb41e08ea3074e000c77f864d04ea09bc6b58e3b00aa078c17286e90f5a1ebc3e187990026004405f838301220c941164013863626c2008c00900063bfc00282751ad63c0c1dc8ee102f205dc1e08ea3074e003c1378e3b03c60b9437481c10f6e0a4c34e80b50f5e1e643d481a300aa06541768115187a310417b896f05e60a944208eeb00223514020924b013e08ba008c5330f26024c01780c10f0202ac90e8113020e1ff2002c0091e06000c77f901300121ddc78140038006004400780050406004a002c0090046001475140238012000c0118ef3004a0044338800f0dba1b7c8d18207236632f40db8d4507c621fc77540058012008c77986a900060094008800f12be081410381c9197a06a477d40038012008c77980251c76009c75186a9005a32f428590030012000c0118ef31c76009c75186a9004a00b465e850b074e004433882711ce619f43a68f03000a1f3c2cd8778800b002443d80411079000e004802d197a38ec01380231de63a8c35480251ad604b4441863f0006024c73980051a8900b60048e3b004e3a8c0118ef30d52004401d91a31df600d4770802d006635aa016c009005a09c443d40358756)) (q (ReplayFast.packedGroup 6 0x45e001811682ef000c1a6417180060c5a0afc0030411052e001814a82af000c4b4414d800617720a4c0030fa1051e001854c827f000c52241358006469a099c003233d04a60018a62824f000c4c4412580061df208ec003167d044e0018b20820f000c50440ff80062bca073c00315dd0386001877a81ab000c53240cf8006299a066c00314ad032e0018a68817f000c4e340af80062ce2054c003166501e6399840d0265005e00b855d0ad2158c2b7806500f211b4420811102a2432204fc841025d01e60328841002e0544030405d9082044200bc841000601e404f80a90d9a02ec35a86610bd6005c33c805d02f6004c01d8777039a1d745a040a9813e21040328024813f210403c80fe802f000c03c81b7002e132422f82a3025d005e03c81b7002e019402ec129025e076c234401780ca01e40db84bb0bd619e404f80030222089c00b80bb0976159c2b0855b199619e401286b50eee004c39a875d1682074c0e3805c81471b14019409f8076058204cc0030eed01e6420807908da019433c80a1013a00ec5974079800611b422d8461008611ac44c80990a2e139c27080a3039e069404f81ab013a0494151801f106601e4219409f8132027c051c4e1074a3e2a04fc46d01ea073a04cc46d08b611ac2b8884100ca046a04bc3670009023621780588117000c3be81550106433c111408782461b2c004407586e605241ad872f1fe63dbc3de832f1f9901a6093837702f9018e25188f31fba410202cc06300b1019e1b1800480b3000c02c818914020c6c58a405980062984033805905ee2c52033c003033625f2031c31500c6064c4cc406380063d9a02cc00316220c545a9405182a2055c0598088809f000c3be800080971b14363801c809301cc035840b01b90106206810a8077000c39c8777001500be723840d1c810076073801d081600ea011c65d248d006e1268255025e133c7c6801b0da203f407681e080430144027800480330d9400040118ada0222001c1990005002e01280488007000c00580590782012a005c0030022032c0ce800b217600640b18003033a002c0118295004218d4017902b064500be7db8fb907c2492a010c0030022067400580230032096c14a825702c609740ca818d0082492c2c7804303d2162c0ef80e102be04fc1aa82f7138100660178011833a00440018019001600840338029076a191c0dc873b02ee017633187070e8d006600590bb001601741a080190c8e00440018ff120a2070c0088003052a095c4b08641026a093c6e381eb1c39017603a8011800600440ce816302ba017488f832280bb002c031808700d100460ce800300ce019432380211fe201740084067803205c462e82228093022c0248067017d012602492768117006c0248eca80bb017400540878016000c1a283b502e1010600580110082017600181630e7a01740658349120101760b1905106450046005818d0006025c0458387001605440438163013200440a388d48023002c0a88003012e0064043825d04ae06542c4811d03963f547d2808d085e40b402e842b08f606540058447000603540d480a9013e388c70c86a10021027e12886651e5a149c789408d832a002c001808d03d2035204cc00b000642ec04bc3b900b206e2045c29504320064135817080eb000c014404b819e1d1c0b180a3025d010685d800a805f000c0684011861625b2001c19d000606cc0088387005d0046008829500310046008802f833a002a008c08b1f2644341e081630022018c1f7814d042a092c0178097057a0262017c163123606340ce802e8023022c0b1891b02d63e4c8868f8f0b6601041e081a70022027c025924b00aa0b5c0e2404b85520b8434e8163031a06740ec83a7015e00bc00f804b03a203340df81c10f6e0a4c6ce82cf00e903367248107049638c204fc195031a0674089802f013e03340bf8fc7101a0c144e1417f82fe0c6c540409f813e03368ae87e915c500be541809f0fcd00460ce8773011601041e08597033a1dc439c802f07de02748678151214a06540b1925122f20754008875f035a2ba430980cd03da1ecc84087ed1f8e25120f6cb2b10b21abc79540cd90ce2cac42c8f1d0d5a3c8a008c01108ae1f1c066408b833a000a011c3870031000e0018023052a44ba011c003078244dc00090191082022c01140098012176a0f3c0090b5106b600481ac83cb002416e40c580120312061c0090185071600481c4827f002409f41e380120eda0f0c0090415077e0048262823f002408f41dd80120ab20edc0090631073e00488948397002431b41c9801216b20e1c0090f7d04ce0048132837b002417d41b980123e520d7c0090ba106a600482d8802b002400a41a5801208ea0d1c0091179068600488ce833f00244444197801222aa0c2c009116105ee00488b482f300243b5417780122482091c009024505ce004829082db00242e540e9801203a20b4c009056d059e00486308177002405d416180121d620abc00917190556004896682a70024787414d8012300a0a3c0091165050e004887a8283002435941358012418a097c0091555033e00480ce825300248d6412180122f8a08dc00917ed04660049152822b00248a7411380121d5a088c00921dd043e0048bb0821700246a14107801238f2082c0091a7d03e60048d6881e7) (ReplayFast.packedGroup 6 0x144029804b0179014e02887db030501463d98051019e0bdc0574051809e1ecc0258a9107aa2a32025c7b305ee012c5c2404f8fc61eca025d1ef06261f6a00cc0cf00322a3a024c1930079011e34e8124808b01f401e4043820600f201fc1c9031e09241188d12801310bc02c8001001200fc021840b195e090c6464043910e3ac2004c42f00b200040218045081e22040044045910a0002021c409081a06ea020c027081a061c000824304923192013c041004e23bc6924041820a02d412280dc807300e4135805b037204240a040338066000201fce1304863ada01bc001006e10bc0dd8059081a327c11b8e0c8077000401d803f0816383c11b8e7e807f14b4000403b914e0002018c359000100be0008c73049e3242006c02f0062003406e403582ce00343b2810a8067014c17e82fe806300bc00682551d6500be6928d4f04960412013c249049e379200ec1170239006e05081110c8619142dc85b102de0484018401398f235bc2068d70801f00bc64b40099d5e103475b4007822204bc7bd86470aa5000e080803c800300f400180650002066c09240038006004c00383ed09c2104c23680430cd6030c004800f06721b1431591b30015003e0098003000e01bc20940098bd6105428e83fb0a9221c2003c003002600f4157803d0006004c0258059099e187c02090f500123ec40054003807a000c01f8013016600d47c6801b0011000e00980b3007e001c000819b027e000c1fb8b9101c1000e00980070002064c00187ed015a066c00783a502c600740288084803b0014022813b00a9003e0e780a1034601440184003802600fc00380050002077401d819b00e607942ff862902f604fc001859122f2073c1124007807e004c0038017001e0074005804100b1003e01f8007002e0024009803b21ea00ca003c03f0026003c00386df0dba18ac01d40078026011c050809d0236073c007803f03ba06f406290830d1e029401380090c4a001c112402782a205ac01385ef0d29011e007803f00262104020404580d608d40224041801243d48d9400f807e016401a8f8d001e007201ac0590026067c0b98035081e470c074403f81ee004a01ac19f000a025c024403380b2004c0028049048e00cc8bc80a68067001402c8049048e006c0438172803745e4009400f8336004c059869d00b2004c01d81d9000a077400d86d10d76189c31080490006091c11a80470066003c06c80d7016a18ec10380db006a04b4079827101f1003e0028013081602540498173040e003c23e80848067091c0ec80a7040e037c01f401b80c2004e01e8013000a023c019804f00b201740418071257e006c3688041020901c633c8013024a020a02ec04f00b200cc0098005011e0084024840b049a0412027c013025e00cc02780090bce017431581b480bb004c01e804f0206050c002827500e6064c3f683130291013e01e84cf099a013a019c09f0027004c088803301722f5405c80590026017408f80750162103403840b9806600f426284cf0cd50176019803d01da00cc363803d00ba13340008013022204340b8405d80661b1c46340338026044442080330026044493d81e6806700cc009805d0cd501c60388233008902c6082823301c5017636281548067002402e80138066004c05880090bd62352058c03d0026013c263866a802700cc01e80130172133c058805900163e3402540b9820609d43704013806600f43658009002e004a019c6471fe200cc02c803d0c8e02e443b81910c56228205cc5e10d8e131433440338172100c3238ff1002e1b147c680328173191c0258ff08163117c36386cb0986048c02c409b8eb6038203fc0f7007901d6035807500fd023e035824d00e101be267803c8027040c00985eb0cdd00fe03780c10376056c01f40518572038201dc0ef01ea023c01d809b014204840bc815d02d6332c028409b836e018607b8008807703d404780b100c23df401d40618c8e014605980f702d6002419c83ed0a22206a01dc0ad016601840e781510336037c0b180f702d6014407082290236073c36e86930075023e05991b30172032403091b30166032408d81cf035602b4058819b02ba037c0b180f702d608a402880e10d7600ec21183fd011e30740b2403b8076026a028c39900a2031c836840481931b142f08b4c81730284090817902ba1b142f088e080e701cc35786a1019101ce03986a301a5025e0b98247010f102c05a4075881a0372025c04b010d0026217800900b101a61ad924880c70fdc02c403d807a0c540af405f8cb2025a01ec701024e13e40938313137600f44db89b1024e0bb40ba812b137a06244a592bb12ee14e495b8ac2807b01a44a589b100c60bb4299869d00be049401e900b01e101a634e805f1362049c03a896f024a26ec805806880eb018c170803c80c71a744d889b7024e26ec0c4894b00c601a603a897680c7017c09289bb0312252c4db8127201601a44b7405f937a26c4093805f02ea26ea02fc9bd136226dc0938139007a055c4d484a300c6017c820897701721fec1c984fd1295055e09c81570079017e251848500bd03c64bb81270f0a1cac4dd835b0cb2491a01ec03d05d9017e3fd9040808f038c02f840b0812011402391a30d8a028407880aa82fb019494b40138dba09d40a140038006004a0bdc00325b9))) (q (q (ReplayFast.packedGroup 5 0x2c00c403581460062015c13d005500ce192814c805f22dc015402d8d3a19aa014c32502c1009634b802a803700ac95d8018802f0c947bd40158d6a0062009c6910031003e313801880130aa40154007872200aa001c007000601cc03f8009007a0004007812f0232117c020400f800e01fc040800300e60004004803d001e004c22f90cf00f1004e0078033081a2104006400f823e433c01a40098026001c03e8081001e179c2c4807b002a21440048143009a04d404d814f10b6054479d8088802b468c00085e702ee054402a805701c2020a007c013001e025a009c003000d003e2f080a30cce235400d40078b1201ec003806500d6003c0098475036e179433c819702da02ac09e80e10149004e007800700d6019403d85891fe2425c2f086450b8611cc02581b7004a014a007c00700d6019400c807b0052003c12e8f9d10a217ac00b400f8b1201ec0038065003201ac0148447002a10f433c807700ea023401b8257024a003c66a802f0e92004c0d88158802b00642f581b711aa0052014c475036e0252012c67311aa425c39f802d005204cc098401780ea00da003c07b0cf2001c012808a8013020c4288222800f01ec003809d0b1202240f384ad014e005c057400780f61624004808903ce054400b8841000d002603d809f030a002402e867900f61624056847316b63dec01c828507320262058c181004e102408c400980f606140298229013e02b493d82cb0011027e04f8474815f23540aa40ad802e11642f5807b0b12154c46a8f3d0035009603d808100ca005c0f384750d6a49ec01240a78bd61794043404380a2010a052c06511aa0342050c227005500560f180150d4a045204ec08324f6088a04bc07b025d02560b4815302da0682049c399005500ee2f69194806f00dc01d808c811f0c9402940878f8e1b7400c4085a09a0062008c559002100ae0158313010900b646a802c805700ac07f805905ee0332042c085005719e40154085809201643e6406380c6124c349801880a705dc000404f80ca0062015c0e7009227f41908b028033016400c802b009e02ba01ec05300790146028803c8103132401e407d898e00f203dc0b3007901de075803c80eb03ec01e407381fa00f2038c07b007901be03b803c80d70a5c01e406181de00f202ec0e5007901660c5803c80ab0e540d74053898a0162028c08100b1012e2128058805700f40cd805300a225b400c804f007a012c3d9812520162c241b98f150055014e00c804f1705014602483070fd9013e01e82f703361eca00cc7cf0032166c092404b8096166c3e7404b809e0c4c025404f80960c6c057404b809e) (ReplayFast.packedGroup 4 0x174039800f002a08140098007005e0bcc0508009003d0056027812f002a002a009c045028d003e001804f001e084c102808722e20a02007c003009e04bc08886470cda003c05380b0802301740308073009e004c0028093003600941418285053a00ac02d820d03ae029c0588050800b19e402c80190022005c002808e802f035486e80a88023006402780370cf2012402c803100e6017400280210046273c18e8a4b00a2126453d8085002e06140084023875e0dcc397922d0afe20d47b785030fe246a451084370109006600680310006003433c804900320c4c50b401980060174039800d006e012402c8023003229da011c00306e60bdc50d8f1516d10036001867900b2052a002c003006e0164027807300ba0084252849b0086018c0118359000a04bc014800b022200d4048822b002a046433680a7004e150422480b700da043c0f98a49028a2afa002c03b036e0014225800c8043000c01f818122e2008200cc0030062013c01989c90a6601a432a831d025e008452391a300a2006424f40338af248b432e9057107601a40318feb0a6609a42d04023800619e402480590066032c06a80bf02521cbc1b08533004500ce0018679009201640a58033003a437432e80a909de041a01bc67900b201840008031006500660be80188017)) (q (ReplayFast.packedGroup 2 0x140048313000a01240034005800a0032001c00b026e0006001802d0001003e32d80008017011c00040098006044a003c003143900160018001005a017a000c67900b20014000836906c60072002c04f00220014003803b0cf202640054007800a013c030916d025d0016002807100de014402780610176) (ReplayFast.packedGroup 0 0xc0028001001e019a001c67900b20014001801c800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26407 : (runProg 6 (evenMask 217) (s26407,get4 s26407 0) p26407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h28 h64 h78 h80 h87 h90 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26407 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3761,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u28 Z1009 28),Z5012,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1833,Z6414,Z1833,Z1833⟩,⟨(R u113 Z2604 113),Z7457,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z186,Z4100,Z186,Z186⟩,⟨(R u87 Z1197 87),(R Z5300 u124 124),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2017,(R Z6763 u64 64),Z2017,Z2017⟩,⟨(R Z2811 u23 23),(R Z7617 u64 64),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u80 Z399 80),Z4692,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u28 (R u26 Z1415 26) 28),Z5743,(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R u43 Z2214 43),Z6944,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u26 Z2962 26),Z7792,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4861 u8 8),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1591,(R Z5868 u126 126),Z1591,Z1591⟩,⟨(R u109 Z2356 109),Z7200,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3319⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨(R Z1041 u92 92),Z5037,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1876,(R Z6490 u64 64),Z1876,Z1876⟩,⟨Z2661,Z7484,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z232 65),(R Z4244 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1246,Z5373,Z1246,Z1246⟩,⟨Z2055,Z6813,Z2055,Z2055⟩,⟨Z2843,Z7655,Z2843,Z2843⟩⟩,⟨⟨(R Z509 u90 90),(R Z4739 u8 8),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u28 Z1432 28),(R Z5766 u126 126),(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u107 Z2239 107),Z6973,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3042 107),Z7837,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4880 u8 8) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1617,Z6042,Z1617,Z1617⟩,⟨(R (R Z2459 u16 16) u64 64),Z7239,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1105 22),Z5196,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u109 Z1930 109),Z6588,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2708 113),(R Z7551 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z4546 u126 126),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u26 Z1312 26),(R Z5409 u124 124),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2086,Z6854,Z2086,Z2086⟩,⟨Z2875,Z7678,Z2875,Z2875⟩⟩,⟨⟨(R u80 Z602 80),(R Z4776 u8 8),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1503,(R Z5787 u124 124),Z1503,Z1503⟩,⟨(R u107 Z2273 107),Z7003,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3176⟩,⟨⟨(R Z958 u23 23),Z4921,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u80 Z1671 80),(R Z6100 u64 64),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u113 Z2515 113),Z7399,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4016 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1180 87),Z5268,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1982,(R Z6712 u64 64),Z1982,Z1982⟩,⟨Z2763,(R Z7577 u64 64),Z2763,Z2763⟩⟩,⟨⟨Z382,(R Z4616 u126 126),Z382,Z382⟩,⟨Z1360,Z5698,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6906,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2891,Z7772,Z2891,Z2891⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4796 u8 8) u124 124),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u22 Z1528 22),(R Z5829 u124 124),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u109 Z2320 109),(R Z7036 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3246⟩,⟨⟨Z993,Z4948,Z993,Z993⟩,⟨Z1772,Z6314,Z1772,Z1772⟩,⟨(R u113 Z2549 113),Z7425,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1021,(R Z5018 u124 124),Z1021,Z1021⟩,⟨Z1849,Z6434,Z1849,Z1849⟩,⟨(R u113 Z2617 113),Z7464,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z190,(R Z4114 u126 126),Z190,Z190⟩,⟨Z1201,(R Z5305 u126 126),Z1201,Z1201⟩,⟨Z2026,Z6786,Z2026,Z2026⟩,⟨(R u87 Z2817 87),Z7628,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4702 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 Z1420 28),(R Z5747 u124 124),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u43 Z2224 43),Z6959,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7807 u64 64),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R (R Z4865 u8 8) u124 124),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1602,Z5962,Z1602,Z1602⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7216,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1083 87),(R Z5044 u124 124),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1882,Z6514,Z1882,Z1882⟩,⟨Z2670,Z7492,Z2670,Z2670⟩⟩,⟨⟨Z247,(R Z4304 u124 124),Z247,Z247⟩,⟨Z1292,(R Z5380 u126 126),Z1292,Z1292⟩,⟨Z2063,Z6820,Z2063,Z2063⟩,⟨Z2850,(R Z7659 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u107 Z542 107),(R Z4743 u8 8),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1468,Z5775,Z1468,Z1468⟩,⟨(R u43 Z2243 43),Z6977,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3073 u64 64),Z7843,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4886 u8 8) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u28 Z1626 28),Z6052,(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u49 Z2490 49),Z7257,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1109 22),Z5201,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1944,(R Z6599 u64 64),Z1944,Z1944⟩,⟨(R u113 Z2718 113),Z7562,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u87 Z332 87),Z4568,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u26 Z1316 26),Z5658,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2091,Z6870,Z2091,Z2091⟩,⟨Z2879,Z7683,Z2879,Z2879⟩⟩,⟨⟨(R u45 Z634 45),(R Z4780 u8 8),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1510,(R Z5793 u124 124),Z1510,Z1510⟩,⟨(R u45 Z2300 45),Z7007,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u87 Z967 87),Z4929,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6198,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2519 113),Z7411,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3615⟩⟩,⟨⟨⟨Z161,(R Z4036 u8 8),Z161,Z161⟩,⟨(R u87 Z1184 87),(R Z5275 u126 126),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1986,Z6719,Z1986,Z1986⟩,⟨(R Z2783 u86 86),(R Z7587 u64 64),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z386,Z4636,Z386,Z386⟩,⟨(R u28 Z1367 28),Z5708,(R u28 Z1367 28),(R u28 Z1367 28)⟩,⟨Z2155,Z6913,Z2155,Z2155⟩,⟨Z2916,Z7777,Z2916,Z2916⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4841 u8 8),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u26 (R u22 Z1537 22) 26),(R (R Z5835 u124 124) u126 126),(R u26 (R u22 Z1537 22) 26),(R u26 (R u22 Z1537 22) 26)⟩,⟨(R u109 Z2324 109),Z7138,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3261⟩,⟨⟨(R u28 Z997 28),Z4991,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1780,Z6336,Z1780,Z1780⟩,⟨(R u113 Z2553 113),Z7429,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1028,Z5023,Z1028,Z1028⟩,⟨Z1857,(R Z6448 u64 64),Z1857,Z1857⟩,⟨Z2648,(R Z7473 u64 64),Z2648,Z2648⟩⟩,⟨⟨Z194,Z4214,Z194,Z194⟩,⟨Z1219,Z5309,Z1219,Z1219⟩,⟨Z2046,(R Z6792 u64 64),Z2046,Z2046⟩,⟨(R u87 Z2822 87),Z7636,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z459,(R (R Z4722 u124 124) u126 126),Z459,Z459⟩,⟨(R u28 (R u26 Z1424 26) 28),Z5756,(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R u107 Z2228 107),Z6964,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2999,(R Z7822 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z811 80),(R Z4869 u8 8),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u87 Z1609 87),Z5984,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7226 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1097 22),(R Z5049 u126 126),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1887,(R Z6532 u64 64),Z1887,Z1887⟩,⟨Z2677,Z7510,Z2677,Z2677⟩⟩,⟨⟨(R u78 Z284 78),Z4492,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R Z1302 u90 90),(R Z5387 u124 124),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2078,Z6825,Z2078,Z2078⟩,⟨Z2859,Z7668,Z2859,Z2859⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4748 u8 8) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1490,Z5779,Z1490,Z1490⟩,⟨(R u43 Z2248 43),Z6983,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u45 Z3117 45),(R Z7848 u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u26 (R u22 Z894 22) 26),(R (R Z4895 u8 8) u124 124),(R u26 (R u22 Z894 22) 26),(R u26 (R u22 Z894 22) 26)⟩,⟨(R u80 Z1654 80),Z6065,(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u113 Z2507 113),(R Z7264 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3981 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1113 22),Z5253,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1962,(R Z6650 u64 64),Z1962,Z1962⟩,⟨(R u113 Z2726 113),Z7569,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4578 u124 124),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u28 (R u26 Z1320 26) 28),(R Z5669 u124 124),(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨Z2096,(R Z6877 u64 64),Z2096,Z2096⟩,⟨Z2883,Z7701,Z2883,Z2883⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4787 u8 8),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1516,Z5803,Z1516,Z1516⟩,⟨(R u45 Z2310 45),(R Z7021 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u87 Z979 87),Z4933,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1742,(R Z6230 u64 64),Z1742,Z1742⟩,⟨(R u49 Z2523 49),Z7416,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3632⟩⟩,⟨⟨⟨Z165,(R Z4048 u8 8),Z165,Z165⟩,⟨(R u87 Z1188 87),Z5287,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1990,Z6727,Z1990,Z1990⟩,⟨Z2787,Z7600,Z2787,Z2787⟩⟩,⟨⟨Z391,Z4656,Z391,Z391⟩,⟨Z1404,Z5713,Z1404,Z1404⟩,⟨Z2200,Z6934,Z2200,Z2200⟩,⟨(R u113 Z2934 113),Z7782,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4849 u8 8),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1573,(R Z5855 u126 126),Z1573,Z1573⟩,⟨(R u109 Z2328 109),(R Z7166 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3299⟩,⟨⟨Z1001,Z4997,Z1001,Z1001⟩,⟨(R u43 Z1789 43),Z6350,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2557 113),Z7435,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3811,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1037 u92 92),Z5032,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1867,Z6470,Z1867,Z1867⟩,⟨Z2652,(R Z7478 u64 64),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z221 65),Z4232,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1234 87),Z5356,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2050,Z6806,Z2050,Z2050⟩,⟨(R u87 Z2833 87),(R Z7642 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4730 u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u28 (R u26 Z1428 26) 28),Z5762,(R u28 (R u26 Z1428 26) 28),(R u28 (R u26 Z1428 26) 28)⟩,⟨(R u107 Z2233 107),Z6968,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3016 43),Z7833,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R (R Z4873 u8 8) u124 124),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u87 Z1613 87),Z6014,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7233,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1101 22),Z5053,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u45 Z1892 45),Z6582,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2681,Z7534,Z2681,Z2681⟩⟩,⟨⟨Z300,Z4532,Z300,Z300⟩,⟨(R u28 (R u26 Z1308 26) 28),Z5393,(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨Z2082,Z6850,Z2082,Z2082⟩,⟨Z2870,Z7674,Z2870,Z2870⟩⟩,⟨⟨Z565,(R Z4772 u8 8),Z565,Z565⟩,⟨Z1498,(R Z5783 u124 124),Z1498,Z1498⟩,⟨(R u43 Z2252 43),Z6990,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z933 u90 90),(R Z4900 u8 8),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u80 Z1661 80),Z6078,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u113 Z2511 113),Z7288,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4006 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1176 87),Z5260,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1975,Z6694,Z1975,Z1975⟩,⟨(R u22 Z2749 22),Z7573,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u87 Z346 87),Z4588,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u26 Z1324 26),(R Z5678 u126 126),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2100,Z6902,Z2100,Z2100⟩,⟨Z2887,Z7728,Z2887,Z2887⟩⟩,⟨⟨(R u109 Z664 109),(R Z4792 u8 8),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u22 Z1521 22),Z5819,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u109 Z2315 109),(R Z7030 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3238⟩,⟨⟨Z989,Z4943,Z989,Z989⟩,⟨Z1754,Z6300,Z1754,Z1754⟩,⟨(R u49 Z2528 49),Z7420,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3641⟩⟩,⟨⟨⟨Z177,Z4084,Z177,Z177⟩,⟨(R u87 Z1192 87),Z5291,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1994,(R Z6747 u64 64),Z1994,Z1994⟩,⟨Z2804,(R Z7604 u64 64),Z2804,Z2804⟩⟩,⟨⟨Z395,(R Z4682 u124 124),Z395,Z395⟩,⟨(R Z1410 u92 92),Z5727,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2204,Z6940,Z2204,Z2204⟩,⟨Z2947,(R Z7786 u64 64),Z2947,Z2947⟩⟩,⟨⟨Z741,(R (R Z4857 u8 8) u126 126),Z741,Z741⟩,⟨Z1582,(R Z5864 u126 126),Z1582,Z1582⟩,⟨(R u45 Z2332 45),Z7191,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3314 u126 126)⟩,⟨⟨Z1005,Z5001,Z1005,Z1005⟩,⟨(R u107 Z1818 107),(R Z6400 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2578 49),Z7453,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1016,Z5013,Z1016,Z1016⟩,⟨Z1837,Z6416,Z1837,Z1837⟩,⟨(R u113 Z2605 113),Z7458,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z187,Z4104,Z187,Z187⟩,⟨(R u87 Z1198 87),(R Z5301 u126 126),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2018,Z6780,Z2018,Z2018⟩,⟨(R Z2812 u23 23),Z7618,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z402,Z4696,Z402,Z402⟩,⟨(R u28 (R u26 Z1416 26) 28),(R Z5744 u124 124),(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨(R u43 Z2218 43),(R Z6945 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u26 Z2965 26),(R Z7793 u64 64),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4862 u8 8),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1593 u23 23),(R (R Z5869 u124 124) u126 126),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7201 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3825,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1042,(R Z5039 u124 124),Z1042,Z1042⟩,⟨Z1877,(R Z6492 u64 64),Z1877,Z1877⟩,⟨Z2664,(R Z7485 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z237 65),(R Z4246 u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1253 u86 86),Z5375,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨Z2057,Z6814,Z2057,Z2057⟩,⟨Z2844,Z7656,Z2844,Z2844⟩⟩,⟨⟨Z512,(R Z4740 u8 8),Z512,Z512⟩,⟨(R u28 Z1433 28),Z5767,(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u107 Z2240 107),Z6974,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3044 107),Z7838,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4882 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1618 87),Z6044,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7244,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1106 22),Z5197,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u109 Z1931 109),Z6594,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2712 113),Z7553,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z4550,(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨(R u26 Z1313 26),(R Z5412 u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2087,(R Z6855 u64 64),Z2087,Z2087⟩,⟨Z2876,Z7679,Z2876,Z2876⟩⟩,⟨⟨(R u80 Z609 80),(R Z4777 u8 8),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1506,(R Z5788 u126 126),Z1506,Z1506⟩,⟨(R u107 Z2277 107),Z7004,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z959 u23 23),Z4925,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1673 u92 92),Z6178,(R Z1673 u92 92),(R Z1673 u92 92)⟩,⟨(R u113 Z2516 113),Z7402,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4020 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1181 87),Z5269,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1983,Z6714,Z1983,Z1983⟩,⟨Z2772,Z7579,Z2772,Z2772⟩⟩,⟨⟨Z383,Z4620,Z383,Z383⟩,⟨(R u28 Z1362 28),(R Z5699 u124 124),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6908,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2892,Z7774,Z2892,Z2892⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z4797 u8 8) u126 126),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u26 (R u22 Z1530 22) 26),(R Z5830 u126 126),(R u26 (R u22 Z1530 22) 26),(R u26 (R u22 Z1530 22) 26)⟩,⟨(R u109 Z2321 109),Z7069,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3250⟩,⟨⟨(R u28 Z994 28),(R Z4949 u124 124),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1774,Z6316,Z1774,Z1774⟩,⟨(R u113 Z2550 113),Z7426,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3767,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1022,(R Z5019 u126 126),Z1022,Z1022⟩,⟨Z1850,Z6438,Z1850,Z1850⟩,⟨Z2626,(R Z7467 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z191,(R Z4116 u126 126),Z191,Z191⟩,⟨(R u22 Z1212 22),Z5306,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2029,Z6787,Z2029,Z2029⟩,⟨Z2818,(R Z7629 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z446 65),(R Z4704 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u28 Z1421 28),(R Z5748 u126 126),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u43 Z2225 43),Z6960,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7814 u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R (R Z4866 u8 8) u126 126),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R u87 Z1603 87),Z5972,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7218,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1084 87),Z5046,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1884,Z6518,Z1884,Z1884⟩,⟨Z2673,Z7501,Z2673,Z2673⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4310,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1293,Z5381,Z1293,Z1293⟩,⟨Z2066,Z6822,Z2066,Z2066⟩,⟨Z2852,Z7663,Z2852,Z2852⟩⟩,⟨⟨(R u107 Z548 107),(R Z4745 u8 8),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1471,(R Z5776 u124 124),Z1471,Z1471⟩,⟨(R u43 Z2245 43),Z6978,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3105,Z7844,Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4889 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u28 Z1630 28),Z6054,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u49 Z2495 49),Z7259,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3501⟩⟩,⟨⟨⟨Z88,(R Z3962 u124 124),Z88,Z88⟩,⟨(R u22 Z1110 22),Z5203,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1955,(R Z6600 u64 64),Z1955,Z1955⟩,⟨(R u113 Z2719 113),(R Z7563 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z334 87),Z4570,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u26 Z1317 26),Z5664,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2092,Z6871,Z2092,Z2092⟩,⟨Z2880,(R Z7684 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4781 u8 8) u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1513,(R Z5794 u126 126),Z1513,Z1513⟩,⟨(R u45 Z2301 45),(R Z7008 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u87 Z968 87),Z4930,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6206,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2520 113),Z7412,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3618⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4039 u8 8) u124 124),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u87 Z1185 87),Z5277,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1987,Z6720,Z1987,Z1987⟩,⟨(R (R Z2784 u86 86) u126 126),Z7597,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u80 Z387 80),(R Z4640 u124 124),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1371,Z5709,Z1371,Z1371⟩,⟨Z2175,Z6915,Z2175,Z2175⟩,⟨(R u113 Z2921 113),Z7778,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4844 u8 8),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u78 Z1548 78),(R Z5836 u124 124),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2325 109),Z7141,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3262⟩,⟨⟨(R u28 Z998 28),Z4992,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1781,Z6342,Z1781,Z1781⟩,⟨(R u113 Z2554 113),Z7430,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3795,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1031,Z5025,Z1031,Z1031⟩,⟨Z1858,Z6452,Z1858,Z1858⟩,⟨Z2649,Z7474,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z195 1),Z4216,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1226 u8 8) u23 23),(R (R Z5310 u124 124) u126 126),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2047,Z6797,Z2047,Z2047⟩,⟨(R u87 Z2823 87),Z7638,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z4724 u124 124) u126 126),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u28 (R u26 Z1425 26) 28),Z5757,(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R u107 Z2229 107),Z6965,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3005 43),(R Z7829 u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R Z4870 u8 8),(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1610,Z5986,Z1610,Z1610⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7227,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1098 22),Z5050,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1888,Z6574,Z1888,Z1888⟩,⟨(R Z2678 u124 124),(R Z7511 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4504 u124 124),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1304 u90 90),(R Z5388 u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2079,(R Z6828 u64 64),Z2079,Z2079⟩,⟨Z2867,Z7669,Z2867,Z2867⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4749 u8 8) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1493,(R Z5780 u124 124),Z1493,Z1493⟩,⟨(R u43 Z2249 43),Z6985,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u45 Z3121 45),(R Z7850 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R (R Z4896 u8 8) u126 126),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1655,Z6066,Z1655,Z1655⟩,⟨(R u113 Z2508 113),(R Z7277 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3983 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1114 22),Z5254,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1964,Z6658,Z1964,Z1964⟩,⟨Z2731,Z7570,Z2731,Z2731⟩⟩,⟨⟨(R u87 Z342 87),(R Z4580 u124 124),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u28 (R u26 Z1321 26) 28),(R Z5670 u126 126),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨Z2097,(R Z6880 u64 64),Z2097,Z2097⟩,⟨Z2884,Z7703,Z2884,Z2884⟩⟩,⟨⟨(R u109 Z657 109),(R Z4789 u8 8),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1517,(R Z5808 u124 124),Z1517,Z1517⟩,⟨(R u45 Z2311 45),Z7023,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u87 Z980 87),(R Z4934 u124 124),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1743,(R Z6232 u64 64),Z1743,Z1743⟩,⟨(R u49 Z2524 49),Z7417,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3633⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4056,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u87 Z1189 87),Z5288,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1991,(R Z6730 u64 64),Z1991,Z1991⟩,⟨Z2789,Z7601,Z2789,Z2789⟩⟩,⟨⟨Z392,(R Z4664 u124 124),Z392,Z392⟩,⟨(R Z1407 u92 92),(R Z5714 u124 124),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2201,Z6935,Z2201,Z2201⟩,⟨(R u113 Z2937 113),Z7783,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z722 78),(R Z4851 u8 8),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1575,(R Z5857 u124 124),Z1575,Z1575⟩,⟨Z2329,(R Z7169 u64 64),Z2329,Z2329⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z1002,Z4998,Z1002,Z1002⟩,⟨(R u43 Z1801 43),Z6356,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2558 113),Z7440,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3818,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1038,(R Z5033 u124 124),Z1038,Z1038⟩,⟨Z1869,Z6478,Z1869,Z1869⟩,⟨Z2653,Z7479,Z2653,Z2653⟩⟩,⟨⟨(R u65 Z225 65),Z4236,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1235 87),(R Z5360 u124 124),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2051,Z6809,Z2051,Z2051⟩,⟨Z2834,Z7652,Z2834,Z2834⟩⟩,⟨⟨(R u78 Z496 78),(R Z4732 u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u28 (R u26 Z1429 26) 28),Z5763,(R u28 (R u26 Z1429 26) 28),(R u28 (R u26 Z1429 26) 28)⟩,⟨(R u107 Z2234 107),Z6969,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3018 43),Z7834,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R Z4876 u8 8),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1614,(R Z6026 u64 64),Z1614,Z1614⟩,⟨Z2435,Z7234,Z2435,Z2435⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1102 22),(R (R Z5054 u124 124) u126 126),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u109 Z1918 109),Z6585,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2682 49),Z7535,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z315,Z4540,Z315,Z315⟩,⟨(R u28 (R u26 Z1309 26) 28),Z5399,(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨Z2083,Z6851,Z2083,Z2083⟩,⟨Z2871,Z7675,Z2871,Z2871⟩⟩,⟨⟨(R u28 Z579 28),(R Z4773 u8 8),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1499,(R Z5784 u126 126),Z1499,Z1499⟩,⟨(R u107 Z2269 107),(R Z6991 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R (R (R Z4901 u8 8) u124 124) u126 126),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨(R u80 Z1665 80),Z6086,(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u113 Z2512 113),(R Z7289 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4008 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1177 87),Z5263,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1976,(R Z6698 u64 64),Z1976,Z1976⟩,⟨(R u22 Z2750 22),Z7574,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z348,Z4604,Z348,Z348⟩,⟨(R u26 Z1325 26),Z5682,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2101,Z6903,Z2101,Z2101⟩,⟨Z2888,(R Z7729 u64 64),Z2888,Z2888⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z4793 u8 8),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1523,Z5823,Z1523,Z1523⟩,⟨(R u109 Z2316 109),Z7031,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3239⟩,⟨⟨Z990,Z4944,Z990,Z990⟩,⟨Z1755,Z6302,Z1755,Z1755⟩,⟨(R u49 Z2529 49),Z7421,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3654⟩⟩,⟨⟨⟨Z179,Z4088,Z179,Z179⟩,⟨(R u87 Z1193 87),Z5293,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1995,Z6752,Z1995,Z1995⟩,⟨Z2808,Z7608,Z2808,Z2808⟩⟩,⟨⟨(R u80 Z396 80),(R Z4684 u124 124),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R Z1411 u92 92),Z5728,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2206,Z6941,Z2206,Z2206⟩,⟨(R u26 Z2956 26),Z7787,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4858 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1584,Z5865,Z1584,Z1584⟩,⟨(R u45 Z2334 45),Z7193,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u28 Z1006 28),Z5002,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R u107 Z1819 107),Z6402,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2579 49),Z7454,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1018,Z5016,Z1018,Z1018⟩,⟨Z1840,Z6422,Z1840,Z1840⟩,⟨(R u113 Z2614 113),Z7459,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z188,(R Z4110 u124 124),Z188,Z188⟩,⟨(R u87 Z1199 87),Z5303,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2020,Z6781,Z2020,Z2020⟩,⟨Z2815,Z7619,Z2815,Z2815⟩⟩,⟨⟨Z406,(R Z4698 u124 124),Z406,Z406⟩,⟨(R u28 (R u26 Z1417 26) 28),(R Z5745 u126 126),(R u28 (R u26 Z1417 26) 28),(R u28 (R u26 Z1417 26) 28)⟩,⟨(R u43 Z2221 43),Z6948,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7795 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4863 u8 8),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1599,(R Z5870 u124 124),Z1599,Z1599⟩,⟨(R u109 Z2360 109),Z7203,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1068 u23 23),Z5042,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1879,Z6498,Z1879,Z1879⟩,⟨Z2666,(R Z7487 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z239 65),(R Z4248 u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1254,Z5378,Z1254,Z1254⟩,⟨Z2060,(R Z6817 u64 64),Z2060,Z2060⟩,⟨Z2846,Z7657,Z2846,Z2846⟩⟩,⟨⟨(R u43 Z519 43),(R Z4741 u8 8),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1466,Z5770,Z1466,Z1466⟩,⟨(R u107 Z2241 107),Z6975,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3045 107),(R Z7839 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4884 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1621,Z6046,Z1621,Z1621⟩,⟨(R u80 Z2480 80),Z7246,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1107 22),Z5198,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1939,(R Z6597 u64 64),Z1939,Z1939⟩,⟨(R u113 Z2713 113),Z7557,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z4556,(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨(R u26 Z1314 26),(R Z5416 u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2088,Z6863,Z2088,Z2088⟩,⟨Z2877,Z7680,Z2877,Z2877⟩⟩,⟨⟨(R Z615 u92 92),(R Z4778 u8 8),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1507,Z5789,Z1507,Z1507⟩,⟨(R Z2294 u124 124),Z7005,(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R Z3180 u64 64)⟩,⟨⟨Z960,Z4926,Z960,Z960⟩,⟨Z1678,Z6182,Z1678,Z1678⟩,⟨(R u113 Z2517 113),Z7406,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3613⟩⟩,⟨⟨⟨Z139,(R Z4031 u8 8),Z139,Z139⟩,⟨(R u87 Z1182 87),Z5272,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1984,Z6716,Z1984,Z1984⟩,⟨(R Z2781 u126 126),Z7584,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u80 Z384 80),Z4628,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u28 Z1365 28),Z5701,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6910,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2893,(R Z7775 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4798 u8 8),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u26 Z1532 26),Z5831,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u109 Z2322 109),(R Z7081 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3252⟩,⟨⟨Z995,(R Z4950 u126 126),Z995,Z995⟩,⟨Z1775,Z6332,Z1775,Z1775⟩,⟨(R u113 Z2551 113),Z7427,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,Z5020,Z1025,Z1025⟩,⟨Z1853,Z6442,Z1853,Z1853⟩,⟨Z2628,Z7468,Z2628,Z2628⟩⟩,⟨⟨Z192,Z4118,Z192,Z192⟩,⟨(R u22 Z1214 22),(R Z5307 u124 124),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2043,Z6788,Z2043,Z2043⟩,⟨Z2819,(R Z7632 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z449 65),(R Z4712 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u28 Z1422 28),Z5749,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u107 Z2226 107),Z6962,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7817 u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4867 u8 8),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1605,Z5976,Z1605,Z1605⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7223,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1093 u86 86),Z5047,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1885,Z6520,Z1885,Z1885⟩,⟨(R Z2675 u124 124),Z7507,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u78 Z275 78),Z4480,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1296,Z5382,Z1296,Z1296⟩,⟨(R Z2072 u8 8),Z6823,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2853,(R Z7666 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z551 107),(R Z4746 u8 8),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1477,(R Z5777 u126 126),Z1477,Z1477⟩,⟨(R u43 Z2246 43),Z6980,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u45 Z3108 45),(R Z7845 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4891 u8 8) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u28 Z1636 28),Z6056,(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u49 Z2505 49),Z7261,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3975 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1111 22),(R Z5205 u124 124),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1956,Z6630,Z1956,Z1956⟩,⟨(R u113 Z2720 113),(R Z7566 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z335,Z4572,Z335,Z335⟩,⟨(R u28 (R u26 Z1318 26) 28),Z5666,(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨Z2093,Z6872,Z2093,Z2093⟩,⟨Z2881,(R Z7687 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4782 u8 8) u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1514,Z5798,Z1514,Z1514⟩,⟨(R u45 Z2307 45),(R Z7015 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3211⟩,⟨⟨(R u87 Z969 87),Z4931,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6214,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2521 113),Z7414,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3619⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4040 u8 8) u124 124),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u87 Z1186 87),Z5285,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1988,Z6722,Z1988,Z1988⟩,⟨(R (R Z2785 u86 86) u126 126),Z7598,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u80 Z388 80),(R Z4644 u126 126),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1397,Z5711,Z1397,Z1397⟩,⟨Z2176,(R Z6916 u64 64),Z2176,Z2176⟩,⟨(R u113 Z2924 113),Z7779,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z4845 u8 8),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R (R (R Z1567 u86 86) u90 90) u126 126),(R Z5844 u124 124),(R (R (R Z1567 u86 86) u90 90) u126 126),(R (R (R Z1567 u86 86) u90 90) u126 126)⟩,⟨(R u109 Z2326 109),(R Z7144 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3263⟩,⟨⟨Z999,Z4993,Z999,Z999⟩,⟨Z1782,(R Z6346 u64 64),Z1782,Z1782⟩,⟨(R u113 Z2555 113),Z7432,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1034,(R Z5026 u124 124),Z1034,Z1034⟩,⟨Z1859,Z6458,Z1859,Z1859⟩,⟨Z2650,Z7475,Z2650,Z2650⟩⟩,⟨⟨(R u1 Z200 1),Z4224,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1232 87),(R Z5311 u124 124),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2048,Z6800,Z2048,Z2048⟩,⟨(R u87 Z2828 87),Z7639,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4726 u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u28 (R u26 Z1426 26) 28),(R Z5758 u124 124),(R u28 (R u26 Z1426 26) 28),(R u28 (R u26 Z1426 26) 28)⟩,⟨(R u107 Z2230 107),Z6966,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3009 43),(R Z7831 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z4871 u8 8),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1611,Z5994,Z1611,Z1611⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7229,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1099 22),(R Z5051 u124 124),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1889,Z6578,Z1889,Z1889⟩,⟨(R Z2679 u124 124),Z7532,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4506 u126 126),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1305 u90 90),Z5389,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2080,Z6833,Z2080,Z2080⟩,⟨Z2868,(R Z7672 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u107 Z558 107),(R Z4750 u8 8),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1494,(R Z5781 u126 126),Z1494,Z1494⟩,⟨(R u43 Z2250 43),Z6987,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3143 109),(R Z7851 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z4897 u8 8),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨(R u80 Z1659 80),Z6068,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2509 113),(R Z7282 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3984 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1115 22),(R Z5255 u124 124),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1972,(R Z6672 u64 64),Z1972,Z1972⟩,⟨Z2734,Z7571,Z2734,Z2734⟩⟩,⟨⟨(R u87 Z343 87),(R Z4584 u126 126),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u28 (R u26 Z1322 26) 28),Z5671,(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨Z2098,(R Z6882 u64 64),Z2098,Z2098⟩,⟨Z2885,(R Z7704 u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u109 Z660 109),(R Z4790 u8 8),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1518,(R Z5811 u124 124),Z1518,Z1518⟩,⟨(R u45 Z2312 45),(R Z7026 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z982,Z4940,Z982,Z982⟩,⟨Z1744,Z6296,Z1744,Z1744⟩,⟨(R u49 Z2525 49),Z7418,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3635⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4078,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u87 Z1190 87),(R Z5289 u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1992,Z6739,Z1992,Z1992⟩,⟨Z2795,Z7602,Z2795,Z2795⟩⟩,⟨⟨(R u80 Z393 80),Z4676,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R Z1408 u92 92),(R Z5715 u126 126),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2202,Z6937,Z2202,Z2202⟩,⟨Z2942,Z7784,Z2942,Z2942⟩⟩,⟨⟨Z724,(R Z4854 u8 8),Z724,Z724⟩,⟨Z1576,(R Z5858 u126 126),Z1576,Z1576⟩,⟨(R u45 Z2330 45),Z7189,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R u28 Z1003 28),(R Z4999 u124 124),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u43 Z1802 43),Z6366,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2575,Z7442,Z2575,Z2575⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3820,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1039 u92 92),(R Z5034 u126 126),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1870,Z6480,Z1870,Z1870⟩,⟨Z2654,(R Z7482 u64 64),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z226 65),Z4240,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1236 87),Z5363,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2052,Z6811,Z2052,Z2052⟩,⟨Z2840,Z7653,Z2840,Z2840⟩⟩,⟨⟨(R u78 Z498 78),(R Z4734 u8 8),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u28 Z1430 28),Z5764,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u107 Z2235 107),(R Z6970 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3037 107),Z7835,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4878 u8 8),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u87 Z1615 87),(R Z6028 u64 64),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R Z2457 u16 16),Z7236,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1103 22),(R Z5055 u124 124),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u109 Z1924 109),Z6586,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2688 49),Z7537,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z318,(R Z4542 u124 124),Z318,Z318⟩,⟨(R u28 (R u26 Z1310 26) 28),(R Z5400 u124 124),(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨Z2084,Z6852,Z2084,Z2084⟩,⟨Z2873,Z7676,Z2873,Z2873⟩⟩,⟨⟨(R Z587 u16 16),(R Z4774 u8 8),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1500,Z5785,Z1500,Z1500⟩,⟨(R u107 Z2270 107),Z7001,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3151 109)⟩,⟨⟨Z936,(R (R Z4902 u8 8) u124 124),Z936,Z936⟩,⟨Z1666,Z6094,Z1666,Z1666⟩,⟨(R u113 Z2513 113),(R Z7291 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4011 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1178 87),Z5264,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1979,(R Z6700 u64 64),Z1979,Z1979⟩,⟨(R u22 Z2754 22),Z7575,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z380,Z4608,Z380,Z380⟩,⟨(R u26 Z1326 26),(R Z5685 u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6904,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2889,(R Z7732 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R Z4794 u8 8),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R u26 (R u22 Z1524 22) 26),(R Z5825 u124 124),(R u26 (R u22 Z1524 22) 26),(R u26 (R u22 Z1524 22) 26)⟩,⟨(R u109 Z2317 109),Z7032,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3241⟩,⟨⟨(R u28 Z991 28),Z4946,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1756,Z6304,Z1756,Z1756⟩,⟨(R u49 Z2530 49),(R Z7422 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3656⟩⟩,⟨⟨⟨Z184,Z4092,Z184,Z184⟩,⟨(R u87 Z1195 87),Z5298,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1996,Z6755,Z1996,Z1996⟩,⟨(R Z2809 u23 23),Z7612,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u80 Z397 80),(R Z4688 u126 126),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1412,(R Z5730 u126 126),Z1412,Z1412⟩,⟨(R u43 Z2212 43),Z6942,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2958,(R Z7790 u64 64),Z2958,Z2958⟩⟩,⟨⟨(R Z747 u16 16),(R Z4859 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1585,(R (R Z5866 u124 124) u126 126),Z1585,Z1585⟩,⟨(R u45 Z2335 45),Z7195,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u28 Z1007 28),Z5007,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u107 Z1827 107),Z6404,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2588 49),Z7455,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3764,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1019,Z5017,Z1019,Z1019⟩,⟨Z1847,Z6430,Z1847,Z1847⟩,⟨(R u113 Z2616 113),(R Z7460 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z189,(R Z4112 u124 124),Z189,Z189⟩,⟨(R u87 Z1200 87),(R Z5304 u124 124),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2021,Z6784,Z2021,Z2021⟩,⟨Z2816,Z7623,Z2816,Z2816⟩⟩,⟨⟨Z429,(R Z4700 u124 124),Z429,Z429⟩,⟨(R u28 Z1419 28),Z5746,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u43 Z2222 43),(R Z6958 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7796 u64 64),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z776,(R Z4864 u8 8),Z776,Z776⟩,⟨(R u87 Z1600 87),(R Z5871 u126 126),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7215,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1082 87),Z5043,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1880,Z6506,Z1880,Z1880⟩,⟨Z2667,(R Z7488 u64 64),Z2667,Z2667⟩⟩,⟨⟨Z244,Z4250,Z244,Z244⟩,⟨(R u26 Z1255 26),(R Z5379 u124 124),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2061,Z6818,Z2061,Z2061⟩,⟨Z2847,Z7658,Z2847,Z2847⟩⟩,⟨⟨(R u43 Z531 43),(R Z4742 u8 8),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1467,(R Z5771 u124 124),Z1467,Z1467⟩,⟨Z2242,Z6976,Z2242,Z2242⟩,⟨(R u28 Z3067 28),(R Z7842 u64 64),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4885 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1625,Z6050,Z1625,Z1625⟩,⟨Z2482,(R Z7247 u64 64),Z2482,Z2482⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1108 22),Z5200,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1943,(R Z6598 u64 64),Z1943,Z1943⟩,⟨(R u113 Z2714 113),(R Z7560 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z329 87),Z4560,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u26 Z1315 26),Z5653,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2090,Z6869,Z2090,Z2090⟩,⟨Z2878,Z7682,Z2878,Z2878⟩⟩,⟨⟨(R u45 Z631 45),(R Z4779 u8 8),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1509,Z5792,Z1509,Z1509⟩,⟨(R u45 Z2299 45),Z7006,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z962 u23 23),Z4927,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6186,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2518 113),(R Z7410 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3614⟩⟩,⟨⟨⟨Z141,(R Z4032 u8 8),Z141,Z141⟩,⟨(R u87 Z1183 87),Z5273,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1985,Z6718,Z1985,Z1985⟩,⟨(R (R Z2782 u86 86) u126 126),Z7586,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨Z385,Z4632,Z385,Z385⟩,⟨(R u28 Z1366 28),(R Z5702 u124 124),(R u28 Z1366 28),(R u28 Z1366 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6912,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u49 Z2902 49),Z7776,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4839 u8 8),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u22 Z1534 22),Z5834,(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u109 Z2323 109),Z7109,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3260⟩,⟨⟨Z996,Z4951,Z996,Z996⟩,⟨Z1778,Z6334,Z1778,Z1778⟩,⟨(R u113 Z2552 113),Z7428,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1027,Z5021,Z1027,Z1027⟩,⟨Z1856,(R Z6446 u64 64),Z1856,Z1856⟩,⟨Z2645,Z7469,Z2645,Z2645⟩⟩,⟨⟨Z193,Z4210,Z193,Z193⟩,⟨(R u22 Z1216 22),(R Z5308 u126 126),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2044,Z6789,Z2044,Z2044⟩,⟨(R u87 Z2820 87),Z7634,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z455,(R Z4716 u126 126),Z455,Z455⟩,⟨(R u28 Z1423 28),(R Z5752 u126 126),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u107 Z2227 107),Z6963,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7821,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z4868 u8 8),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u87 Z1607 87),Z5978,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7225,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1096 22),(R Z5048 u124 124),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1886,Z6526,Z1886,Z1886⟩,⟨(R Z2676 u124 124),Z7508,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u78 Z282 78),Z4484,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1301 u90 90),Z5386,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2076,Z6824,Z2076,Z2076⟩,⟨Z2856,Z7667,Z2856,Z2856⟩⟩,⟨⟨(R u107 Z554 107),(R Z4747 u8 8),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1489,Z5778,Z1489,Z1489⟩,⟨(R u43 Z2247 43),(R Z6981 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3115 45),(R Z7847 u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z883,(R Z4894 u8 8),Z883,Z883⟩,⟨(R (R Z1649 u16 16) u64 64),Z6058,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),Z7263,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3976 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u22 Z1112 22),Z5207,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1959,Z6638,Z1959,Z1959⟩,⟨(R u113 Z2725 113),Z7567,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 Z336 87),Z4576,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u28 (R u26 Z1319 26) 28),Z5667,(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨Z2094,(R Z6873 u64 64),Z2094,Z2094⟩,⟨Z2882,Z7697,Z2882,Z2882⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4783 u8 8),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1515,Z5802,Z1515,Z1515⟩,⟨(R u45 Z2309 45),Z7018,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3222⟩,⟨⟨Z970,Z4932,Z970,Z970⟩,⟨Z1731,Z6218,Z1731,Z1731⟩,⟨Z2522,Z7415,Z2522,Z2522⟩,Z3620⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4044 u8 8) u126 126),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u87 Z1187 87),Z5286,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1989,Z6725,Z1989,Z1989⟩,⟨(R (R Z2786 u86 86) u126 126),Z7599,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u80 Z390 80),Z4648,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1401,Z5712,Z1401,Z1401⟩,⟨Z2178,Z6933,Z2178,Z2178⟩,⟨(R u113 Z2928 113),(R Z7781 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z714 78),(R (R Z4846 u8 8) u124 124),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1572,(R Z5854 u124 124),Z1572,Z1572⟩,⟨(R u109 Z2327 109),(R Z7157 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3298⟩,⟨⟨(R u28 Z1000 28),Z4994,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1784,(R Z6348 u64 64),Z1784,Z1784⟩,⟨(R u113 Z2556 113),(R Z7433 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1036 u92 92),Z5031,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1866,Z6460,Z1866,Z1866⟩,⟨Z2651,Z7477,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z206 1),Z4228,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1233 87),Z5353,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2049,(R Z6805 u64 64),Z2049,Z2049⟩,⟨(R u87 Z2831 87),Z7641,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4728 u124 124),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u28 (R u26 Z1427 26) 28),(R Z5759 u126 126),(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u107 Z2232 107),Z6967,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3011 43),(R Z7832 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R Z4872 u8 8),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u87 Z1612 87),Z6012,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7231,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1100 22),(R Z5052 u126 126),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1890,Z6580,Z1890,Z1890⟩,⟨(R Z2680 u124 124),Z7533,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z296 u86 86),Z4520,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1306,Z5392,Z1306,Z1306⟩,⟨Z2081,Z6849,Z2081,Z2081⟩,⟨Z2869,Z7673,Z2869,Z2869⟩⟩,⟨⟨Z559,(R Z4768 u8 8),Z559,Z559⟩,⟨Z1497,Z5782,Z1497,Z1497⟩,⟨(R u43 Z2251 43),Z6988,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3145 109),(R Z7852 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z932 u86 86),(R (R Z4898 u8 8) u124 124),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1660,Z6074,Z1660,Z1660⟩,⟨(R u113 Z2510 113),(R Z7286 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4004 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1175 87),Z5258,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1973,Z6674,Z1973,Z1973⟩,⟨Z2748,Z7572,Z2748,Z2748⟩⟩,⟨⟨(R u87 Z345 87),Z4586,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u28 (R u26 Z1323 26) 28),Z5672,(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨Z2099,(R Z6883 u64 64),Z2099,Z2099⟩,⟨Z2886,Z7708,Z2886,Z2886⟩⟩,⟨⟨(R u109 Z663 109),(R Z4791 u8 8),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1519,(R Z5812 u126 126),Z1519,Z1519⟩,⟨(R u109 Z2314 109),Z7027,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3236 u64 64)⟩,⟨⟨Z986,Z4942,Z986,Z986⟩,⟨Z1748,Z6298,Z1748,Z1748⟩,⟨(R u49 Z2526 49),Z7419,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3639⟩⟩,⟨⟨⟨Z173,Z4082,Z173,Z173⟩,⟨(R u87 Z1191 87),(R Z5290 u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1993,Z6742,Z1993,Z1993⟩,⟨Z2801,Z7603,Z2801,Z2801⟩⟩,⟨⟨(R u80 Z394 80),Z4680,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R Z1409 u92 92),Z5716,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2203,Z6939,Z2203,Z2203⟩,⟨Z2946,Z7785,Z2946,Z2946⟩⟩,⟨⟨Z738,(R (R Z4856 u8 8) u124 124),Z738,Z738⟩,⟨Z1578,(R Z5863 u124 124),Z1578,Z1578⟩,⟨(R u45 Z2331 45),Z7190,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u28 Z1004 28),(R Z5000 u126 126),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u107 Z1815 107),Z6384,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2576 49),(R Z7443 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3821,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1040 u92 92),Z5036,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1875,Z6486,Z1875,Z1875⟩,⟨Z2660,Z7483,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z227 65),(R Z4242 u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1237 87),Z5372,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2054,Z6812,Z2054,Z2054⟩,⟨Z2841,Z7654,Z2841,Z2841⟩⟩,⟨⟨(R u78 Z503 78),(R Z4735 u8 8),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u28 Z1431 28),(R Z5765 u124 124),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u107 Z2238 107),Z6971,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3041 107),(R Z7836 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u80 Z828 80),(R Z4879 u8 8),(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R u87 Z1616 87),Z6034,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7237 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1104 22),(R Z5056 u126 126),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u109 Z1925 109),Z6587,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2694 49),(R Z7538 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z4544 u124 124),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u28 (R u26 Z1311 26) 28),(R Z5401 u126 126),(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨Z2085,Z6853,Z2085,Z2085⟩,⟨Z2874,(R Z7677 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u80 Z592 80),(R Z4775 u8 8),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1501,(R (R Z5786 u124 124) u126 126),Z1501,Z1501⟩,⟨(R u107 Z2272 107),Z7002,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3153 u126 126)⟩,⟨⟨(R Z957 u23 23),(R (R Z4903 u8 8) u126 126),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u80 Z1667 80),(R Z6098 u64 64),(R u80 Z1667 80),(R u80 Z1667 80)⟩,⟨(R u113 Z2514 113),(R Z7292 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4012 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1179 87),(R Z5265 u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1981,(R Z6710 u64 64),Z1981,Z1981⟩,⟨Z2755,Z7576,Z2755,Z2755⟩⟩,⟨⟨(R u80 Z381 80),(R Z4612 u124 124),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u26 Z1327 26),(R Z5695 u124 124),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6905,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2890,Z7769,Z2890,Z2890⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R Z4795 u8 8),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R u26 Z1526 26),Z5828,(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u109 Z2319 109),(R Z7033 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3242⟩,⟨⟨Z992,Z4947,Z992,Z992⟩,⟨Z1768,Z6306,Z1768,Z1768⟩,⟨(R u49 Z2532 49),Z7423,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3658⟩⟩,⟨⟨⟨Z185,Z4096,Z185,Z185⟩,⟨(R u87 Z1196 87),Z5299,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2006,Z6758,Z2006,Z2006⟩,⟨(R Z2810 u23 23),Z7613,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z398,Z4690,Z398,Z398⟩,⟨(R u28 (R u26 Z1414 26) 28),Z5731,(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨(R u43 Z2213 43),Z6943,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u26 Z2959 26),Z7791,(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4860 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1588,(R Z5867 u124 124),Z1588,Z1588⟩,⟨(R u45 Z2337 45),Z7198,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3318⟩,⟨⟨Z1008,(R Z5009 u124 124),Z1008,Z1008⟩,⟨(R u107 Z1828 107),Z6406,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2602 113),Z7456,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26407 ok26407)
