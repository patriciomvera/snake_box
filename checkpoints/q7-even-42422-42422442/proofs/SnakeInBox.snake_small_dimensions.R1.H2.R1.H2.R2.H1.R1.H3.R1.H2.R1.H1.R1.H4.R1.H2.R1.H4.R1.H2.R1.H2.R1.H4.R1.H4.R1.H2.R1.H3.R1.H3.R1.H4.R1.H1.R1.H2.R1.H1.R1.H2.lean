import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s26966 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 57349) (lf 57349)) (node (lf 26940786663461) (lf 917550) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512007) (lf 8560136001704948105224) (lf 13490512007) (lf 13490512007)) (lf 15369609389)) (node (node (lf 110510650499205) (lf 13087146024) (lf 110510650499205) (lf 110510650499205)) (node (lf 34637904994319) (lf 1004399483054063624) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405532717199) (lf 9445525677347623534606) (lf 131405532717199) (lf 131405532717199)) (lf 17114783975)) (node (node (lf 1140973577) (lf 94568200896536) (lf 1140973577) (lf 1140973577)) (node (lf 12685058227) (lf 1098994318561935396) (lf 12685058227) (lf 12685058227)) (node (lf 14564270233) (lf 9445588739837034741796) (lf 14564270233) (lf 14564270233)) (lf 70926889525345)) (node (node (lf 972861642219094152) (lf 138546787516444) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 33539064504365) (lf 1153044112770859068) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990851) (lf 9002857881465015205936) (lf 1990851) (lf 1990851)) (lf 3506479))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 102266795671606) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15638012101) (lf 9445399575458545303564) (lf 15638012101) (lf 15638012101)) (lf 140203773452495)) (node (node (lf 11476770955) (lf 13691805772) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 1004399483322499084) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 9445480644649884631060) (lf 1728659) (lf 1728659)) (lf 8523833403)) (node (node (lf 792713258540826760) (lf 10603446300) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1499191) (lf 1098994318696153126) (lf 1499191) (lf 1499191)) (node (lf 2056403) (lf 7231916401692590342182) (lf 2056403) (lf 2056403)) (lf 3244301)) (node (node (lf 1302559) (lf 138549069316126) (lf 1302559) (lf 1302559)) (node (lf 138551150198964) (lf 5239505895649074839560) (lf 138551150198964) (lf 138551150198964)) (node (lf 1876133) (lf 9445777898717966041138) (lf 1876133) (lf 1876133)) (lf 3522871))) (node (node (node (lf 10000375941) (lf 3359103) (lf 10000375941) (lf 10000375941)) (node (lf 33538124898341) (lf 139650460008506) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893197963) (lf 9445498654650347634700) (lf 13893197963) (lf 13893197963)) (lf 1990771)) (node (node (lf 95117487743115) (lf 116561319559252) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879678096) (lf 950363984509779982) (lf 11879678096) (lf 11879678096)) (node (lf 974937) (lf 9445804903823055896596) (lf 974937) (lf 974937)) (lf 17249050875)) (node (node (lf 83418980840616371454885892) (lf 376860) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105015642742935) (lf 950362887279837232) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389369885) (lf 8781695105466144456742) (lf 8389369885) (lf 8389369885)) (lf 3490077)) (node (node (lf 6509797401) (lf 14227767336) (lf 6509797401) (lf 6509797401)) (node (lf 140200551866527) (lf 6272631650169745866760) (lf 140200551866527) (lf 140200551866527)) (node (lf 15503777959) (lf 9445831974898843418734) (lf 15503777959) (lf 15503777959)) (lf 3408201))) (node (node (node (lf 11208351879) (lf 10939990040) (lf 11208351879) (lf 11208351879)) (node (lf 11611234445) (lf 139652204838996) (lf 11611234445) (lf 11611234445)) (node (lf 14832738501) (lf 9445615748240659480588) (lf 14832738501) (lf 14832738501)) (lf 16980549861)) (node (node (lf 81605370723237347941498886) (lf 9664053264) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8929061900174174208146) (lf 1153044110086504468) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1826967) (lf 7010555471708161441828) (lf 1826967) (lf 1826967)) (lf 115457138711701987074490430)) (node (node (lf 10268893331) (lf 13825064988) (lf 10268893331) (lf 10268893331)) (node (lf 105016045559979) (lf 1004406082942500914) (lf 105016045559979) (lf 105016045559979)) (node (lf 827459) (lf 8781496949281563050026) (lf 827459) (lf 827459)) (lf 3424553)) (node (node (lf 88255274414891845003001860) (lf 102266124582956) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 6936741458422261956616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449960491) (lf 3424597)))) (node (node (node (node (lf 1106053) (lf 3228003) (lf 1106053) (lf 1106053)) (node (lf 57727649128487) (lf 100067638165556) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646665) (lf 8781505937789120135176) (lf 1646665) (lf 1646665)) (lf 128658162942124)) (node (node (lf 900799099506311300) (lf 1335342) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 25841409253391) (lf 1044951121154342920) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893214353) (lf 8781496933888400261134) (lf 13893214353) (lf 13893214353)) (lf 2105591)) (node (node (lf 26939175837705) (lf 102264782405656) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702859460787) (lf 1153011673151037476) (lf 134702859460787) (lf 134702859460787)) (node (lf 680011) (lf 9003056033251550101540) (lf 680011) (lf 680011)) (lf 3227907)) (node (node (lf 3959676955) (lf 10603528222) (lf 3959676955) (lf 3959676955)) (node (lf 68723570860077) (lf 1098994320306765886) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852597349) (lf 8560172052492199690288) (lf 7852597349) (lf 7852597349)) (lf 3309873))) (node (node (node (lf 2483101701) (lf 3277173) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 116560447045686) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15638143177) (lf 6936714439023520940044) (lf 15638143177) (lf 15638143177)) (lf 139654017663182)) (node (node (lf 11476885643) (lf 14228676692) (lf 11476885643) (lf 11476885643)) (node (lf 26941189333009) (lf 950363984375562252) (lf 26941189333009) (lf 26941189333009)) (node (lf 102762089264516544363790356) (lf 8560081965106489327636) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16980598971)) (node (node (lf 10403094675) (lf 100059182333980) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 1004399485335765034) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2056347) (lf 9445525690541763067942) (lf 2056347) (lf 2056347)) (lf 3293455)) (node (node (lf 105014031999119) (lf 376872) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576148527) (lf 6936606350433440595976) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892455) (lf 9445588753031174275132) (lf 1892455) (lf 1892455)) (lf 3506491))) (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 13422690376) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495245658989871172) (lf 8560081960708442816524) (lf 1495245658989871172) (lf 1495245658989871172)) (lf 16577880243)) (node (node (lf 112711552868493) (lf 774698303697944592) (lf 112711552868493) (lf 112711552868493)) (node (lf 32439284441139) (lf 1153037512614084622) (lf 32439284441139) (lf 32439284441139)) (node (lf 581655) (lf 6567788577942053109796) (lf 581655) (lf 581655)) (lf 17249050845)) (node (node (lf 99516071190661) (lf 837768490630152220) (lf 99516071190661) (lf 99516071190661)) (node (lf 1499289) (lf 950367285326413872) (lf 1499289) (lf 1499289)) (node (lf 138553297895628) (lf 9445804913718660546598) (lf 138553297895628) (lf 138553297895628)) (lf 3211553)) (node (node (lf 303139) (lf 17046683688) (lf 303139) (lf 303139)) (node (lf 1144019321196298398) (lf 8560027915313891016712) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 62129454227497) (lf 3375437))) (node (node (node (lf 7305658333200028598407) (lf 1335324) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879686285) (lf 16912449648) (lf 11879686285) (lf 11879686285)) (node (lf 61028197556239) (lf 6125057700878335901710) (lf 61028197556239) (lf 61028197556239)) (lf 16443547829)) (node (node (lf 113809185431687) (lf 109960827043856) (lf 113809185431687) (lf 113809185431687)) (node (lf 33538661834773) (lf 1004396186398179364) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798002143725928598) (lf 9002803831672416895012) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 141304358887615)) (node (node (lf 10671546515) (lf 16912449564) (lf 10671546515) (lf 10671546515)) (node (lf 138001394393267) (lf 1071972721737187378) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892581) (lf 9445615764733333897258) (lf 1892581) (lf 1892581)) (lf 3162411)) (node (node (lf 810742502000967812) (lf 11543511084) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111478853765) (lf 9445498652451324379144) (lf 117111478853765) (lf 117111478853765)) (lf 1925323) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 1597573) (lf 1597573)) (node (lf 57727112224777) (lf 112162266251316) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101532535098123534344) (lf 9445777875628221857800) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 69826572574823)) (node (node (lf 1138699) (lf 13087703092) (lf 1138699) (lf 1138699)) (node (lf 61026049810447) (lf 1153044109281198088) (lf 61026049810447) (lf 61026049810447)) (node (lf 113263389507728) (lf 6567779561946705330196) (lf 113263389507728) (lf 113263389507728)) (lf 2007257)) (node (node (lf 9731956877) (lf 116558433779736) (lf 9731956877) (lf 9731956877)) (node (lf 12685058197) (lf 950357389050527782) (lf 12685058197) (lf 12685058197)) (node (lf 104576584825608356753915930) (lf 6494019617145101828134) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3514795)) (node (node (lf 12550627475) (lf 100066161770526) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810909) (lf 1099005866588143720) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852564517) (lf 9445804919216218685488) (lf 7852564517) (lf 7852564517)) (lf 3309875))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 1053944578930204834) (lf 139650191573046) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8560262138234951729288) (lf 6936723446222775697420) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 70926084202545)) (node (node (lf 24740957921293) (lf 1335408) (lf 24740957921293) (lf 24740957921293)) (node (lf 62125695672337) (lf 1098994316951322636) (lf 62125695672337) (lf 62125695672337)) (node (lf 134704470204565) (lf 9445534687845413175316) (lf 134704470204565) (lf 134704470204565)) (lf 16846315707)) (node (node (lf 7748434236364146507923) (lf 6442778652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819292339) (lf 950363986388828202) (lf 12819292339) (lf 12819292339)) (node (lf 6510321741) (lf 9445534697741017825318) (lf 6510321741) (lf 6510321741)) (lf 3375385)) (node (node (lf 999903581552427150) (lf 12080021544) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823216705583) (lf 6124958618387998687240) (lf 69823216705583) (lf 69823216705583)) (node (lf 16040927463) (lf 9003056046445689634876) (lf 16040927463) (lf 16040927463)) (lf 3350935))) (node (node (node (lf 1006706695) (lf 89619861569552) (lf 1006706695) (lf 1006706695)) (node (lf 11068316686594672459788) (lf 139651667968076) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1495245658989821964) (lf 7010609501709550452748) (lf 1495245658989821964) (lf 1495245658989821964)) (lf 68727329415253)) (node (node (lf 918828891648401546) (lf 9663905808) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 92487031319405306755432466) (lf 950356288330924052) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1827033) (lf 9002758795676143108132) (lf 1827033) (lf 1827033)) (lf 16980549821)) (node (node (lf 810731505810817156) (lf 12214255644) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638710399027) (lf 1071972721602969648) (lf 34638710399027) (lf 34638710399027)) (node (lf 778271) (lf 7231916403891613597738) (lf 778271) (lf 778271)) (lf 3260709)) (node (node (lf 1351843) (lf 113257214492712) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 6272640657369000624136) (lf 565315) (lf 565315)) (lf 108807456308923179341512744) (lf 3359055))) (node (node (node (lf 79790579942186610048679940) (lf 116561319460892) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6936768500368374268044) (lf 950337595827666952) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12322920488879339913230) (lf 8560027918612425900046) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 9298262528114529304756)) (node (node (lf 711647915559436422) (lf 9664462864) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64324987412501) (lf 1004400584444756004) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973385241) (lf 9002812838871671652388) (lf 5973385241) (lf 5973385241)) (lf 9445881521099733975230)) (node (node (lf 1253401) (lf 954876376337989660) (lf 1253401) (lf 1253401)) (node (lf 138001528610987) (lf 1153044112099770418) (lf 138001528610987) (lf 138001528610987)) (node (lf 1876131) (lf 6936777509209513541680) (lf 1876131) (lf 1876131)) (lf 3309867)) (node (node (lf 8412526040113556504708) (lf 12080021550) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 8560081958509419560968) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040943787) (lf 3391835)))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 1597575) (lf 1597575)) (node (lf 10920940892388331929608) (lf 12080513076) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 15638012103) (lf 8559928838321111941132) (lf 15638012103) (lf 15638012103)) (lf 69826438094895)) (node (node (lf 2885804043) (lf 13087752250) (lf 2885804043) (lf 2885804043)) (node (lf 61027123585039) (lf 950350790235832332) (lf 61027123585039) (lf 61027123585039)) (node (lf 696403) (lf 9445471637450629873684) (lf 696403) (lf 696403)) (lf 1153056760913527000)) (node (node (lf 97316510998665) (lf 139648178307096) (lf 97316510998665) (lf 97316510998665)) (node (lf 16443154581) (lf 950367284655325222) (lf 16443154581) (lf 16443154581)) (node (lf 2056413) (lf 9445498668943998795814) (lf 2056413) (lf 2056413)) (lf 3293449)) (node (node (lf 4093878293) (lf 113260301500446) (lf 4093878293) (lf 4093878293)) (node (lf 139100906021045) (lf 1153052360651571310) (lf 139100906021045) (lf 139100906021045)) (node (lf 15638241477) (lf 8781496953679609561138) (lf 15638241477) (lf 15638241477)) (lf 3408183))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 116560715481146) (lf 1417261) (lf 1417261)) (node (lf 99740291179273090748661770) (lf 6936741460621285212172) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1657386792662138928)) (node (node (lf 81000833945388945089052676) (lf 17046986878) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91882494582086001678942224) (lf 950350790370050062) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9002984002601856041108) (lf 9445579723841686962196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 68727329235005)) (node (node (lf 46731190542357) (lf 94561087356956) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819292311) (lf 1098994318964588586) (lf 12819292311) (lf 12819292311)) (node (lf 8389369941) (lf 8781496947082539794470) (lf 8389369941) (lf 8389369941)) (lf 3375389)) (node (node (lf 6509813789) (lf 12482723880) (lf 6509813789) (lf 6509813789)) (node (lf 69823216672799) (lf 9445372551661757775880) (lf 69823216672799) (lf 69823216672799)) (node (lf 16577847527) (lf 9445804926912800079934) (lf 16577847527) (lf 16577847527)) (lf 3227973))) (node (node (node (lf 10134560903) (lf 10939924496) (lf 10134560903) (lf 10134560903)) (node (lf 103915460059301) (lf 139651802185806) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679557) (lf 9002857861673805905932) (lf 1679557) (lf 1679557)) (lf 112434676543674628493180980)) (node (node (lf 43433863553039) (lf 86871082516496) (lf 43433863553039) (lf 43433863553039)) (node (lf 133603213631667) (lf 1044951121959649300) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728711) (lf 7010528450110397169700) (lf 1728711) (lf 1728711)) (lf 70927023726655)) (node (node (lf 954862087049461892) (lf 954865381221548060) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 67623924949035) (lf 1153044111965552688) (lf 67623924949035) (lf 67623924949035)) (node (lf 12987084341976450695256) (lf 9445534699940041080874) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3211559)) (node (node (lf 1351717) (lf 11543101484) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 8560036922513145774088) (lf 1663171) (lf 1663171)) (lf 15638257865) (lf 3490127))) (node (node (node (lf 79791760605869320014209028) (lf 13087522846) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 61026184060971) (lf 950350789967396872) (lf 61026184060971) (lf 61026184060971)) (node (lf 16040714439) (lf 6936741461720796839950) (lf 16040714439) (lf 16040714439)) (lf 2023655)) (node (node (lf 1187857) (lf 10200776728) (lf 1187857) (lf 1187857)) (node (lf 64324987297813) (lf 950367284521107492) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564368585) (lf 8560136017098110894116) (lf 14564368585) (lf 14564368585)) (lf 2105473)) (node (node (lf 10268893321) (lf 1144030862041055260) (lf 10268893321) (lf 10268893321)) (node (lf 9224227824150619963546) (lf 1071972722408276028) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892515) (lf 7010609521500759752752) (lf 1892515) (lf 1892515)) (lf 3506477)) (node (node (lf 126456052375714) (lf 13690830894) (lf 126456052375714) (lf 126456052375714)) (node (lf 5302198343) (lf 6936777487219280986120) (lf 5302198343) (lf 5302198343)) (lf 16980467885) (lf 3375457))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 90119) (lf 90119)) (node (lf 22542605918217) (lf 16912449582) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503843527) (lf 8781496930589865377800) (lf 15503843527) (lf 15503843527)) (lf 16980222125)) (node (node (lf 110511187370117) (lf 11544059948) (lf 110511187370117) (lf 110511187370117)) (node (lf 61027123601455) (lf 950357387037261832) (lf 61027123601455) (lf 61027123601455)) (node (lf 131405532684431) (lf 6936777490517815869454) (lf 131405532684431) (lf 131405532684431)) (lf 17114783927)) (node (node (lf 26939175854089) (lf 10200924184) (lf 26939175854089) (lf 26939175854089)) (node (lf 12148170917) (lf 1099000915631702052) (lf 12148170917) (lf 12148170917)) (node (lf 1777817) (lf 8560172045895129923620) (lf 1777817) (lf 1777817)) (lf 17249067261)) (node (node (lf 1269787) (lf 139646433361948) (lf 1269787) (lf 1269787)) (node (lf 33539064504349) (lf 1044951124778221630) (lf 33539064504349) (lf 33539064504349)) (node (lf 1597603) (lf 9445579739234849751088) (lf 1597603) (lf 1597603)) (lf 3522863))) (node (node (node (lf 1597587) (lf 3506545) (lf 1597587) (lf 1597587)) (node (lf 90068884532267570048622626) (lf 109963377180726) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 13490495625) (lf 6125057699778824273932) (lf 13490495625) (lf 13490495625)) (lf 1144045712696983758)) (node (node (lf 13624254603) (lf 13825761358) (lf 13624254603) (lf 13624254603)) (node (lf 26941189365801) (lf 950357387305697292) (lf 26941189365801) (lf 26941189365801)) (node (lf 1744981) (lf 6494019607249497178132) (lf 1744981) (lf 1744981)) (lf 17114833147)) (node (node (lf 1204243) (lf 954849988058529820) (lf 1204243) (lf 1204243)) (node (lf 34638307680295) (lf 1153037514224697382) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728667) (lf 8560081975002093977638) (lf 1728667) (lf 1728667)) (lf 3260685)) (node (node (lf 4228112399) (lf 139648580960286) (lf 4228112399) (lf 4228112399)) (node (lf 138551150198956) (lf 6124949611188743929864) (lf 138551150198956) (lf 138551150198956)) (node (lf 16443547845) (lf 9445804920315730313266) (lf 16443547845) (lf 16443547845)) (lf 3359035))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 1135009369001033786) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634004080183119200394) (lf 6936768482219049484300) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7852679219)) (node (node (lf 112709673787531) (lf 138551552344160) (lf 112709673787531) (lf 112709673787531)) (node (lf 1450128) (lf 950367283044712462) (lf 1450128) (lf 1450128)) (node (lf 729111) (lf 9445831925420820168724) (lf 729111) (lf 729111)) (lf 16980599029)) (node (node (lf 83418980840616371656237060) (lf 6442827804) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9076653868811560468630) (lf 1004406082808283184) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804045) (lf 9003056034351061729318) (lf 14832804045) (lf 14832804045)) (lf 3522845)) (node (node (lf 6509797393) (lf 786472) (lf 6509797393) (lf 6509797393)) (node (lf 140200551833759) (lf 6493992579054663139336) (lf 140200551833759) (lf 140200551833759)) (lf 9076870068535266164902) (lf 3424585))) (node (node (node (lf 13355835527) (lf 13087473688) (lf 13355835527) (lf 13355835527)) (node (lf 103915728511141) (lf 917600) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758931085) (lf 9445804899425009385484) (lf 13758931085) (lf 13758931085)) (lf 16980549845)) (node (node (lf 87420906365067) (lf 98965710602256) (lf 87420906365067) (lf 87420906365067)) (node (lf 8929061901273685835922) (lf 950350791846445092) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023623) (lf 7231916400593078714404) (lf 2023623) (lf 2023623)) (lf 115457101795695841518534718)) (node (node (lf 10671562903) (lf 14227767324) (lf 10671562903) (lf 10671562903)) (node (lf 105016045559963) (lf 950363986925699122) (lf 105016045559963) (lf 105016045559963)) (node (lf 876647) (lf 9445579735936314867754) (lf 876647) (lf 876647)) (lf 3457321)) (node (node (lf 88255274414894044026257412) (lf 109962706092076) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115943859833552900) (lf 7010528434717234380808) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7181262891) (lf 3473749)))) (node (node (node (node (lf 1138821) (lf 3260771) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 102266661453876) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 9445588724443871952904) (lf 57729259970569) (lf 57729259970569)) (lf 138554170245292)) (node (node (lf 900803497552822404) (lf 1597486) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026049810471) (lf 1044957718224109576) (lf 61026049810471) (lf 61026049810471)) (node (lf 13893181585) (lf 9445579720543152078862) (lf 13893181585) (lf 13893181585)) (lf 2023657)) (node (node (lf 3288473613) (lf 109961363914776) (lf 3288473613) (lf 3288473613)) (node (lf 134702322573477) (lf 1153044111160246308) (lf 134702322573477) (lf 134702322573477)) (node (lf 1007691) (lf 9445777891021384646692) (lf 1007691) (lf 1007691)) (lf 3252619)) (node (node (lf 10671579283) (lf 94568603549726) (lf 10671579283) (lf 10671579283)) (node (lf 68723570860061) (lf 1044951125180874820) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258181) (lf 9445615768031868780592) (lf 7047258181) (lf 7047258181)) (lf 3162419))) (node (node (node (lf 4630585349) (lf 3309941) (lf 4630585349) (lf 4630585349)) (node (lf 102815948431499) (lf 12214599734) (lf 102815948431499) (lf 102815948431499)) (node (lf 14564270217) (lf 8560027917512914272268) (lf 14564270217) (lf 14564270217)) (lf 139654017630414)) (node (node (lf 13624500363) (lf 786467) (lf 13624500363) (lf 13624500363)) (node (lf 62125695688745) (lf 1004407179904008204) (lf 62125695688745) (lf 62125695688745)) (node (lf 102762974726248130400632852) (lf 9445525680646158417940) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114816755)) (node (node (lf 12013707411) (lf 102258474024988) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 950357389318963242) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224371956932425629850) (lf 6936777503711955402790) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3227925)) (node (node (lf 999886538786652302) (lf 113254932529192) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 34638576148511) (lf 8559919828922833928200) (lf 34638576148511) (lf 34638576148511)) (node (lf 7449944167) (lf 8560172059089269456956) (lf 7449944167) (lf 7449944167)) (lf 3178813))) (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (node (lf 33538393350157) (lf 116561923440716) (lf 33538393350157) (lf 33538393350157)) (node (lf 1495237412451287052) (lf 8781442889593360089100) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16846315699)) (node (node (lf 774698310208405636) (lf 79167924437008) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 63225878470707) (lf 950349691261059092) (lf 63225878470707) (lf 63225878470707)) (node (lf 974871) (lf 6936723459416915230756) (lf 974871) (lf 974871)) (lf 17249050813)) (node (node (lf 117108257235077) (lf 12080021532) (lf 117108257235077) (lf 117108257235077)) (node (lf 1482905) (lf 1044931877553201200) (lf 1482905) (lf 1482905)) (node (lf 794719) (lf 9445831935316424818726) (lf 794719) (lf 794719)) (lf 3178789)) (node (node (lf 319523) (lf 954873077803057192) (lf 319523) (lf 319523)) (node (lf 139650796044446) (lf 8781388844198808289288) (lf 139650796044446) (lf 139650796044446)) (lf 62129453998121) (lf 3391821))) (node (node (node (lf 1122313) (lf 548892) (lf 1122313) (lf 1122313)) (node (lf 12684992677) (lf 17046683760) (lf 12684992677) (lf 12684992677)) (node (lf 12322920488879339946054) (lf 6272631653468280750094) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 16443416757)) (node (node (lf 113810124972175) (lf 112159850332176) (lf 113810124972175) (lf 113810124972175)) (node (lf 64325524299827) (lf 950356289404665892) (lf 64325524299827) (lf 64325524299827)) (node (lf 1777753) (lf 9445525689442251440164) (lf 1777753) (lf 1777753)) (lf 140204578824383)) (node (node (lf 10671546503) (lf 17046683676) (lf 10671546503) (lf 10671546503)) (node (lf 103916399583387) (lf 1098994319501459506) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925349) (lf 9445777894319919530026) (lf 1925349) (lf 1925349)) (lf 3195179)) (node (node (lf 1026919682631049378) (lf 11543642156) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125908377247941) (lf 6567833598545164107784) (lf 125908377247941) (lf 125908377247941)) (lf 1925291) (lf 3424599)))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 1138823) (lf 1138823)) (node (lf 57727649128457) (lf 113261777895476) (lf 57727649128457) (lf 57727649128457)) (node (lf 12101532535098123517960) (lf 9445831918823750402056) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 69826572574799)) (node (node (lf 1006739467) (lf 12215148598) (lf 1006739467) (lf 1006739467)) (node (lf 34637770711055) (lf 950340894631034892) (lf 34637770711055) (lf 34637770711055)) (node (lf 13826097296) (lf 6936714443421567451156) (lf 13826097296) (lf 13826097296)) (lf 2105577)) (node (node (lf 97316511015049) (lf 10201333784) (lf 97316511015049) (lf 97316511015049)) (node (lf 16443220149) (lf 950362886608748582) (lf 16443220149) (lf 16443220149)) (node (lf 1827037) (lf 6936741474914936373286) (lf 1827037) (lf 1827037)) (lf 3178761)) (node (node (lf 12550627467) (lf 102265185058846) (lf 12550627467) (lf 12550627467)) (node (lf 68723570745373) (lf 1153049062116687976) (lf 68723570745373) (lf 68723570745373)) (node (lf 6778560549) (lf 9445831940813982957616) (lf 6778560549) (lf 6778560549)) (lf 3375413))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 1053936882281627786) (lf 109963645616186) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1663051) (lf 8560036924712169029644) (lf 1663051) (lf 1663051)) (lf 70926084153393)) (node (node (lf 42333143965709) (lf 1597552) (lf 42333143965709) (lf 42333143965709)) (node (lf 62125695639569) (lf 1153037512479866892) (lf 62125695639569) (lf 62125695639569)) (node (lf 9003002018649834406084) (lf 7010609506107596963860) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16846250171)) (node (node (lf 1220629) (lf 7516520476) (lf 1220629) (lf 1220629)) (node (lf 12282388647) (lf 950367284923760682) (lf 12282388647) (lf 12282388647)) (node (lf 8389402717) (lf 7010609516003201613862) (lf 8389402717) (lf 8389402717)) (lf 3408153)) (node (node (lf 8191210140077751713934) (lf 900818886352863272) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216705567) (lf 6493893499862860808200) (lf 69823216705567) (lf 69823216705567)) (node (lf 16577798375) (lf 9445777904215524180028) (lf 16577798375) (lf 16577798375)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 107212047613968) (lf 2617319431) (lf 2617319431)) (node (lf 97318390292645) (lf 116562057658446) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679563) (lf 7231970430594467725324) (lf 1679563) (lf 1679563)) (lf 68727329300565)) (node (node (lf 918828891447050372) (lf 79172353622032) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 102816619602099) (lf 950357387842568212) (lf 102816619602099) (lf 102816619602099)) (node (lf 1777863) (lf 9445480653445977653284) (lf 1777863) (lf 1777863)) (lf 16980353213)) (node (node (lf 954846693886673028) (lf 100062001020956) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638710399019) (lf 1098994319367241776) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827023) (lf 8560081977201117233194) (lf 1827023) (lf 1827023)) (lf 3309861)) (node (node (lf 1368227) (lf 1144027563506122792) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 6494001586253917896712) (lf 614467) (lf 614467)) (lf 13282128667113555558440) (lf 3408207))) (node (node (node (lf 79791760533807327459983364) (lf 13087014940) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941189349415) (lf 950340894362599432) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644899552838074382) (lf 6936723447322287325198) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8523800631)) (node (node (lf 7600770206283894702214) (lf 9664593936) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 33538661720085) (lf 950362886474530852) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510288969) (lf 9445534696641506197540) (lf 6510288969) (lf 6510288969)) (lf 9445881521099197104318)) (node (node (lf 1677893641) (lf 113256140750876) (lf 1677893641) (lf 1677893641)) (node (lf 7010609527555859234970) (lf 950363987596787772) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925351) (lf 8560090987698906873904) (lf 1925351) (lf 1925351)) (lf 3326251)) (node (node (lf 30239724216359) (lf 12214255662) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670170696942895236) (lf 8781442887394336833544) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16846250155) (lf 3473755)))) (node (node (node (node (lf 1204363) (lf 3408241) (lf 1204363) (lf 1204363)) (node (lf 10920940892388331913224) (lf 138550545711156) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 13490512009) (lf 9445372553860781031436) (lf 13490512009) (lf 13490512009)) (lf 110621361578709332567834670)) (node (node (lf 5033517067) (lf 13423108168) (lf 5033517067) (lf 5033517067)) (node (lf 91277957943850287122169894) (lf 950352989259120652) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1745107) (lf 6494001592850987663380) (lf 1745107) (lf 1745107)) (lf 2056315)) (node (node (lf 9731940489) (lf 7822320290746845429784) (lf 9731940489) (lf 9731940489)) (node (lf 134702859460757) (lf 1044951123167608870) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810587) (lf 6567833615037838524454) (lf 1810587) (lf 1810587)) (lf 3326217)) (node (node (lf 4093878285) (lf 116558836432926) (lf 4093878285) (lf 4093878285)) (node (lf 139100906021037) (lf 1153052361456877678) (lf 139100906021037) (lf 139100906021037)) (node (lf 15638241445) (lf 9002857882564526833714) (lf 15638241445) (lf 15638241445)) (lf 3424567))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 12483035194) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893214411) (lf 7010528436916257636364) (lf 13893214411) (lf 13893214411)) (lf 1657395039200722992)) (node (node (lf 81000834017446539126980612) (lf 17047249022) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124826914660876304) (lf 950352989393338382) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9003002017000365523092) (lf 9445588731040941719572) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14020102025499227619420)) (node (node (lf 46732801155093) (lf 810742494416699420) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282290327) (lf 1153037514493132842) (lf 12282290327) (lf 12282290327)) (node (lf 6241820701) (lf 9002857875967457067046) (lf 6241820701) (lf 6241820701)) (lf 3391773)) (node (node (lf 6509813785) (lf 13422362664) (lf 6509813785) (lf 6509813785)) (node (lf 69823216607263) (lf 6493920521460625080328) (lf 69823216607263) (lf 69823216607263)) (node (lf 16040911047) (lf 9445831948510564352062) (lf 16040911047) (lf 16040911047)) (lf 3260741))) (node (node (node (lf 11208302727) (lf 13087408144) (lf 11208302727) (lf 11208302727)) (node (lf 95119232770189) (lf 14227865684) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758931085) (lf 9445579719443640451084) (lf 13758931085) (lf 13758931085)) (lf 13724936101521842143284)) (node (node (lf 43433863667727) (lf 9664004112) (lf 43433863667727) (lf 43433863667727)) (node (lf 6863008549520194945170) (lf 1071972719723921428) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2023635) (lf 8560054952304818077732) (lf 2023635) (lf 2023635)) (lf 115457138711704186634747998)) (node (node (lf 954862087250813060) (lf 102261024309276) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 94905178124558541550665754) (lf 846774592051052594) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843877) (lf 7010609518202224869418) (lf 843877) (lf 843877)) (lf 3227943)) (node (node (lf 29140078370853) (lf 98967589650476) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 8781397851398063046664) (lf 1613893) (lf 1613893)) (lf 15638241481) (lf 3539279))) (node (node (node (lf 84122371432583) (lf 4496670760) (lf 84122371432583) (lf 84122371432583)) (node (lf 34637904994343) (lf 1004393985495842824) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893165199) (lf 8560054940210190172174) (lf 13893165199) (lf 13893165199)) (lf 2023607)) (node (node (lf 9346855575561) (lf 954846689523630104) (lf 9346855575561) (lf 9346855575561)) (node (lf 11363464594523139899412) (lf 1044951123033391140) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1777877) (lf 8781496945983028166692) (lf 1777877) (lf 1777877)) (lf 70927023841393)) (node (node (lf 10268876937) (lf 7516979228) (lf 10268876937) (lf 10268876937)) (node (lf 9224218816401005428890) (lf 1098994320172548156) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1990891) (lf 7231970450385677025328) (lf 1990891) (lf 1990891)) (lf 3359023)) (node (node (lf 126455045701766) (lf 13825065006) (lf 126455045701766) (lf 126455045701766)) (node (lf 6912811079) (lf 8560090965708674318344) (lf 6912811079) (lf 6912811079)) (lf 15772262573) (lf 3408225))))) (node (node (node (node (node (lf 155655) (lf 3539297) (lf 155655) (lf 155655)) (node (lf 57727112241189) (lf 17046683694) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893165191) (lf 9002857859474782650376) (lf 13893165191) (lf 13893165191)) (lf 138554170441932)) (node (node (lf 110511187435657) (lf 13087637548) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026184060943) (lf 950362884595482632) (lf 61026184060943) (lf 61026184060943)) (node (lf 8781650092016033906830) (lf 7010609502809062080526) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577781943)) (node (node (lf 3288473615) (lf 98966247473176) (lf 3288473615) (lf 3288473615)) (node (lf 12148170901) (lf 1153011673150939172) (lf 12148170901) (lf 12148170901)) (node (lf 761931) (lf 9445615761434799013924) (lf 761931) (lf 761931)) (lf 17249059068)) (node (node (lf 2080612379) (lf 1144052852273938460) (lf 2080612379) (lf 2080612379)) (node (lf 68723570860085) (lf 1071972722542493758) (lf 68723570860085) (lf 68723570860085)) (node (lf 8929278100447367282850) (lf 8781505959779352690736) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178801))) (node (node (node (lf 7158066364012550996100) (lf 3539313) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 112162400469046) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107668906181) (lf 6272631652368769122316) (lf 128107668906181) (lf 128107668906181)) (lf 139654017663206)) (node (node (lf 11476787339) (lf 13826023502) (lf 11476787339) (lf 11476787339)) (node (lf 26941189365777) (lf 950362884863918092) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327135043605) (lf 9445498659048394145812) (lf 64327135043605) (lf 64327135043605)) (lf 16980599027)) (node (node (lf 3422724115) (lf 3087335452) (lf 3422724115) (lf 3422724115)) (node (lf 34638307581975) (lf 1153044111294464038) (lf 34638307581975) (lf 34638307581975)) (node (lf 2056395) (lf 8781442903887011250214) (lf 2056395) (lf 2056395)) (lf 3293453)) (node (node (lf 86441664369572064459407374) (lf 11543085096) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 138551150149804) (lf 6272523563778688778248) (lf 138551150149804) (lf 138551150149804)) (node (lf 16443547813) (lf 9445831941913494585394) (lf 16443547813) (lf 16443547813)) (lf 3391803))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (node (lf 33538124898317) (lf 116561655005256) (lf 33538124898317) (lf 33538124898317)) (node (lf 1679437) (lf 7010555458514021908492) (lf 1679437) (lf 1679437)) (lf 16577896691)) (node (node (lf 95117487743109) (lf 83572547584016) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879678096) (lf 1071972719321268238) (lf 11879678096) (lf 11879678096)) (node (lf 680007) (lf 6272640672762163413028) (lf 680007) (lf 680007)) (lf 16980598973)) (node (node (lf 117108257235091) (lf 138546786975772) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282405017) (lf 950363986791481392) (lf 12282405017) (lf 12282405017)) (node (lf 16980353237) (lf 9445777892120896274470) (lf 16980353237) (lf 16980353237)) (lf 3473695)) (node (node (lf 6509764625) (lf 917544) (lf 6509764625) (lf 6509764625)) (node (lf 105015844192414) (lf 6567779555349635563528) (lf 105015844192414) (lf 105015844192414)) (lf 1908841) (lf 3490121))) (node (node (node (lf 11208417415) (lf 107214866432028) (lf 11208417415) (lf 11208417415)) (node (lf 11879686309) (lf 16912449632) (lf 11879686309) (lf 11879686309)) (node (lf 14832738445) (lf 9445831921022773657612) (lf 14832738445) (lf 14832738445)) (lf 16980549813)) (node (node (lf 113809185431691) (lf 100065222246416) (lf 113809185431691) (lf 113809185431691)) (node (lf 1482805) (lf 1004393987374891044) (lf 1482805) (lf 1482805)) (node (lf 1630359) (lf 8560081973902582349860) (lf 1630359) (lf 1630359)) (lf 141304358985967)) (node (node (lf 10268893319) (lf 786460) (lf 10268893319) (lf 10268893319)) (node (lf 138001528627387) (lf 950367285460631602) (lf 138001528627387) (lf 138001528627387)) (node (lf 942187) (lf 9445588743135569625130) (lf 942187) (lf 942187)) (lf 3506473)) (node (node (lf 99517413499013) (lf 113261241024556) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747322053) (lf 8560054936911655288840) (lf 117111747322053) (lf 117111747322053)) (lf 1958123) (lf 3490133)))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 837768493180338228) (lf 26940786647049) (lf 26940786647049)) (node (lf 12101532535098123534404) (lf 8781695088973470040072) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 138553767592108)) (node (node (lf 900803498022609030) (lf 13087146030) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 34637770743823) (lf 1098994316682887176) (lf 34637770743823) (lf 34637770743823)) (node (lf 13758963857) (lf 6125057704176870785044) (lf 13758963857) (lf 13758963857)) (lf 2105589)) (node (node (lf 3288473609) (lf 112160387203096) (lf 3288473609) (lf 3288473609)) (node (lf 134702322573461) (lf 950352991003951142) (lf 134702322573461) (lf 134702322573461)) (node (lf 614427) (lf 9445804912619148918820) (lf 614427) (lf 614427)) (lf 3293443)) (node (node (lf 10671579275) (lf 10603577374) (lf 10671579275) (lf 10671579275)) (node (lf 33538661785629) (lf 1153037516237963332) (lf 33538661785629) (lf 33538661785629)) (node (lf 7047258149) (lf 9003056039848619868208) (lf 7047258149) (lf 7047258149)) (lf 3195187))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 129205167038635) (lf 12214730806) (lf 129205167038635) (lf 129205167038635)) (node (lf 15638012041) (lf 9445471633052583362572) (lf 15638012041) (lf 15638012041)) (lf 70926084202601)) (node (node (lf 7453250302387237781643) (lf 1335392) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688721) (lf 950367282910494732) (lf 62125695688721) (lf 62125695688721)) (node (lf 102762974726246480931749908) (lf 6936777493816350752788) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 17114816747)) (node (node (lf 12013723795) (lf 327708) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 950362886877184042) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810525) (lf 7010564480006927826982) (lf 1810525) (lf 1810525)) (lf 3277077)) (node (node (lf 999903581552459926) (lf 7516569640) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216705591) (lf 9445363544462503018504) (lf 69823216705591) (lf 69823216705591)) (node (lf 7047274535) (lf 9445615774628938547260) (lf 7047274535) (lf 7047274535)) (lf 3277117))) (node (node (node (lf 7231862348606289805445) (lf 3539327) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 33538124849165) (lf 13690994764) (lf 33538124849165) (lf 33538124849165)) (node (lf 1495245658989871116) (lf 9445525676248111906828) (lf 1495245658989871116) (lf 1495245658989871116)) (lf 9224480056519836713138)) (node (node (lf 918813498284261508) (lf 819734300642738192) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 92487031319406406334308386) (lf 950350790772703252) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 103367511432038938879508502) (lf 8560036937906308562980) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 141304224522429)) (node (node (lf 117110136316053) (lf 98962489376796) (lf 117110136316053) (lf 117110136316053)) (node (lf 12215287960) (lf 1044951123838697520) (lf 12215287960) (lf 12215287960)) (node (lf 778319) (lf 6936768498711723900970) (lf 778319) (lf 778319)) (lf 3195173)) (node (node (lf 352291) (lf 109958679560232) (lf 352291) (lf 352291)) (node (lf 139650796011678) (lf 9002749773083725561864) (lf 139650796011678) (lf 139650796011678)) (lf 13282160193960349040712) (lf 3457357))) (node (node (node (lf 40134926016521) (lf 1597468) (lf 40134926016521) (lf 40134926016521)) (node (lf 11611185293) (lf 139654889193596) (lf 11611185293) (lf 11611185293)) (node (lf 12322848423038629232654) (lf 6493992582353198022670) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 139104664461525)) (node (node (lf 113810124955787) (lf 113259361976336) (lf 113810124955787) (lf 113810124955787)) (node (lf 29140480991253) (lf 1004399484933111844) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288981) (lf 6936777502612443775012) (lf 6510288981) (lf 6510288981)) (lf 140204310388927)) (node (node (lf 12282224791) (lf 954873077803057180) (lf 12282224791) (lf 12282224791)) (node (lf 105015911276715) (lf 1099000916571226162) (lf 105015911276715) (lf 105015911276715)) (node (lf 1990885) (lf 9445804915917683802154) (lf 1990885) (lf 1990885)) (lf 3244331)) (node (node (lf 1026915284114751620) (lf 138550008840236) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747289221) (lf 6936768480020026228744) (lf 117111747289221) (lf 117111747289221)) (lf 16846282987) (lf 3490135)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 10920940892388331929636) (lf 116560312827956) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 13490512069) (lf 6493893502061884063756) (lf 13490512069) (lf 13490512069)) (lf 69826572574767)) (node (node (lf 1812045835) (lf 13087719478) (lf 1812045835) (lf 1812045835)) (node (lf 61027123585063) (lf 950349690724188172) (lf 61027123585063) (lf 61027123585063)) (node (lf 13826064528) (lf 8560027921910960783380) (lf 13826064528) (lf 13826064528)) (lf 2105561)) (node (node (lf 9731956873) (lf 10201464856) (lf 9731956873) (lf 9731956873)) (node (lf 12148056213) (lf 1004406082137194534) (lf 12148056213) (lf 12148056213)) (node (lf 1810643) (lf 7010528451209908797478) (lf 1810643) (lf 1810643)) (lf 3211529)) (node (node (lf 4093878299) (lf 109961766567966) (lf 4093878299) (lf 4093878299)) (node (lf 11658617006051033448476) (lf 1153049062921994344) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1908965) (lf 7010609522600271380530) (lf 1908965) (lf 1908965)) (lf 3506485))) (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (node (lf 8633913990596238000266) (lf 112162668904506) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302231115) (lf 9445480640251838119948) (lf 5302231115) (lf 5302231115)) (lf 1657395039200723048)) (node (node (lf 42334217805837) (lf 16912769148) (lf 42334217805837) (lf 42334217805837)) (node (lf 11215841098488869093392) (lf 950340894765252622) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8117540287063797563540) (lf 8560136008302017871892) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2072701)) (node (node (lf 46732801122323) (lf 138546786926620) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282388631) (lf 1044951123436044330) (lf 12282388631) (lf 12282388631)) (node (lf 6510321693) (lf 7231970444888118886438) (lf 6510321693) (lf 6510321693)) (lf 3473689)) (node (node (lf 2080612377) (lf 954862082686615592) (lf 2080612377) (lf 2080612377)) (node (lf 34638307647519) (lf 6936615357632695353352) (lf 34638307647519) (lf 34638307647519)) (node (lf 15638257863) (lf 9445804925813288452156) (lf 15638257863) (lf 15638257863)) (lf 3178821))) (node (node (node (lf 2617368583) (lf 878288798419763216) (lf 2617368583) (lf 2617368583)) (node (lf 97318390292621) (lf 13825212494) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980293) (lf 8560136003903971360780) (lf 13758980293) (lf 13758980293)) (lf 68727329169461)) (node (node (lf 918828891648401540) (lf 1143993478645252112) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 133603213615283) (lf 950362885400789012) (lf 133603213615283) (lf 133603213615283)) (node (lf 2023641) (lf 6494019616045590200356) (lf 2023641) (lf 2023641)) (lf 9445872513900345000124)) (node (node (lf 954862087250813074) (lf 1135007169977434140) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 33539064487979) (lf 1099000916437008432) (lf 33539064487979) (lf 33539064487979)) (node (lf 2089183) (lf 9445525692740786323498) (lf 2089183) (lf 2089183)) (lf 3326245)) (node (node (lf 1400995) (lf 116555749425192) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 6567788562548890320904) (lf 1614019) (lf 1614019)) (lf 13282160193960348811304) (lf 3440975))) (node (node (node (lf 79791760605864921497911300) (lf 138551552344092) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 34637904994347) (lf 950349690455752712) (lf 34637904994347) (lf 34637904994347)) (node (lf 16040714443) (lf 8560036925811680657422) (lf 16040714443) (lf 16040714443)) (lf 2023667)) (node (node (lf 927820697673220230) (lf 138548129792016) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 64325524299813) (lf 1004406082002976804) (lf 64325524299813) (lf 64325524299813)) (node (lf 6510288921) (lf 7010609514903689986084) (lf 6510288921) (lf 6510288921)) (lf 9445881518900173848766)) (node (node (lf 10330573011789929414664) (lf 1144027563506122780) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9224227824150620029098) (lf 950367286131720252) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990887) (lf 9002812845468741419056) (lf 1990887) (lf 1990887)) (lf 3391789)) (node (node (lf 88859811084653856798556166) (lf 12482723886) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172895966150788) (lf 9002803816279254106120) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15772246187) (lf 3490139)))) (node (node (node (node (lf 1335435) (lf 3441009) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 139650057355316) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 6936642381429482881036) (lf 128106595147913) (lf 128106595147913)) (lf 110620845065368920025317422)) (node (node (lf 9597722763) (lf 13423370312) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 1004396184787566604) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1728707) (lf 6567788569145960087572) (lf 1728707) (lf 1728707)) (lf 8523849851)) (node (node (lf 11879456909) (lf 86864103194652) (lf 11879456909) (lf 11879456909)) (node (lf 134702322458773) (lf 1044957720237375526) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827027) (lf 6936768496512700645414) (lf 1827027) (lf 1827027)) (lf 3178765)) (node (node (lf 33537050976269) (lf 10603986974) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100905971885) (lf 1153055659186454644) (lf 139100905971885) (lf 139100905971885)) (node (lf 2007269) (lf 9445579740334361378866) (lf 2007269) (lf 2007269)) (lf 3473719))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (node (lf 33538393350187) (lf 12483166266) (lf 33538393350187) (lf 33538393350187)) (node (lf 13758980235) (lf 8560054939110678544396) (lf 13758980235) (lf 13758980235)) (lf 13577380161132323209264)) (node (node (lf 81000834017453136196747268) (lf 954873085252239432) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879678096) (lf 950357387439915022) (lf 11879678096) (lf 11879678096)) (node (lf 729171) (lf 9003056024455457079316) (lf 729171) (lf 729171)) (lf 114852675792889672658288700)) (node (node (lf 46732801187861) (lf 11543085084) (lf 46732801187861) (lf 46732801187861)) (node (lf 16577388711) (lf 950357389721616432) (lf 16577388711) (lf 16577388711)) (node (lf 8389369933) (lf 9445579733737291612198) (lf 8389369933) (lf 8389369933)) (lf 3440925)) (node (node (lf 6509813777) (lf 13690830888) (lf 6509813777) (lf 6509813777)) (node (lf 105015911309471) (lf 6936642379230459625480) (lf 105015911309471) (lf 105015911309471)) (node (lf 16040911015) (lf 9445804930211334963268) (lf 16040911015) (lf 16040911015)) (lf 3293509))) (node (node (node (lf 13355786375) (lf 107212584632344) (lf 13355786375) (lf 13355786375)) (node (lf 11611234469) (lf 14227996756) (lf 11611234469) (lf 11611234469)) (node (lf 1810637) (lf 9445588726642895208460) (lf 1810637) (lf 1810637)) (lf 16980549875)) (node (node (lf 81604190059559036492267526) (lf 774698303832293392) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8929061901273753084066) (lf 1098994317488193556) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1728663) (lf 9445498667844487168036) (lf 1728663) (lf 1728663)) (lf 115457138711704186634616894)) (node (node (lf 3691192343) (lf 13422362652) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550600218) (lf 950362887414054962) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876645) (lf 7231970447087142141994) (lf 876645) (lf 876645)) (lf 3309863)) (node (node (lf 88253503491431971867082756) (lf 6863008545114027376684) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 46734412161093) (lf 9445480638052814864392) (lf 46734412161093) (lf 46734412161093)) (lf 128108541542600) (lf 3375445))) (node (node (node (lf 110511187370119) (lf 98966985670696) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941189316623) (lf 950352988990685192) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040714383) (lf 6936768483318561112078) (lf 16040714383) (lf 16040714383)) (lf 17114783987)) (node (node (lf 1140973581) (lf 86871619387416) (lf 1140973581) (lf 1140973581)) (node (lf 11363716799950764785684) (lf 1044957720103157796) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 14564368537) (lf 9002857874867945439268) (lf 14564368537) (lf 14564368537)) (lf 70927023841377)) (node (node (lf 14563877013) (lf 138546787385372) (lf 14563877013) (lf 14563877013)) (node (lf 9224227823600260169882) (lf 1099000917242314812) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 8560136023695180660784) (lf 1925315) (lf 1925315)) (lf 3440943)) (node (node (lf 1035927981061849222) (lf 14227767342) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893181639) (lf 9002812823478508863496) (lf 13893181639) (lf 13893181639)) (lf 16980418765) (lf 3440993))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 139646433361966) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486430125394151096454) (lf 9445579717244617195528) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 138554170441900)) (node (node (lf 684626317392527492) (lf 107214597963822) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 34637770743847) (lf 950367282642059272) (lf 34637770743847) (lf 34637770743847)) (node (lf 13893214409) (lf 8560136005003482988558) (lf 13893214409) (lf 13893214409)) (lf 2023669)) (node (node (lf 1140957193) (lf 100065759117336) (lf 1140957193) (lf 1140957193)) (node (lf 16443154611) (lf 1153037514090479652) (lf 16443154611) (lf 16443154611)) (node (lf 1007709) (lf 8781695104366632828964) (lf 1007709) (lf 1007709)) (lf 3195139)) (node (node (lf 3959660571) (lf 86864505929758) (lf 3959660571) (lf 3959660571)) (node (lf 33539064438813) (lf 1071979319612260414) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 9445588746434104508464) (lf 1876069) (lf 1876069)) (lf 3211569))) (node (node (node (lf 872488965) (lf 3228021) (lf 872488965) (lf 872488965)) (node (lf 90068884532266470469812234) (lf 113261912113206) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128106595131529) (lf 6493992581253686394892) (lf 128106595131529) (lf 128106595131529)) (lf 131407344877774)) (node (node (lf 13624270987) (lf 14228414548) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688749) (lf 1004406080392364044) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762974726248130400632900) (lf 6936768486617095995412) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16980599019)) (node (node (lf 10134659219) (lf 98959536488476) (lf 10134659219) (lf 10134659219)) (node (lf 11437260579116744491030) (lf 950356289807319082) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1663131) (lf 9002803832771928522790) (lf 1663131) (lf 1663131)) (lf 3162383)) (node (node (lf 105014032031887) (lf 100059182383144) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564735) (lf 6493884492663606050824) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 8781505966376422457404) (lf 15369543845) (lf 15369543845)) (lf 3440955))) (node (node (node (lf 11074183301) (lf 3441023) (lf 11074183301) (lf 11074183301)) (node (lf 33538393350181) (lf 13422559304) (lf 33538393350181) (lf 33538393350181)) (node (lf 42336231399437) (lf 7231916387398939181068) (lf 42336231399437) (lf 42336231399437)) (lf 16443662515)) (node (node (lf 112709673787525) (lf 79167521783824) (lf 112709673787525) (lf 112709673787525)) (node (lf 1466419) (lf 1098994317085540366) (lf 1466419) (lf 1466419)) (node (lf 974919) (lf 6494001601647080685604) (lf 974919) (lf 974919)) (lf 17249050869)) (node (node (lf 117110136283283) (lf 139646432821276) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499317) (lf 1004407182319927344) (lf 1499317) (lf 1499317)) (node (lf 16980353229) (lf 9003083055948826001446) (lf 16980353229) (lf 16980353229)) (lf 3490079)) (node (node (lf 1297053187236364304) (lf 16912449576) (lf 1297053187236364304) (lf 1297053187236364304)) (node (lf 139650796044470) (lf 6936714436824497684488) (lf 139650796044470) (lf 139650796044470)) (lf 62129454243881) (lf 3244363))) (node (node (node (lf 13356032135) (lf 286748) (lf 13356032135) (lf 13356032135)) (node (lf 12685025453) (lf 17046683744) (lf 12685025453) (lf 12685025453)) (node (lf 1695823) (lf 6493920524759159963662) (lf 1695823) (lf 1695823)) (lf 16443547861)) (node (node (lf 87420906365063) (lf 102264245534736) (lf 87420906365063) (lf 87420906365063)) (node (lf 33538661834789) (lf 950352990869733412) (lf 33538661834789) (lf 33538661834789)) (node (lf 2023575) (lf 8781442902787499622436) (lf 2023575) (lf 2023575)) (lf 141304358985919)) (node (node (lf 12282175639) (lf 917532) (lf 12282175639) (lf 12282175639)) (node (lf 103916399648923) (lf 1044951123972915250) (lf 103916399648923) (lf 103916399648923)) (node (lf 106994141370981130044981282) (lf 8560172049193664806954) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522857)) (node (node (lf 125906229502117) (lf 116559775957036) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377215173) (lf 8781415865796572561416) (lf 125908377215173) (lf 125908377215173)) (lf 2056427) (lf 3539285)))) (node (node (node (node (lf 1335429) (lf 3228009) (lf 1335429) (lf 1335429)) (node (lf 57727649128485) (lf 109963242962996) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527523827993837576) (lf 9003056017858387312648) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 1957999)) (node (node (lf 900803498022609028) (lf 12080930868) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 61027123585067) (lf 1153037512211431432) (lf 61027123585067) (lf 61027123585067)) (node (lf 13826097352) (lf 6493992585651732906004) (lf 13826097352) (lf 13826097352)) (lf 2007273)) (node (node (lf 79724190736521) (lf 113259898847256) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685058213) (lf 950356289538883622) (lf 12685058213) (lf 12685058213)) (node (lf 1007643) (lf 9445831934216913190948) (lf 1007643) (lf 1007643)) (lf 3318163)) (node (node (lf 12550660251) (lf 98966650126366) (lf 12550660251) (lf 12550660251)) (node (lf 68723570810925) (lf 1153044113307729988) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852564549) (lf 9445777897618454413360) (lf 7852564549) (lf 7852564549)) (lf 3227955))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 837764100167843978) (lf 138550679928886) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128107668906121) (lf 6494001588452941152268) (lf 128107668906121) (lf 128107668906121)) (lf 62129856913457)) (node (node (lf 1155085) (lf 1597536) (lf 1155085) (lf 1155085)) (node (lf 62125695672361) (lf 1071972719187050508) (lf 62125695672361) (lf 62125695672361)) (node (lf 134705007206549) (lf 9002812830075578630164) (lf 134705007206549) (lf 134705007206549)) (lf 17114816699)) (node (node (lf 12013756563) (lf 109955994943516) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503480342) (lf 1004406082405629994) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510321749) (lf 8560090982201348735014) (lf 6510321749) (lf 6510321749)) (lf 3293461)) (node (node (lf 999903581552459918) (lf 139646432821288) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 34638576082975) (lf 6051171642093026263048) (lf 34638576082975) (lf 34638576082975)) (node (lf 7449927719) (lf 8781695117560772362300) (lf 7449927719) (lf 7449927719)) (lf 3309885))) (node (node (node (lf 1105927) (lf 878285499884830736) (lf 1105927) (lf 1105927)) (node (lf 11068316686594672508940) (lf 13691125836) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 12249052438445024641036) (lf 9445534683447366664204) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 2007157)) (node (node (lf 7527046280383705464964) (lf 837748699420655632) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 92487031301390908245950482) (lf 950352989795991572) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1777875) (lf 8781397866791225835556) (lf 1777875) (lf 1777875)) (lf 16980549853)) (node (node (lf 117110136283269) (lf 837769590141796380) (lf 117110136283269) (lf 117110136283269)) (node (lf 1531963) (lf 1044957720908464176) (lf 1531963) (lf 1531963)) (node (lf 1040479) (lf 7010555475006696325162) (lf 1040479) (lf 1040479)) (lf 3227941)) (node (node (lf 417827) (lf 112157702848552) (lf 417827) (lf 417827)) (node (lf 1144019321196298398) (lf 9445471630853560107016) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 13282160193960349040680) (lf 3490125))) (node (node (node (lf 40134926082057) (lf 116559171977244) (lf 40134926082057) (lf 40134926082057)) (node (lf 12684992653) (lf 950336496316022792) (lf 12684992653) (lf 12684992653)) (node (lf 12322920488879339945998) (lf 6936714440123032567822) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 139104664330421)) (node (node (lf 113810124955783) (lf 116557896908816) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987412517) (lf 950357388916310052) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385289) (lf 8560090981101837107236) (lf 5973385289) (lf 5973385289)) (lf 9445881521099734106334)) (node (node (lf 12282159239) (lf 954875276826345500) (lf 12282159239) (lf 12282159239)) (node (lf 105015911211163) (lf 1153037515030003762) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876163) (lf 9445831937515448074282) (lf 1876163) (lf 1876163)) (lf 3260715)) (node (node (lf 1026919682161262724) (lf 139649520484396) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670172896167502018) (lf 7010555456314998652936) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040943819) (lf 3359067)))) (node (node (node (node (lf 1335431) (lf 3342703) (lf 1335431) (lf 1335431)) (node (lf 89464347790445215167578120) (lf 12080382004) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 128106595147973) (lf 6936615359831718608908) (lf 128106595147973) (lf 128106595147973)) (lf 62129856700463)) (node (node (lf 2885787659) (lf 12483584058) (lf 2885787659) (lf 2885787659)) (node (lf 61026049777679) (lf 1004392886252634124) (lf 61026049777679) (lf 61026049777679)) (node (lf 13691846800) (lf 9002749779680795328532) (lf 13691846800) (lf 13691846800)) (lf 1908953)) (node (node (lf 11879456911) (lf 138548666662936) (lf 11879456911) (lf 11879456911)) (node (lf 16443154597) (lf 950363986120392742) (lf 16443154597) (lf 16443154597)) (node (lf 1810635) (lf 8560054953404329705510) (lf 1810635) (lf 1810635)) (lf 3227913)) (node (node (lf 1946329101) (lf 112160789856286) (lf 1946329101) (lf 1946329101)) (node (lf 103916399665325) (lf 1099009165123027054) (lf 103916399665325) (lf 103916399665325)) (node (lf 16443580645) (lf 8560136024794692288562) (lf 16443580645) (lf 16443580645)) (lf 3359031))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (node (lf 1053944578863022218) (lf 113262180548666) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5167996939) (lf 6494019602851450667020) (lf 5167996939) (lf 5167996939)) (lf 13577380161132323209264)) (node (node (lf 80999653353768227677749252) (lf 16913031292) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124826914795126824) (lf 950349690858405902) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9003002018649834406036) (lf 9002857866071852417044) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 70926889558077)) (node (node (lf 29139004497941) (lf 139646432772124) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819292327) (lf 1071972721200316458) (lf 12819292327) (lf 12819292327)) (node (lf 6241820749) (lf 8560136018197622521894) (lf 6241820749) (lf 6241820749)) (lf 3490073)) (node (node (lf 2080612369) (lf 12214255656) (lf 2080612369) (lf 2080612369)) (node (lf 69823216672815) (lf 8559928836122088685576) (lf 69823216672815) (lf 69823216672815)) (node (lf 15638257831) (lf 9445831947411052724284) (lf 15638257831) (lf 15638257831)) (lf 3195205))) (node (node (node (lf 9597689991) (lf 878304191582781456) (lf 9597689991) (lf 9597689991)) (node (lf 11879686315) (lf 13825343566) (lf 11879686315) (lf 11879686315)) (node (lf 13758980237) (lf 8781496932788888633356) (lf 13758980237) (lf 13758980237)) (lf 13724904574675183108148)) (node (node (lf 1171471) (lf 711647908646338576) (lf 1171471) (lf 1171471)) (node (lf 133602810945683) (lf 950363984912433172) (lf 133602810945683) (lf 133602810945683)) (node (lf 1777815) (lf 6936741473815424745508) (lf 1777815) (lf 1777815)) (lf 2089087)) (node (node (lf 7822230218758660702340) (lf 12482723868) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638576115755) (lf 1153037514895786032) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826975) (lf 6936777505910978658346) (lf 1826975) (lf 1826975)) (lf 3162407)) (node (node (lf 1466531) (lf 139646433361960) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 6936723444023752441864) (lf 1630403) (lf 1630403)) (lf 13282160193960214593576) (lf 3457359))) (node (node (node (lf 79791760605869320014209030) (lf 10940039198) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26941189349391) (lf 1004392885984198664) (lf 26941189349391) (lf 26941189349391)) (node (lf 13893197967) (lf 9445480641351349747726) (lf 13893197967) (lf 13893197967)) (lf 2089207)) (node (node (lf 927828394254614662) (lf 139647641436176) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64325524299797) (lf 950363985986175012) (lf 64325524299797) (lf 64325524299797)) (node (lf 5973286937) (lf 7231970443788607258660) (lf 5973286937) (lf 5973286937)) (lf 9408965512754617893054)) (node (node (lf 10268893333) (lf 116554675683356) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150620029082) (lf 1044951124644003900) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892547) (lf 9445534703238575964208) (lf 1892547) (lf 1892547)) (lf 3457325)) (node (node (lf 100066766635142) (lf 13422362670) (lf 100066766635142) (lf 100066766635142)) (node (lf 1630279) (lf 9445525674049088651272) (lf 1630279) (lf 1630279)) (lf 16980467917) (lf 3318163)))) (node (node (node (node (lf 1597579) (lf 3457393) (lf 1597579) (lf 1597579)) (node (lf 32438747504683) (lf 1135006070466150452) (lf 32438747504683) (lf 32438747504683)) (node (lf 14564270277) (lf 7231790286609372577804) (lf 14564270277) (lf 14564270277)) (lf 140203773485263)) (node (node (lf 10403029131) (lf 13691543628) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 950356287794053132) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1990867) (lf 6936723450620822208532) (lf 1990867) (lf 1990867)) (lf 8389615675)) (node (node (lf 11879456905) (lf 86864505847836) (lf 11879456905) (lf 11879456905)) (node (lf 9002857884217955877012) (lf 1071972720931880998) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728715) (lf 7010555472807673069606) (lf 1728715) (lf 1728715)) (lf 3195149)) (node (node (lf 85837127663780156267462668) (lf 10604118046) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 103916332548268) (lf 1153055659991761012) (lf 103916332548268) (lf 103916332548268)) (node (lf 1876165) (lf 9445588747533616136242) (lf 1876165) (lf 1876165)) (lf 3506487))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 138550948364346) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772278987) (lf 8781415867995595816972) (lf 15772278987) (lf 15772278987)) (lf 1657395039200673840)) (node (node (lf 81000834017453136398098436) (lf 1135017070347386952) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1450156) (lf 950362884998135822) (lf 1450156) (lf 1450156)) (node (lf 729159) (lf 9445777882225291624468) (lf 729159) (lf 729159)) (lf 14020102025499227422780)) (node (node (lf 83417800140907063963435012) (lf 954857684640038940) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015642841255) (lf 1004400585250062384) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241755165) (lf 9445588740936546369574) (lf 6241755165) (lf 6241755165)) (lf 3473693)) (node (node (lf 1946361873) (lf 13825065000) (lf 1946361873) (lf 1946361873)) (node (lf 140200551866551) (lf 6125057697579801018376) (lf 140200551866551) (lf 140200551866551)) (node (lf 16577781927) (lf 9445831971600308535400) (lf 16577781927) (lf 16577781927)) (lf 3342661))) (node (node (node (lf 10134610055) (lf 878301993096364056) (lf 10134610055) (lf 10134610055)) (node (lf 12684992683) (lf 138552693194836) (lf 12684992683) (lf 12684992683)) (node (lf 1679501) (lf 8560172032700990390284) (lf 1679501) (lf 1679501)) (lf 16443662517)) (node (node (lf 81605370651179753903570950) (lf 94567664025616) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8929043885775664726162) (lf 1153037513016737812) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827015) (lf 6936768495413189017636) (lf 1827015) (lf 1827015)) (lf 115457138711704186097745982)) (node (node (lf 3691241495) (lf 13690830876) (lf 3691241495) (lf 3691241495)) (node (lf 105016045559987) (lf 846774592856358962) (lf 105016045559987) (lf 105016045559987)) (node (lf 942181) (lf 8560136020396645777450) (lf 942181) (lf 942181)) (lf 3375401)) (node (node (lf 88255274378863047984037892) (lf 100067101294636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 6494019600652427411464) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1925227) (lf 3391829))) (node (node (node (lf 84122371432581) (lf 1335336) (lf 84122371432581) (lf 84122371432581)) (node (lf 61026184060967) (lf 950356287525617672) (lf 61026184060967) (lf 61026184060967)) (node (lf 113813078204559) (lf 9002803819577788989454) (lf 113813078204559) (lf 113813078204559)) (lf 16577880247)) (node (node (lf 26939175854093) (lf 10200875032) (lf 26939175854093) (lf 26939175854093)) (node (lf 11363716799950764670996) (lf 1071972720797663268) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1777865) (lf 9445579732637779984420) (lf 1777865) (lf 1777865)) (lf 70927023743073)) (node (node (lf 14563877001) (lf 139646433230876) (lf 14563877001) (lf 14563877001)) (node (lf 1548349) (lf 1153037515701092412) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 8781496952580097933360) (lf 1925283) (lf 1925283)) (lf 3457327)) (node (node (lf 1035927981061849222) (lf 786478) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503794375) (lf 9445534681248343408648) (lf 15503794375) (lf 15503794375)) (lf 16980418733) (lf 3473761))))))
set_option maxRecDepth 524288 in
private def p26966 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b741d889d8818f031c01244a9893212a2259c4b307ca0f9c304441187f210423bfc8210efe0a72758c82f10391f6627d8eb08e1b001c3fb870c8cdf19bc3ec4ef58b2a161225bc49b0a8a12da72fc5551cbd27964f481b913c93bce272818097b7200c3f24bcb981a2f2c1028bda8fa3210c3e84ef18d520e6433286d49d0b1aa41cc8e849d0307547404ee7876e3b8a4f2c9e513153ac624d8eb09dc3130c260832e87cb126c1f24e638936398a4f2c9e91dce39cc4f2481f9042207a4f2c9e913ca3aec76c49e5831e3b644d289df13b207cc1d389ef0ce6058c7788ef30a96155c0e181ab11be035c0758ee113c93bce4f786ff13d53bc64d289d9055627aa777c1c311bd3bb635483c11dd13bae1f384b29dd3155438186770de13b9e7728ed89057126c2a2866f10553b961e085551ccd3ac63318eb097df2fbc68f820319c13aee2ab8e668fb3126c2a28eba8f071ecc3c1479b8a9e1e7c3cd8803105e1f64423846f0a161b8a771c1f3065d3b8630c86e11dbf0a7476ec8491db720843bf4ed98382240276bc49b1d753b562ab816d031e06ca769c43b0a553b46199831e9ce7155c7394e5f877e397a767c07f00f60092766c32b1d970d6c3cc8ec990721e92763c69d1cf11e5e42187968fd3210c3f484cc9d8b19f43408584896f13f425b4ec390921f5e41087d69d8319bc2a286d49d7f0b246e94ebd8aae0f046e54ebb829a12da75cc4f30ab13ade24f852a9d6b16dc2ee4ead9d5a1b72759c59b03d53ac62a284b69d5f15ac2ee4ead9cfe1562755c5290da93aa617a8cf29d4f0cac752c82f0f353a8e33c86750b09209e41688269d431ab435585849d3f127c355864c8e5f126c3974e9d852235fa74dc5550d5e0f0437b4e998936150c25b4e97893612da1f2c3e509653a562ca86069d27126c259480190062002748c5e51ca93a3e09582da9d1b05ac047c40109d102360468009011d3a2e2d88e898b2a1772743c2c91b3919a632f86690b093a1616983769d07063407181aa8f431ecc3d04e818bd608ca73fc7f91cfb210c4204e7b831e155c6e5837702d205b416f4e798a9e19cc1dc86dc9cef375435e4837907220da41dc83b1cea12aa3f0c7e10d7a20bc41d441388261f063ef88390f8139d641787e09ce70ef40b68dca9ce320dc737c839108939b62d886ee9bab375441b4e6b8cba19842c2474790061d1a39dc8390e7539a634e86bc9ccf058c6e54e65831a06b20efc03703bd398e2a183e509691836050860c8eaf01d43ab88310e2539862f886249cbf1abc71ec6830de117062c485ce83fb074c2e081fc9c4b074c712833d09d2170471e4e2583a607e46eec6791c490dae0ea836b1bba08ca72ec04101a5396e31782b68e6f200c39b4e59808237240654e578f161d2a72ac5950c11394e2f580a104c208d2724c5b71c9139462de86249c9f02a429540d58b3a1b52068c0d100160352726c4ff09d1392e2f582309c9301840ff4e478bc20a4404c82249c8b16dc6fe47ad902a1eb2721c1c311f139062d886249c7f026414482249c7b019c0fd4e3b814a08ca71cc7690e9538de0eb83070c8e0b7a3dec7f70f7938d66fb874a88af115c232852a9c6705c41a64e3188020092717c097017938b61e884a507c1371e2f08dc69c570674714c09301fe02da713c4f909d107f603381fc9c4b170427444b1809212c2407c82d101d388e2f286069c43064c0c880249c3f07341a987aa8e3f20cc38f4e1d8a8e1b5270dc10b056938662bd86249c2f03fc15a4e1585060ada709c757106238463c282b48e0f1c1c0034e0f8b42181a078c1a901e10fd61ea846307e938361e8858f094a0f8a415c4f9096d118623084550a551e2e418878a828319640a0870f1055382e3c7882d0ed938260cd83949c0f042c05b4e0587aa0fd2701c06709d138062d885dc9bff0f441f186590f771eec414c815105137f603081fa9bf707dc0fc80130ae608da6fcc5a503a20c5c0f54df790621d5a3adc1d10096169c0f7470b8e161d6a6fac3d700c6120c2dd84069be718146f8c5e70bd214aa6f7c75710621e126f6c7590ed720cc3b547ab833a025c122839504421da43d54deb8ed21c726f4c3d50096169c1f84de787aa012c2d383f28e5f13ec25c470f8e1e1cba3b4c8310ed137963ac878d90661e32002c1cf000a013c167832103f91c963fb87249bc71c843dcc82d0f71378632382e09bbf074402585a703d932d602180ca8e9f20b43a74c958bea02ac11a48098e1620242b3460d8be208ca305c60b0ad61832604c1cd00aa0a240fa4bf397e6325417b8cf897e70bd417c8cb497cf014c2d681f497c72f8c5f38bef051e2fca5f3c27904ea30225f1cbdf17ce0a0c5f14ddd815614aa6edc0a50bd608da212c20904022f2212ac0a104aa032a20bc425082e13a2555c5f10c4d2aa65548aab09d1376635986b10b0917be0c6802489630f5425885a307e917b62f785ed0a55175e41c87de8bab175c2ad85d49baf1f84417873c9bab20e43fd47118e221f62379c6af0de518ae2f882368c5318ac2b986289ba7061c1c1835a86eb17d4295436b86d602a411a437386ea14a41b9461d8b56178430e4dd182d2062c0d94dcf8bee17f42c24dcd8bf217fc2c24dcb831e06b26e4c09f014614aa6e3c1cd051e0d4c1114dc582560b7a6e1c1c903bd) (q (ReplayFast.packedGroup 6 0x1f4434e86130db6131c2384f0f8bca1822786c3c303593c2e3eb88490dc1104e1ee8537082612a2784c04507e11c262a7815d0ce61c2442586da9e0f11ac76186da9e0b1a0c1e186f69def11343e6873e9dd70f047734ee9802a0542773c6af0de13b563eb8744811f017c0474eb98c2a1b7a758c50b0db517b60c781b2890317b424084429d5b3b6436a446d87f211b274fc6c50a553a3e761846a9d1b0f742548e8788923a0e3e687e29cdf11d42954e6d8952175c3fd8558881b14dc1ee840d0951399e38888229ccb05a401246dd8d3a1b72729c1ab031e0f1a725c61708e138fe0b481309c3f16641f84dff8142034a6fdc04b0b4e07c25f3c6a30ddd24f621a846a9087142c35f483980920fc2419c615076e1b82418c4530a550bf617e893c905f022c01d803f097120b601d803f096905be0b7805d80ba13a21f5c3eb1d252086224846b102f1f443e444b3893612ca40ac58f1bfd00160e980048f5707343d548138ce63b9a405c2751c3d077e2c981de900f155c746480383a6392a3fbc1d51bf51fd60ea8e4a8fe7072c71f4425840e10923d9c20b17cd0b3e0e782ce859b073c16642d1839e0b420fac1cb03e908960e68224844307341104227839a089a111c1cd044508a60e6822887bf0f441ef43e187a20f821f1c3d107c5078e0e481e288db153423644ab893212aa253c499094d12b624c84ac8ab3152c2ac46dd8a9e1b720d2c55103491b7e2a786de8db7153c36d46e38a9e1b8a239c54d08e511c62a6847088d71534235446f8a9a11ba0f0c1c903c107760e481dc8ecf1ecc3b347ed90061fb2384c8030e111d0640187408f8b200c3e24007905a001a395c82d0e551c5e41687168e0f20cc38347b790661eda3a6c8330e991f3641087cc8eef20843bb476390421d8a266c82f09991d8641787608f8f20e43e347cb90721f2a3bac8390ee91fae42187ea8f47210c3d1477b90861dea3d8c7b1102d1fc63d888128f7f1ec43df47298fee1ca238cc7f70e311cb640a872c8fdf20c43f7472790621c9a2b3c80b0acd1fbe40385668a231fcc28847ed8fea14423f5c7ef0a211f1e3f88510899b1fac26647098fda133221cc7c70871001e38480069c8f152c75c4e45860e191c096833505bd0f9627c854307c938ee0b181ac8dc3153c370466d8a8a19b2442c555110938362808e6e9bfb155c7324de183ae3a3a6edc0351c1937460e68e469b97075471d4dc583a637f2306c1d50c1932560ea8dda93df075c6f049ed8b7a2aaa379c5550de518ae0ea862a83e307440f841ef83a207ba1f7c3d507dd0fce1ea83f28c9b127c3264131894204c20f5c1d103d507b60e881ec83d307440f441ff83a607fa117c1d5045d07ee0e981fa83f3074c0fc41f783a607da25dc49b097512d624d84b48973126c25c444387b2110a1f8c3d507e1101e1eb8406846f075411b423183aa08c211ac1d5046908ce0ea8232890b154c24246f78aaa1bda377c5550ddd0b860eb82e085c7075c17142df83ae0b7a16dc1d705b50b760eb82dc93d7075c6e241b18aae06c20d5c557035506b62ab81ac8de3155437846f58aaa1bd24f4c3bd1da9279e3518ee88cfb19f474f49e583aa394a4f1c1d31c8927860ea8c9493bf155c6e849db82c206020d9c557036527661ff84e8931739cc1a64157802a055a480c7df004906be2ab81ae91bf00e4043466d893619b477548858d0239b2441c16d09d11f962a983fd09d10bf64f482fd09f6126c4f289ed110622140e081c30372240446f898b0aae058c3ef834b06921f941d289db13be278c1c88e6f028a052c01280e71d1a06ac34486770cea063c4f782dd13c21bf474347e589e6070448081b91316152c4f289ed0a820d2c1a489db13be0e444f587011d72399c3fc89e11086061c34f82c90f460d6c1d489d88fbf155c741441d883a13a23e0c4a516a51af632a86bc85fb1f044f389e513da27a4276854b09fe12642a081c1038606e448088df1316155c0b18e6f069204cc4ef834b13b60e4432a84ab0fbe1f9441c8803108a1e5417e82c913c23b946e589ef074e1a7437e8ef68f831f044f347c38c7a3ac43e147cf90061f3a35ec4990a820e4435e47c193d207043e0483b8b3617723e0c90113d2278c4f289ed1e0a13bc24c85410372262c73389e107161a7c1a587c113b61af635e813d1075399e2ab854b1dca399c73989ef074e277c34e86731d593c164f686fd13de0d2c4ed813d0f820e4424c84ef0a8212ac3f288030f2a0bf40dc898b1dca0d244f082c913bd1f0632a834b13b510363e0840c9e07038c07380249e031a6477dc5c50c713bbe188834c9d6707447594ed98d4e1a942c24eaf905e1f0a3a1c7b30e8539be0b1808503013926188839e9083210c2a788410db91e3e416878e93cb27a476c89e91cde1a8c38189e51df6155433b86ef1c7a3bbc4d289eb13b20aac15f89df02c6140c4f088831c9202140c0834b1d1e0e7c4ed8383059235c2724c9a513be27640f989eb05560afc44189e30b96392427485bb08f207f43138eaf1a4539262918b4d161e39240d54e6f93de27a44f289e11cde27aa77fc6a10a9e0eb477bc6730db939be37f83490696277c4ed86731dfa3bdc3d2ce6f0f493bf635083ad1d7d3bee0dc898a8cdf13f43374e3d8aae0f0c71e4ef9815e113277bc6a10a9e) (ReplayFast.packedGroup 6 0x41e619b90778b6e07e2838c64305a12a5e8388aa1154e091c54b5071a0e22bb41258af4a0eb083c839c249134941660179058a0e309241268b42a0df166c836c03d03d941ae3a9871900e141a638c8752a0cf15cc30450658e4e0382831c3170da90ae611f82b8a06316448185061837a2592819d0331516083457e5033841e40ca715c02d1c55417e216808891fb23f44ce505d90f206e4436505b805e024c82cd01903c541468289057969e25940dd88f8969f06d40dc891295032bb45408211169d41562db81fea0a706e453350518aae413e4ce892111fb070447e504d947606e44ab500da01a268a825c3b3144141261808342a08f065c71450458e961da46e850439c72078a820c5b7207f016c0ff503d928240ee4ff81b9131940e62ab903907760ec44c950398aaa155c4d183af148140de0dc8968a06b070448b5033842629da818c02f03c540be2de81f8a05b10b409047af8e4a1eba815c06103ed40a64c983bb1481409e0e08940962b2bd45a18201162940962db9016a047016c0fd49d780b607da4e9c05b135f16dc0fd49ab8aa615544d589af0aa615544d5861713a526ae30a8613135527462a9855513ae26b430c89d08577042c15d502181fa02da80fc409091d407671a8ffca03713cc522501999aa02da80bc1fb0032161280ac725016d404e0dc8988a0230ee41d68992a01f065c05b4ffb80a63fea806c3ab1481402e2de81faa013070c4ce500788be3daa079c5530aae027407950058bc20892079c10f01e5400e31785ab0ba1400607c80cc9fff0cdc1e64ffd80aa0a5c7fd4987930e0ee44d74ffb8b5e07d27fcca67037225aa7fbc5fb0b093fd60dc89c29fe7029431540f380ae03ca7f8c02f03b9132e2a985570653029403080f6864f0ca426583269fdf13fc281808a9fdb00c41ef8de301713fae11d8fe98052370a7f3c5eb04ae372a7bfc5ab1efd0ae604b82b89eff16347bf8fe09fcb17942de8fe388fa189a7f0c02f1b851dae2118de88573178413c82b90ed608927efc0550b5a37be13e82b91bde07d27eec09704e608927edc6190dbd3f6632382de9f3300e40878f989faf17943024fd5890a3f4e08a84969fa313ec2a286631d25109e2138599007e0fca7e7c5950b3a1a627e6c4f31f9714cc2ac4fc992160f944864eb98d423ae27e3c0611f213f163098fc30db6130426385591e2a11aa7e1c84910961f5c400846b097e15627e0c4fd00fe052c0c04fbf89e6056a7dec03f0b32109c1f84fbb8bd6168412e86089f73096c02180d29f6f09747d04fb5903e1ffa7d3c5450a8e38125e9cbd3041e08241098bbe97a73e9c108820517a53e9e7d38bc29a5f33ac1268c4c97f72fec11e824719b52fee67282411aa52f565fd8211040a2f525fdcd2f04062fea7d9c009002a054a7d8c2050412337a00bc01700323b12670cd4f19c209046bc4faf807a3eb62d081ec9f570bbc6614fa98be208c27d3c20b198d3e9600d8158819737247c080ca9f473a4c0ac4fa18b4207aa7cfc04102b13e7629f80b5033d3c7e2de8f1e9f3714c42ac40ed81de03b40124f99813a03327cbc047009612d27cac5770afa189a7c9c56b0c4d3e460ff86810b7a1bda7c7c0b518593e36285846a9f133a4c7c48e969f173a5c749812b1f1301240a84f878a32146c1bc4f859bba07fa731c4f91cc53e0e2f484429d1f0edc7474f818082011425a4e8f8c320fe421a8e8f0dc53c0e7ba8f030bdf3dd40d881af02d617ba7a7c0431e9d3dfe2e88f7d8fe21d527bdc6a102b53de60c781ae9eef135c27284309eeb062c0b481ac9ee70bac1954f718f7e0f7a71fc18b1c7d3dbe38c88109edb3bf43d28efe9ed711f42494f69807203327b3c43508dd06460c882de9ccb05ac7324f658d3e1afa7b1c57b0c113d8616483ab070a36527afc7ed107d33563a78720984b30947af8cd51a9a093461b4f5f847609241238c3899ab09041218c42984b309466f8c27048a3352612cf5f184a092c66b4f5f847e08f461441578012055a7aec5a503e13d6e30a8db89eb301247024e8d8a6e10d47464e7f8dc239fc2ac4429885210642744f578b6a16cc2744f558a5e12aa7a9c1cd0476077a754c241048e3552753cea71ea63aa46ce4f5385d60bbc67f4ea79a1e3a9c6db4f518ce6056e0ad85589e9f168413681f096fb03ac0d543cf8aae15541e74b6d87ba12a25b0c64713d52c0e04c827704412bc65788b7d15ea0bbc5b04af196062db417a8af096070bac1738b029e9b09847404ea785ce3692426c7a11099210677f83ad02ba0b243398ea7108d1dae3b5878682b721043fc415582b600340aa4439901210e27a5c47d09293d2634e86bc8fdf1fbc3da4f478be208ca707c5eb1c1d3d161ec852a9d730ec475c4e85831e3a127a1c59d1e8317942c24f3f8d5e0dda286c50d08991efe3df87549e7b362c2528caa9e77188430f85849e733a5c749814b1e6f167c1f8440d827a103279ac18d01da06aa788c6130d3a39f478886df01ae0e9c0d84f33880e13a2798c81708993cbe33984cd108d3cb62d183ee9e5702740654f298d5e1bda793c50b08993c9621a87ea9e4719d43264f2187f224f2736c52f09da0f747364f1f80c207fa78ec7030d463c6e33b86ee9e330b6432646dd8ce61b7278bc5a71c093c563eb87fe9e270ff42494f119cfa))) (q (q (ReplayFast.packedGroup 6 0x69218ec31d219545ee028802701f601d27e3c18f0d5e3a6c57683789f233e447e3816b03653b5e27e8ed6809b13e402645f38be608d28bcc381043e355a8bbd13916dd457e3e88e7d22bd45d60f9829ca1c3438436d5173802607ea8b8c02d033a02da850c317214145be1078fe0a2db015413e81f4a2d7016c04551699bba3cca8b3c5f3046145962a685311e49458e0948150a2bb126c24f86709ca7058c729915ca2c31a0c37b515f88e211bc2638eb0a2bb058c0d8515b8d5e1bba8acc94b142e06e44c74b6185e60bd41738c9b1a4e2d8468d515788160f7a8aac36d0c55454e12e81e882af017c03184e902fa13ec0ab515185b60b7400a857503fd453e09e838d183917d62fa8232a29b298437f8a5ca297280c3808a00a29328b43808a2ea17f28c437f8a2c91270d2444945db8bb617647504f559482184c51e43eb8cce13ec1f54f1989da3d52253c4ed094d19fe33f8f1888ab115485f4b6d89de2db203ec50100f944360c5908a8197126c0654f118df63c4279cc5451e713efe37f8fbe9d1f19cc747440d89de103273dd10d1cf52f4e37f8bd2a28f176434c51458cc60f923bfc8f70dfe23ca3a2c77f0e89450e723890aa283172c843513fa17a09c289ec59d0ce144ee34e86bea273128424f82de8dbf1b8426386dea26f245c3808914a26b287437f8a1894db44d4536870114d544d637f86fd14d144ce27d8e989da713b476943af875e2882898c43d01593d1624e8f44a25f09146aa4ed38c9e3d52253c52f094d12d62a98ed287db0fb425a4eb78b0a376475b512d870e28ea895c1b910d144a620184e8a24f0e347ce512586fe0e6c7ce82fc9e17184c785893ca14f14c4853512394260e0c51b5121870e0bf288fc61312c1447609c84aaa237003c0108150a233372406944bb9d2e12ec27c8de8a22f12345235115808e0562889c50102960132888cfb50c79443e1038ffaa21b075c0ea8372a217167c70251098372257a883c9db004944162458a549dc7057c1da8ee2a207167c2ce8e92a2030ebc50250ff92ae43f60e08908a1f706e44ae4e4b82be06923f0c3f91c9514e629c87e0a1f3015c0124229852208a287bc56f004943d62c681e2a1e70b442af81e2905b164c0f1404d87d220b47c08f97009943c63d88754a1df11e427444498a7a1afc2858448a0970ee482550ed989a2fdc07d8c80a1d71a0c1df8f28a1d31c2c3904ef99df209c2873c5f50885439619a84e8a1c715a431350e1898e24f2718c3d71c61437e38f87148fc304ec3f050dd847633fa03cc43500f11d5e0e580530ead436e06d8f269dab036c0d28ed51e4d436621a87d10fd61316262893ca1af11f409050d58a3e121285cc56921711106220852a97b315dc1eb857d07b22f62869c2570c152b865858ae105da2dc278bc04b1e2d43462f58236a19f167c1f750cd862a432e02381eea193011c0f450c782560b82862c5710afe1822861c1f703f201946ee4f638ada3d8a4d5c9ab173511460e881d504e1112e225850508a1387e2108e1ea18304ac18282de88ef11dc29550bf8b3e17a430250bd8b4207ba85dc5eb0c0942e62b98604a16f015c04350b584da182a859c33f05c542c6132860aa15f1a0c37a50ad84d2182a855c4d10a5542a62b6857b0c09429e21a8619214b3f0c37050a38142033a850c5a503dd427e6b18d55048e3372713c55307fa389a84ec21f1aa93c4e789843082b71a740ad509b8b3e3d6284cc48507fa125a84bc21f06b912ce27c84b2a12b20b40c04f278c2e3d9a283c5071e4d424e1708342a1230f5c24e84e8a11f14c472340c18182031401249db89fa05144ed508d899e13740c0413182c204c2034c16500d13bce6bd8d81094a329a438c4d31de521be4228ec906b501e624c85370f8d01de43788710049000603b800100f13b0e3708ec31ecd01f60b2807d03012db629b8b6ca02f074c80b502583a640927efc2091fbd3f1637f8fc49ecb14f47b2441389de104a828c5eb20a1274608f82c4935726ac4e84fdd847e3f72419c6731065422e0b481aa9fd708347f54c0d8aaa303272bc52f1cad3ee60508fb8a11300f40f44f0d82da3c32742c3bd1d09077e0e481de9007095c4014f8d84ae1fd2336c4f90cd91b7e3098f8d0dbd421e72387ff103e18fa713c49b1c4d35061fc846a890314ac0538480904310d44104d07831e155c35485470a55333e0c781aa88db10d42364c0d893a0f5c281867709d12f4e3508fc48fc319543f084aa97972f4c5e5820b0422333a5f8c23704e12f66312848497a730346a082031a0d10965e98bf1084a33341068bd8a10b06e44295081893a0f5c3488d238d0e13a21b7c36f0a552fc65e98bf119ca080c6915033a0661bfc8408584a10713ec25a5081917641fc2aa849d0cee0f5c28184e902c6417283fc863038221b2828c2570c1140ce45785849e9b3f5c30285e70ddd395e276855895db02947a34ae995da395c597824715d1395e11e907e95db2d0c576824116510fd6022859f07e937be22c8de8963b0d2c8284afd8012002c07b4ae581423d32545c1d703aa0dea3d9c0551bdd072e0e587b294f7395c1684a7794f62b9457e820b14ed29ee58e8a7b040a2a2a58ec20304222c72540d033150141fe11d8af4a0fb003c0694fad80863eb283dc59b008607b271cce391fe1) (ReplayFast.packedGroup 6 0x13fc21840238a6210d434e8fc48023008c008884f210a2152427c8530022007c00c8d11109d219633988b690af184c33986da90a7004442988650386215a45bc6131d610046008889d90a62262208c5cb0821222e2a190828023417445283d9093a341c79788b71ce6225445d888b0ce600448fc848d11393cbe33b8f951d3522de45b86fd1175344607a91b89187070c47748bf83e60a8c68848bd9f363c5479048758d3e153421a8f5e90e70f0c0b681b090a721cc83f88ae909f213c0e0885290e721d442d88af0047070c4364011802221cc2a0853b004522a61c58f6490f30f5445e8fd1117d0046299801090eb229445783d510ea22dc7e8857d0b02160c2bb856f10da22a473e88c110f2140c9208163112a3bfc8ea48a9915e22a42be85810b0615dc2b787f91cae230681988b290eb22bc46088a1091a2274279887510d921e60dc8878918322bc4368187071621d434f88af0afa16042c185770ade12f48b28835116640cc7b248758a661a7c28181b910f249040b1889523aa0eb47a840118a6a14bc008407782ba3cbc77f402387aa230c7e888c080230f540088023003e006403b8fd110e949161e189e69e8b1aa47a2524389f619ac25c4f458aae063c7a2522789fa489a920c67b0aae05b4848523f8a2614547ab523d8bd6372a91dca590c2e2812829d053134548e62a28e92887316242058e2c87f70fe41fd8438a44b153421a87eb244948de8508698a46b2f1c1038ccaa467184c8795231876e429a917c8490fae3c82916c6630da948ae3148d90a45311e43145227829a12e2733ce67127948963e4844c9ebf3d7c7b2522382c60f1c0d65221878642ba871c5e521c63c3a7aecf971eb945a67019168a43f19ec274521d885a125a3d2c6730d423bf43d286e286eb0dd41be430d8c8e0c3290dc15d102538763528e1d1ec5455e0159156a433347463e82891a99485e2aa902f218648562908f1a9a5b07cc6964d1b9a2234741aa8d1aa4270cdc817521182f612c4218520f9bc2346a765cecb064d3dbe0be817709d11a060fc902f0d022f9a696c2c9075234b23d3c7a71d4a0c9a209c06f0272104a2eac051081601d47b785d4a41b0d7c18082dc88af0d8c1b28456a41710842ee4e1f88b6387a904c4e9067a3e12716c0351c59481e02c8179010d41c60929070a40b00fc79b520389c61a62338c57b0ce105062528035024a190c17881408f7f164c1f087bf03bd47d68fa8b6ca4033c342948f04a3ff399427451fd8fa61f542eb8ea51dc212aa879d0f31cad3b4e2eb8ed2a3f71e0c3ed51f99c8e18643fc87d11cfa3ac67588d40895304e425451f789361f647e8804908c23cda8fac7dd0fa23c828f9c6771dcd47c60c7852aa23b14ec88e51ef8cee3baa026c14f009947b63359132a3d714a40d551e98a8a14aa76bc66b1dad425e1d888451d92425a8f3cf570bb946960b187df234a3b3a8f2c51509d1478e2cc8698a3c315a42d886710d31169627f87e4863b169418e51578b16455a8d3c18f0d5e0f041bc4c098b5e178414591a68fe737dc3b48c090ac61fca8efc5950c0947766da8d63051634f28edc4ed1d19476615586170539475e612827105f9475660688baa3a727842f58e4f0469033604f80cca3a337ac11251cf893e0b828e6c1630355472e05380f4a393378c05e4101820203f45d351c782ca01728e2c1ff02f237728e1cbb3020e30528e0c9f5131a0eac4f9416782ce058c1e24477834e11da2d9c5b31eae105c8dfc4fb07e539362ee867b1c9946f60c681aaa37716c42f290328cbf01ec04281791e650b562c28dd90cbe0b547914e25a1860cec71251b982c6333a870c7d11cfa43828dbc54107261afa8dac03b02b146ce7388f64a36337547cd486f859221bc77f5097830e0e1c84b51af9c7a14a4786516180ce07ea879d15f0ff141868b086831fca0d0a80ec6770de929ee2ae856514f6078a804c6e90c51196e2c7865a9b3729b45318a670df62992678c59907e51eee11c86088cb7129471687bb0cb533b626b833b195d32de3b6874f0f1e43ca131c263061e07aa657c1fd03fe01942744cad840240740f048d991b232b483088d0995b06dc0dc88f091b3248480488d8992f004c00580889923097483742f785ee366c65682f505ce32ba17bcc9105ee33f41788cec85ef0ba417b8cf09923324464982eb192d32b66cd8cad05de32da6cdc2f905e60bb46cd4255823200e412a442f82fe10bc04651ad8c860b3a8d5c59105f200cc0f05069805641a403a51a98b1a07828d3c1f5000608927a8c6fd1ea11b7e73e87d10c26457c0d186dea34b04548d1c18b035546860b280e70355467e48981c31189467647181c3142d205625286431029466e35184810ddd4666092813ea32f080c1068d28a32b46347898496a327464c8ca8c9905d233ca8cac2f305ce32c28c9ccff19720bb46ce5191980e102c6d6518f87fe10c2186c30d13d5463627f8496887f10fc242518b91c20acc500407d801200540ac807ca3130b6c6f0812d0301461e309915e92df14bc298853512dd41a683481dea30b430c0fc85b71501460e05282368de70f040c78ee70de6139c57681b2a1ef074487b81eea30300f42cd81eea2ff0294117517d8942126c0ac4e9f8da63a7a84ac4fd02964252865c64705b906260c4815f0756)) (q (ReplayFast.packedGroup 6 0x2ce409f8abb0356161c5938143041e041401c92410e961d546fb87f108b62c340e9805b004a030464b88d70812068c8018b3124262cda2c3c07d023e0b0a22dc5ad22d904fe0ec81e100fa02cc59c845b00ae02ec59a8587027e08140438b0d0692275a09fc03324821d44396858703b2078403e80b31672116c02b808702e204fc87c8a9b032e447459682f3124e46641838b2a827f00cc92087510e5a02cc59c81d716560494176887d027e0c4c0cc8b2c8b0f07640f0807d01662ce422d8039223a0b0c138445b8226043c0a1d11d04e102ce03e80b3022a02cc0f08239006602ec59a858d05f2078c3a9872500fa2aec0a18b270236411c54d4143816603e40f08239006602ec59a858d05f2078c3a9872500fa046454d8093201d02ce0f08239006602ec59a858d05f2078c3a58df701662ccc22d8b0d01762cd42d6820502862aec8b682c3164d050e03e803f00ae050a22dc07d007e016c0a1c423011102ce0f08239006602ec59a858d05f2078c3a987bd0ea21cb403e84a51bb638b42048445093602cc47740bb80fa078411c849b084e2ccc01b85930176116c567868f1672129447782f903c61d4c3de870f1bb638b422284090167023464b8171028602cc7b48a9a88b702ec03e817b085a023205dc07d03c2076405d845b023e09c222dc07d01be2b3c24d84271666164c01b811f085a04547448b27157644742db85b116722c3459b82f91959037e24d84a102f600ec0a940bb823601f622d8b270cb6116c59382c314fa2aec0288b3b08b62c9c01481e10472148c26e80f9023a2a6c0d580931c2a080c58685b720ee41e40fd833316622cac0d1807d0176078c2c3859324162cca05dc2ef0d1e2ce203ec09309361d2c3a987270e4a037c05d80b708ce111447e848f068a01f270aca7d0052078411c9241241a1d4a59dcb35167629f422d8b2703c209a40838a9a967729f4014845b164e084492087530e32491c03a80511576196e08b82c28ba309f415a445b94fa116c9238b350ba216c42048e888ba329f422d9247166a1024014820d24821d2c6fb8b37221e2c342db8e8888b729f4014820d24821d4c38c82a122d62aec22d8a9b021201d40298b0d1efe3f9459a8b370cb6385222dca7d041a00a492087530e3245ac55d81110ba22cd422d8b3b1ed6385659a8a7d1c2a2cda59dcf6b166e196e3188b3a88b7078411c845a8ba3083401492410ea61c648b58abb0eaa1fc43a58df70b1a400c59b865b161a014c2d681cb00ea0ab42e84f7f964e078411c8a9b1fca2cdc3178f7e88b7111422d8f1516653856014820d24821d343c3874b1bee078411c910f1c2a2c3483c8b30a21f09fc8875247893610242058b3308b2433a920c1e10472370c2c8858d16721a3c59a4f418b623d02906c7250e3202dc03881b5131147e619b89d683c30afc0f051e3869e415a856c45f2159457e0c0887883c32c9c8f181e116724476189911c83c32c9c17e8249153607841078201041a2cd458689d314f907868af81e0a3ab1294567515f85ca0be48af8ace83c3126c1fa8b3323aa16448f181e10e961d443c5882924821ad4906830106222cac8fc8acea483126c1fa8b3324820c041888b2b159e190c2528658a483126c1fa8b33241b457c56784a5142947e682b834f0745478e596824705f92cee3498b3a9e83127c24e85951e81475624d8037005e2ccc1fa8a9aa2df1794313516b80a2040c03a515f808245f288ec6d1223943e601c849d0942027487c50ab899e42aa8a8c75d0e52038288ec59d22b9439e2b4856b0c4911fe2a984d908fe14aa870c5e50c4943662ae82269bdb1784145822286e317841458ffb1bda08921b7c37106dd429e19f9150a14b244c842c8f1037e259279fc18f1e7d3cb61f78f2d23c541fe79d8f1c8cb70274088847d00c203d201ac0350cb53f1e1e08fc6a08f00b4823481585e2205278ac0371e29217e11e885e8283163c0a047a5875a1e923dfc0370f7d12a627884a8a0e309248b743e38b260f8a707c25d1c1d415e1789070a09f0cc49064fc589e24472716c58f1c593eb601e916a97b32f640084f95807a42827b8c26d1f593d7e05590e68beb02ac2fa43eb8a860faa7a8cdc50ae6372a79ec54d21b13a362778e8c9e7313f479c43e3806e0f8a797c63d1f6a395a1e7c3cf195d1ac60b18fc11e0519fe358867e9e2b164c7b881de9d63016c8054e07808e0c540f4430986120d9c09789ee99db0bb41788d0e87db150c1f648a59e7a364a338c56b0ce1007e0ea800b003e02942f748a1801608d20d7d17f045e06340d7489d89ba14aa041c50101060602446c7270e39221e0cb8e0690f3415c827485f84f217841aa82228d7b13b435e457d9b8215f46de485d87aa0f5c08a84308b0715147a2457d894a33022bbce9b09ce3af2008c8af20ba004444e8f2f11750046008889c8adf139c67640118022417445088a510ba16042c1856f0afa15dc460485d8a6210d442e88870ce6429442f8878910f217c739888690bb0e9c42f85311ef23aec42e80d709ea15643fc915f10f3184c446485f8a621864429869d1d62429c8fc83a7076e3de406b915f21e61fe443c8f9b09fe13d49208ebb10bd3ac629884c1098e34462ac8f15127922de06b915e90ab021421848538a6210d47e190e10db61fe42608558909f) (ReplayFast.packedGroup 6 0x142b0830104e208fc24d830705a61704100820f041a2c4c5908b1b14f20674213893f094a2c622e0c23f1349158611f809716d22c4457780b3040238e215bc2d3056e001411f809705ca00b42b08303060e0c045bc8af316f602cc2c890428ac308fc04b8b6916ba02cc3b6874f0abf0b94187831315de0b345b542d3800a08fc04b82e515a62b6c0598303060e1db45658add0e9e40c2166c59103c50ade002823f012e15842db82cd15a62b6c56c8279016618bc3b48785056e083c1818aca859b08fc04b82e5005a202c0ce82d3069e157c05982cd0ee22d8c3928e29157a161e19b902a8abf127c25085c085a70dfc10e82e50a4614842af87ab06f60b4c13c827720562b122b0c52306fe001410e82e50a4215842c3834f06f60b4c3d5827904ee07fc0308ac48b832da48598b848b0f08fc04b82cd16d202cc3b8872522e204248118a828ac30dfc0028ad3059f087415080af0606475a166c49f09420ccc1714005800a0d54291837f0a420874163837b0abe08fc04b82e5059e2b34166827904ee2b6c7f28ab48abf08fc04b82e5033a24ac3d582a922e20d5e3d78394859f0b9411f800506aa025c13982cd84421dbc0a0c7ad1c11001611f809705ca05041ab8005005e0b3456a8ad706262b742c881e30e961d343b4878701662b6c9098acd040209cc70d42cd800a00bc11f8097039a0b9409282cd01661db43b8874f0f1e07740f1820f0402157c2b08591059e1c34190804f0b820c4c2c345c1962641545bb45879722415459042cd800a161c017823f012e0b942d4802f047e025c107820116361a3c1668b208b0f0014017814106ae08fc04b82e50b0e2dcc18982cd1711161e00292130b0d16a605d8ff08b0f00bc11f809705ca2de41898b97059b16440f180bb81761d4a0f0c49f093a3d0a002c23f012e078416685870bc202cc3b68771012e0734172849b061e0c5c56a8b7b005a04940028b7508b23c5a002c6430f1e0f442c7870d101216a4002458782820d5c1878b7324262de2166c1e102820d5c1a7823f012e2bdc19b83c7059a09e413b8aff1e3e2ada166d07915f61b5c19b82cd205e2bfa166c5e1016618bc2d587730f62186a0f0c141047e025c0f08ae315e62b2c189802d16020d1c16682d115fd0b36016835715ee0d3c11f8097059a09cc7ee85630b0e20342e08afb11123d022e0c209078e1ba458386330b81161e016823f012e1c7c443456584122bea0f0c14106ae0d3c1878ad5068e0c3c589802d047e025c0f082d1859a02ca0f0c27316e607445bc8f4116ee08241e386e9135a18cc5bf4141847e025c0a081e105a20c3c18b8ad516262dec13990571c160882168cae315e62b2c139831304422c043b6878f20ad078611f809705ca076401782d1024a07820a0c141047e025c17281e1005a0494168856515e61db4189878f20ae2c022b2cb03156e3f940598afe85a329ec65b822683c308fc04b82e515aa2b2c189802f15ba16440f1874b0ed207840598ada828305041878ad4828308fc04b802d02820494016823f012e0b941688565044e0b3605d877084c70c3c54241e18ed21e2c11382211606159413982cd05a20c840928ab51e3e2b320a0c79101771c9444340b384f2401203ec07d15ce02cc01e80bb061e42f2059c07d15ce02ec18780b304d63aca059c07d15ce02ec1358b3500fa2b9c05d830f09b2133c6fd8431223a432459c8acf14fa01f457380bb061e37ec599840b01662c9c109849b094a272a05dc0bb00fa3dc457340bb81662c9c5968a9b049602ec03e8ae70282050e0f282fc8283126c250814102a62cb454d8acf033a02ec03e8ae709360c5c59c81431666379c211849b00fa2b9c5968acf1536067405d830316560c5c59c814316663c5c222802d01662c9c12582e514fa042405f87210e5605cc8cc4143894a258a0a0c0b3164e2cb454d824b01760b9403e8ae709ba133c0b88141159e00b40ce83031656466439687231c522aec0c0802d01662c9c03e8ae703a212742508057004a02444434141817601f418a8ae68177148c290849f094202ec1bc837b06620b7a05dc141094201f4573849b222a2a6c596849f09420b8459580bb16620d44567819d05d2252205dc49f09420b845958b2d01662c9c03e8ae70176050454d8337161a050c01e804714fa2b3c103819d05d2249a0a1c07d217a2b9a05dc0bb1536050603e8f4f15cd02ee03e8ae7017629f409fc03d217902ee057849f09420b845958b2d016601f4573813f161a02ec0a08047227e381a0a0c0b3164e2cb412580af159e067449d8927227e084c0049055166904fe596849f09420b8459580bb01662c9c103813f166a01ac03e8ae709b2133c3ad8b330862102c4d9413f80fa2b9c24d859b027e1a3c8668b33136a475459c413f80fa1d6c57340df8812379a059c07d15ce099405940bb80fa2b9c17482eb159e0c7459c40b380fa2b9c6fc8b39016601f47038ae6816701f457385230a42126c5678ddf166612940598b350b3641ec759826315360c0c5968b2b06f606740a08959071224fa059cacf00fa2b9c6ef8b33094a02cc26e84cf0302136426780b30b8a10c453e8b330816126c0b9891a816701f45738faf00fa0994573407d81662b3c06f807c816702ec59a858d00fa07840ec8523093a128426e80330166)))) (q (q (q (ReplayFast.packedGroup 6 0x1d42048cf10602002c1898aef045e478c58040df8b2a17ac57f849b0c0e1b2c3688b07160218c406f42b7805a013c124812515fe2bec131c62f1389037e25289d4805b0c3c06f8125009e001403e802d04ba2692016c4d909b608e41258ddf15aa2de45bb85a1056e2dd4016862f03da170c01e8f51150a2afc08485d481bf037c002807d1c1e0c3c290851520c5037e002807d1f76111470782b70b6e3244092804f09361b2c363826316262a1456a8b7916f60424013910f00a61d643ae87b70e32376c06f4263800a01f412e812504962692092c00500fa098c22d8263024a0804002807d05a62bcc21cc25f05f90b4e09282d30402013c57f85210a2a0dfc349868f160e2c0436a86310d6e29a21abc68f0da9098e1258239024a081c100800500fa126c13182cf15960b4c53a855f06020c4c5778b01084e16542f58af906ae205435a860684c73ebc1314125824a10e424e824b061e2c4a2b2c10b017d127621c800500fa116e12e82fc88730494002807d0a42126c28a8ae30492083c1068b1b14f2109c58c85eb0b2a10e422291df0c121a4c347825f0da910e61728ae3159a00b42c981e30ea61ef46ed868f16410496002807d024a16dc05dc1d5093e127405d4357888a17ac12f8e54824b04941a8834713ad0d461a8820f041a2a221a8ca7504262bea092c00500fa049415bc1d5093e12742f585a10b090496092800500fa126c2db82b704260c5c1878b9116ee092c0ce825d1bbe24fc2528b8a856f0494002807d056e098c125819d062e2a3412e849b1bbe24fc2528a86856f15a400281e700f9050640785cc824b001403e8125028215a42db8ad9042629cc0f3c03d039f09740f64141800a01f409281d5093e12748118a7304262b642cd85eb0b0904960ea849f093a2b2c1078ad90b6e02ee2f58ef4809f013c05d8acb024a08041068acd1d6229ca092c00500fa013c16780bb159609240928ab505ca07743a8874d0f5a1e1c15b8acd039e079c1a783971c122b52092c04f01762b2c12482cf000a01f41728aed1fe63f941a78397159a2b5410081408177013c002807d01763f9409281d515da3fcc1cb8f41032e0d44589412581760674027800500fa07545768ff31e820b3c11c834f1fca04941a8c92d05a708042b241e18d1a0c7a092c2e5024a2b8c0a0c1dd02821d42092cfe506ad02ee027812506fe092c0ce82d306a202ec55b8ab9041a16f48118a708177013c167800500fa38a4390874f03aa3d0405d81e10b7a0d5e571820f163502ee172831f01762b8c199902e86a30b4c125804f059e001403e82e506a238a439087230e9e1eb47f88ae303ce0d3c1ca435185ca2adc55c81dd03ce1d441a787ad07290b4e002807d009e0b3c0ea82d3040224b2169c24b156e38a4390870b1e822bec0f2c20908b5049602782cf000a01f409281e505a6097c57942d384720b9410081dd0e9a1e1c15b825f157d0ade13e8e1683cb0494027800500fa097c0f241e78b7a45cc31541e583aa2c4c2de81e1063e0ccc0fc4125809e001403e8125039e2b8c12482fc839f16f48b98f46824b013c167800500fa075409282010412073a092c1d5024a41cc0e7cf4115f5049617285ad024a0c0418981cf20ea2ada0e7c2b70b5a45b43ac874d0f1a41c45778b0120ae0d3c7d4412595e62afc12481dd1c6a45b2027c00500fa17c40ea861b06060c5c18781e724260b4c5ae8b7b15aa2ddc58981cf024a00b410485ad009e2afc049827d00aa45b43ac887b0e0d013e01681d50be2186c5bb849d093612840528aed1fe607941a7802520ae013c02b879104c61ef438c81090872037e03a80df16e90b4e0f3800500fa092c1a882d306ae07542f8861b15b216b41048ab501fe09f43d9825d11ba18cc7dd8adf09124022169c24b062e07542f8861b093606741ab82d304ba24e449f827d094a377c56142d3958e2e4413e82d286a3079c909800500fa0c5c1818acd06a20d5e12e8aec86a306741258351069e00b45908b111572415c71487250f210d4612e8fa883cf0c3c18b8303000a01f40ea85f10c360b94291852109b613741bb8ff303ce0d0c386824b0e1e2c5c5668b11157200b40ce835106ae38a2387c24b0a42148c1bb872b0e1e2b4c12e835106462772395cac11706170410490e908b51c3e0ce870f157a0d44191894e8e1f09ec0ce802d049638a439187250f5a1e241ca8e1706a208245b3470d96ba2dec56a8b7716e62afc3868b1283cf17c40ea849f093a16f42c281e71f511c3609283230412116c6f291ac8c37127c24e85b10b3616122e0cb7315ae38ac5604561833a0e522afc24904962bca168c5e50b3a1b1c30340bba1ea078c2c88b90800b001418080ba859f00bc0168aca856f16342c48b0081770b3c002c00515a60adc05d8b5d033a00b411f8097015e042c8b887210f721d3c569821d05ca0b442af848d088a11645b28ddb16d63a2c5b3858b03c60c5c577455f843a0a842af8b671e82074413890c48abf1d3c172855f21ea2bba2afc5e5093e12740e885a10b0a16f4588827305a7082449242d18bca0a8424f849d1192214413881e71e8216144638b670b7a082458840bb805a08fc04b80bb0abd0ade002823f012e0adc5b482d115a50ade181823f012e0adc5658aff05a300b416842b7854202bc10e82b705ca) (ReplayFast.packedGroup 6 0x354c62482451af924ae6bd8c47048a3542491c23f0496357a48dc91b1ac6092c620491b847e08f462d427b84f634fc13a8d1884f709cc13d8d649203427c48090dd1b052406754823d19d523f6269920291f707040dd891c91bb23746978247049630b246ecc5b19fe09246c148d7803a41f203cc54d00f1221e4438b43154209145944887910e2cbc1258a9c910f08fc11e8aa690fb006c00680d290f709f46894855893647a2428c20d1b1d056647d8923037625da010c5750d0a424a007c00f0042056240ac01500120562405c3dd08951fb637f8f9a8f7b08bc8bf80a903551ece2a28dfb1eba48e23d8c23b049231023d7cceb1aaa090c62647ab8bca39023d3c00b1f491e466168ceb047e337201dc03b02a11e3e9008fe503611e362ca91e68f1724cc49a86fb126d1e1e2ba8e188f0b206431d47738cee037c378476f9dfe0e2c8d9475793123fd449646ad8a36146419b86ac8e5b0fc425c472b8d5e0df2391cf9703d11c3e46c887909c6135442a4231846617d411881930a550ebe8e083af07520ed44c943af875e2642386cdc91cb91c1e8cf81c121491b9e1e08f3e8d6f029407a46ad86660df2355c58d0422370a34dc5e10516089230dc0091c0917562b490668b9b082c145846886e3025c101824306e116ce87d89948abf15542a9862888f319743264469804e1d5a206d14b13fd0f3e1a483c481e313ec274405f80be03c2092c70102490eae7c4815486270b240f042cf80123ba20f0c3a903e63b2a0c4c17b024104968d88f6481bf0f3c092855f0d561a8c35783a10626173406f818906420b74373838b059236541d483210d5e14a471d91c08313037c3738313079e0d242948a2b037238ec4c840df8b9a0c4c35186af07420f3c092855f0716037c1a48a2b031206e44c8418991260d2444a85030cee1aac35686a30d36148428c855502c613a451691490d7a28a42b085850b6a0ffc6d98a230b9626da06fc5cd0626140c33b86a30d5e0e841e781250abe0e2c35586ad0a42155419082c905ba06240b183ab03c21bac6cc82cf1a56037c50043ab8a0619dc0b182c91b3a0c8429487011c761ab435785210aaa1bac16785b283130f3c092855f07161abc355832105ba1a8c1d085cd05922d7c6ce8b5b030e1504292869b0baa06e41d58f6111b222bc4568ebf0dd61ea43d18d990e8e1fb441a818901ae11a452a848b091212145318a47149a0fdc201862d081a11e475045d58d5e1aac16e8d9d133a1c044cf404f809e2f5a2e6c3130a061a8c35783a1079e04942af838b0d561ab429485210aaa45648ce81631e1a38ec8d087df03560b7450486eb046e26c47c289f103e6344c69c811704f2346a23cc6770d36146452d84fb08f21be435f45c1827a04dc48845b3945627fc1648d9901be34aa2d4c163234224022afc6af0abe28f22b0c4fb08f1157e3578a0b079e157c35781b91475157e357855f147511e623c86670d31157e09283cf0722049438083cf0386070435186af0a5214842aa83a11326239c4848f0d2342058c71d8503144226e47c286e71a7a07cc4fa43cf879e23e42b089670abe0f3c47c894b024a1abc4ab83850d460e841a48951059236742cbc70112c9157e1e788f91296049435789570d460e8429486e70ac20d242af45618d5e1aac1a482dc8abf25447b08e3b1241116e85e91d6879f05c4189c52910f23c341a642bb8b66177209dc13b12c5049609286a312d104961e7855f02c614a409283130d461abc51f83830742157c22d86ab0d5a1a6c91082dd145e0b246cc8561074e374c15d8a028ac3157c0f083ce8abf1a8c53286a3093b06e44d044798b32165c74943cf879e1a8c48b445b879e1bac3518529122e116c71d89a088b71a8c213c1b914c90f3e0e086a314c90c4e3518a1a861f14a478682d3869221e2167cddd079d0aee06f87a6809f013c69b42839d9e060212fc479080d07862948e3a83bb0a241488d38824b1b9c0d640df852e0a2c64191831aad02ee5f6820b1af9013e1088cca805b12848e7400584be0aec016800500fa013c18781e0809f0b94092802d059e037c05d81dd0ea61c943a887ad000a01f402785c116e632541a78e08809f0b94092802d059e037c05d81dd0ea21eb4027800500fa0c4c140828315b62de4562819d05a50c4e02784db0a421bdc1898125084e0c8429184dd205606cc4c34427868e269a189c31305ca049401682cf01be02ec0ee874d0f0e013c2138b1f16360a0c72d442784f604944d443138d260aea187c49f09420db419882e28577097c1728125005a0b3c06f80bb000a01f418782e5024a00b416780df017607743a68787009e0c4c15d8ada86270b94092802d059e037c05d81dd0e9a1e1c3a887ad009e0c4c1a7856116f20aee31882ba8627001403e85eb046e024401682cf05ca049406f85a901750c3e0ee87530e4a1d443d68b7f15be06747148ac905a70e5415bc34f1929097e09280df000a0adc03e40bb805a013c57f80bb15f618bc5658125000a01f4169825f15e6067449942d381be04944d240bb805a013c56580df024a001403e80bb0b6e2b8c15b8af3033a2bfc13f8924856f097c4d240df805a0b3c092804f000a01f411c82490abe2b2c57f82b705a6037c57c42d3817616dc571849b084e29d4084910f00a61d643ae878d0e32)) (q (ReplayFast.packedGroup 6 0x151433d84fb0cc60dac2748f891476062c4ff8e25024e293459d8b7d14a9049e7e8875b0fb20b3c4e1866309f619ec2a288af228a1224093816f14aa101c34986190b762f2a1b5c39b031e1aa42ab849b0a8a13ec3ec8fd10cc60dac2598f891f160124301868902d20dec79b8e2713952d6e5b687dd1cfa3ae44ff4b39a10a2cc2388c7110c2a184c4fd471194ae186450045099eaa28da1f2cb3114ca285c4ce8a670d3a0f9452d8509149a1c4459c8a2b02da19ec7398e2713fe28ec52a8b3b898a298a388c509149a285c5328a670d3a0f9452d84fb0936291c59c8a2b02da39cc4ff8a3b07420ec43888a55096a1c14531861521c236d259cc9ff076e1b744238ea5166f486c4e145098a1206fc24688f08a13299c5318705142e299434e83e514b613ec24d8557148e06fc4788509145605b433d8e7309d227fc1d08615245236d2284ca6314ce12242848a54966b122452a450989ee19cc2844b339cfa20cc47045098c260fe42844b3192262674594816314ce285c7b68a3b13fe0edc53186151066212476d8ccf01ae2cbe4e18b2d855645d206cc61901b23b0a595cf6d11c92ca61a48a2a964f19542a08e68964304e46594b1f82da0f0c3419048963718bc6864b199aee0bb467541498292020a58bc01101d62f62588cbed01f631f2376cfc1220d032e068854301950f6670681451c610f5e2ab83d707b2004484880eb090a1bb40d84b038d3a46da127c0b5049d2b3611f835c95731db41124a4b8a7614fc52546b78d421ada545c1171ed515be26e856e94eb1abc55c46ab80521aaa23cc67508f122f61328df8895314ec254486f8b1a41c20a5c4fd02950fee0228e1e87a70f4c1fd48658aaa466a417c6ff10c9201e0be921088ef154c23b472d8b2a46ea35bc3ad10dd1ace1728b608a7313cc45e43e589e214e218dce6306360f9221ec193087a3ada342c0ff177115b63f2862687db053c1f645619c7e0a0a25ac5530d0a44a220bc47b09d10a0e0b187df05050f561eb83d914e90de61a5850305ba432c8c48de10ada0214899872c8577105c15d43739fa20f543ec86630a8a13ec24d85550cee279c78e86a30e06158434c86d50bca22141b984790b0a446c0bb84171d150dce1af8de082df126c0b7882e8297052c1f6419186e606441bc41278cc60fac09344838c322f2a23fc18f0aae11fa093c127159911fe33d847e80c7018c24186b686ef12d43598dd91d4644a21bac3e90971051e33d84fb0936051a055c58301550dae27d849b0d521514331852b1f160ddc1be837507360daa055c18f0936155c35480ab08c23f42388c619245e3f6a259c6630a8a126c2ab818f0d522c0c36a839b1be212ca221c1630fbe155c0c786a915b246842958711088502ae354818f07322a2c05541479c4a0d0a055c5570a8a063c24d86a90a561f647e8804909f60e640a38f371be2440c7518807004a02ac1828938961b0f9c25c41278d4e1f6433184fb09363e2488d81271db23a8c7ab86989607155c0c786a923ed2c0671e834c93df27bc7c54af98bf62fc22a6c54d1e492bde29181b295cf18648794ae389ae139c34c447f93d211fc2744ad981d646e256bc4e91bba4582567c1f31a912b362a38603073e1b52564c6011fed2b1e3408d3c958b08cc00581ec9587246c6c14ac197ce17e47624abd98fa3a746a645ed9dd60f0427385ec9577319c651828919352ae61e0818f06f9197e32f88d8956f00540b08f32956b19dc7758878954f04f48fa457b8aea15ea550cea11e352a760f9920f19352a6e29181aa951b1a642e28214950f13fc34c4a859c920afc651457b8af6189a31ec5cb0c7912062a484809507185c6a04a7d9e6a03bc01244c5886a14fc30a854f030e3ae435084c494f70f047bc4a798efa296a421c8a90c2e29e2237c63b1032206c3e88837108611ba53ccf3d1069131642288490f8e1f5c2624a738cee29867e78f4c94bf19cc91849dda132124a1bbc5250a4e0dda461c4850a2e149436a4781816a1132264d0971d710a7614e834914e50a763be8a73053a13248908a2902c60d3c52e82fd038623bc4fe87bd054e1e0410f834f05ca0b241cf91791a9a0b6c08b91a28f030d2c50a44c9853a29cc5258a29030e180c2648a5f0d3e27f41a58a15062627023bec1b913351c462bf802489930e2c52f429d92c60a7451c44738dfe20ca14eca4b14e206e414e8e7313350a7614e8535145227f44cd8ee514be277453083b70dba211c4258ea5100227040f98ee10ab10a7651489fd13363bb4530860305fa230c33983b72372270406b80eb03e60a8c5298619053a1e043be8edb0e223a9442488130dc61324285847294eb121400840c78186031a539c1c112211bce37991a694e324440e0896293bb297c3808a5c93973d7c1b747098d3a19cc0af83b91cf2211442388371d4a1aec7b986be8a133c1c2848708882313dc037841088ff018c26c852b08fe472a4dac55705be0b6c89c864b23e117066128271134904ee2e0813b11f126ce5058a1b0716252a4d6cc0719fe08446d949a792ba0704485498782da0d3243ec87d1f3d25de28d837a92b3364c687820d1825253e24d8f812231197e0bf865e85e32b2c57782f11601252681589d7024124fe004801301a524ee6b0828518f124e6354837a815b145c28d80ac9267) (ReplayFast.packedGroup 6 0x18346da4c9399fe360c2ca83fb0c123c3c6d685eb1b6a164c6b18901208a3faa5bac3371b511d562c6820d00521d4c3aa87190fe245ac8018c8b1ed636d221bccff1b06165421b823916e910de1fd8dad0b26125c204820d005202bc7f487bf1e2a1d2c3a9852f1cae1da438c87fb22d61f2c645844d1ed610dc6da80b315ca358a648c33d09d1320e2168b7c98cf481c044841b08564822604c0390236417a5afccff180e2dfc5c089ad040634f424984970b6e1a5c2b783fd16bd2fc667f8c5b180e009c2cf8bd916b610842c68db297b333fc12190511ac516ae38c80b7000601d20a0cd63012e2f6464581151ed636d431785ab016605043b64bd9812e00c471487210e3a1c2c3b481e5016634f47588db497731684132906c972f21bc10787530eaa1c943f88e292006322c6da81151ed50d065bf8b8100ae0d041028d3d1b8a07dc19d8ddc868317845bf8b8103be1d2c6fb87691812089469e828f1b8a40ac6d483411bb92e465458eb1191634f410287f30e96077a5c5c03123920f7a407c213101e1c5c801807522d636d40298c8b1fca34f25c4c0971fba089469e827717112da662d8d83021200c467f88dd041a077c8348753000640525adcb3116d236cc3558b5b0ea52da65988b7f170216548288d6316d202dc390874f1fd2080c69e85b70ade1a2c2144b6981f203ec2498c8b08fa278c5b44b8993c6322a5c2c09303ca01548a84b8399fe164c01881df10de078c1008db31a7a4104199868f1d4d2d9662d80311b0633fc46e8b650ea61c947148fd319152d960ef886f04022d946d948118b6220ea15cc21302120ae46b185eb0816162c801880d10221d3438c886f22f633fc645825d1b952df608f84969663025c0498b311ac52de62cf8f08909b167c2ca884c96eb18242f5890096e703f464549839306316a5b5c9e31a792da66da837186e234f25b3cc0719fe26b41018b658b2a3ad469e4b63840a36ca5b0c5b70ade2d7e34584e896b71c9408380b69677024c07d80b6967328ac4ff81f313852cc67f38c8a955711f45554b2f9386298c15589fe964f293452d83dd148d29f64788a630566270a530ca67077228aa4c1c107180d20f64a0883d12ad25d601c90b6928f08e416248d592ae25ac1d689509197255c4a083a912a121368c88db28f67447c3d9483d843e0bf23d9c983128e185c4ba47778486316a39ece4f046d1b6e4a08957076225aa230c677231a2982227c7d107d70fdc49e436b8a7a44ea09bc8d50c2a232a093cdeb0165032e50b812701b204dc22780ca826f285c24180d9019605c40938239026e055424d85451fa2198c27d8dfb00923e2c8b18af10d82167c1b54137824e032c06c813704723e841f5436b88c20daa241ca17024e032c06c8705089f04dc65c82391386076c203ce0719fd0fae2038c92854b081c66940d9819605c40938239073e0364077ce7310f1036671980cb94ce049c4898a170196293406c82a5133a06140778a5b027a3e7439c873d1cfa39d45b68a47069228ac1dc86730dc2122c241437783b60abc12840ef949a06140778a650fb204cc7ce87390e7e39f43e68b291fa20f6c05a853f1cf2142c22742a5942e270c1a48a2b0ce63db451d8ebb15b21b6c8dc40ef816a1a748db883d0eee270c0ed8251054627fa06cc8d9024e08e406580d1149a02d450b891314ce0ddc52d80d9073e0fac864914e81b3058c47880b504723aec7398ccf074e27fc51582a50ce6036452a80ef13860af40fb81f3185d0dde1bb891302c623c40658a4d115e22b45338127047213f42a287b307d6063c71d81ab212a39cc1d389ff145619cc06c8a5514fa1b7e0a287d887d708e40688a4d016a285c1cf8b3086ef049c11c80cb01a2293405a83a50e0a316a065c12714ce032c4ce8377091a291c2448a6314aa184c36f881913860abc31e437791b2032e1bb8a171226299c093816301960fac1a48a2b138619cc7b68a3b1d76333c56c86db874e27fc06b8a55054607cc30c8edf0dc10fae50b8a5b11e202c409e85470472298c15883eb0db628ec0c386b716511b6e2ab86a905822d046218e59194d0fae5318163073e3aec7398ccf074e27fc51580d70c2a20cc4248edb165d032e489816306ee285c45788ad14ce052c06587df0fb20d240a28a2b004a3db48d0818f1475032e489814b024e08e427e837702c623c406580b107d612cc1cf8c5a87d723c4058823914c60ac436582c118850dde50b891314ce29941bb899d07d6296c59388351cfa3b1c59443eb824e08e41d28a171226052c1f581f10e0a21321bbca6714ca1a7450b837714b63d2459384c109de20d45238e7d0db6121c241ca550c26298a1bbc91302c6155c0938239074a285c45788ad14ce126c27e8543167212341f5834913861c8c51581db1eda33fc51d86930d1a1a240c78377199e3a64274916913fe29546fa817b09052ce6489814b09fa058c0938239074a285c47880b107d607c40658b31880e30a2065c55701963cac8f5484d99fe101e0ed89c287cb0d244c8436b9be21822093c127036a049c4898a670692298c51589c313fe05be3398833109a3b8a093ca1705fa0f945988171133a299c59c834d024e296c3018a4d1ce628ec0b78a5506d6122c523436b826e2d6c531416f967627fa093c171069a05b42ab8a670936))) (q (q (ReplayFast.packedGroup 6 0xae42d0803d0a5e0ae405f800108be316c22c8dad0062360c22281271b6a033c6d9858b03ce358c04b80bd17161c84204870b1d6234f40f28c8b022a3d2a0f3c0bf0572073e2d081e6824f0ae42d080bf007a000422f8c5b08b236b40188d83088a049c0e78d62824f025c09380bc8573000422f88dd18b611646d68031017e360c2228b830ea61c942b2413781fe3f7a067c42d102102fe6c18c07019e04dc05f4141804e024c8bd90df017104de11c8001088a116422f8dad18b6246c0158109028236d45768c8b012602e439087b922ae04dc6d941418bd6000422f8c5b021211646d6802b08ba111415c8db31d2a050469e910f0eb21c7c05c8091045e1aa41ab41418bd63a542db8eb322e63bc411740bf819e301c05f8d82826f16c42f28e8b01ab121c31340bf8002111422c845f1b5a316c0158109017e1c8438e87250e161ee43b4878922ae36cc09b8d3d00a6081c8878db501aa358c5c482730ac607d209bc45f18b611646d681d1088a16dc7448409090e0f7c008855d0b1e2e246db8d630bd619a47db40d5821216c45558c8b01aa34f410385d081ab16c42cd89ed090e1772067cc071b0600042228cff0052083422f8c5b11ba042405f87210e9e21bc2d58fe8800300040678bb919fe0004067813718b60a844b2811f16fa124c20d81410c16035446988c90486358c7f390510b3a19b44778e570ffe207c31d860f118503560678cff000204dc62d80d50486358c7f38b7281ab050400080cf16fa108c6d6842b0836320c6d9811f092604dc62d8b3101aa2a2c5b940d58c1636d41a08485087e145c29280d50c110d067f383411ac5050600080cf16fa108c6d68c831b6610ac09b8c5b005e2cc411c82571ac62e446da8341191637443b88725204104de134811901a1033e00080cf007a16840f6843708120004067876b1b5a0fec62d81371b66162c6c1823904ba050221bc001019e00f42d081ed0002033c1fd8c5b026e36cc01e8d8304ba358c247849708ce03e408a8c8b04ee2e1469e8fad069644fa1fdc26d0236034209bc0cf000241bc1368c5b1f7a36b4018921d085a03e421b40cf99fe360c0008965019e316c46e802f026e10242168db30b1a2e5a09bc9650002033c9028b651b59000600083fb1ee2316c2d082651e1e36d460390b11f7617543048d630bce174c6d984e30812183409b80f90b9a34f40f6800903f5183678b8ec11bf504de00083fb0b42099478784e3216217542e98db51e2613545f3860d026e234a306c3fb1ee2260a271c00107f6168413290b10baa174c6d986090bd23eec6b18f7118b63c3c6da8c0716fe2e046f4848f092e464407c81170b9a121469e84d309c632bc1a38fa08ba71ad441d8eb303da377c20482e50cca011c6d68db7006a32e21fdcc0719fe00a4000827118b60fec2048bf11b5a164c5ad823904862f647b18d630b3a16547f38db71b6626b4645917b0e2a1c6c3a687f1235246ac1728ea71972174c4f583330b5a34f21fdc00104e2316c5988c0719fe00a424b8b6701f2045c645805107f636cc2c482431ac64144426892e8b1300a480c86aa87f7125c08b8c8b091e119c07c827118b62cc42ca8eb520a234f46b182890486038444680b684e3047413480d08003301c6c183fb18b6042401382710c1a10243aa8db304263eec6b18ac3012e02dc3908717101e00042c5858902e636b46db84b119711d562048c5b1b0625942e284211f7636b46b18ac3012e02dc390871d0f721da45c480b30bbe15746da83e10b62395c3ff881f0c6a234c24586268c1b301c6c183fb18b6042401382710b4237a46d684371b6646442c5880f0e4218347878db5057318bc15c460d8472097405b80971ac510de62d8d831f76358c5618097016e1c743b480b31d1636d21fdcf7104e3301c21b83fb04e116ae6d985910d1e36da1fdc40901f2360c67f820d00520fec62d88dd16d236b42108db30b1a21bc40787530e4216aa1fdcd8319fe08340148111191645ac38a871b0e9a1fc41fd8db30b1a1aac80182390c1a24021fdcd8319fe08341fd8c931b5a08e40ef4271886e03e46038d8319fe0834014875518b623741388db310de1d4c3928719016e000c0388075232205cc2cf8839197109c621b875511ba316c6038d8319fe0834014848f0f7e3f840ef85911b5a36dc86789a504e217ac33191de8f7f03e44b287530e4a1c6459d80b71916000c07588fb00e11d5607c8c071b0633fc1068b79022236b464580510eaa36cc8c88c97047241a23aac05116f236b46c18cff041a324c247823904c2119c0ef8d630e96026413b9064886f301c6c18cff041a10dc62d8109118d10de603896501a208e424b840919fe360c21b8db30eaa1aaa30ec4211bd114be11c81ec892309cc69e40cf99fe360c01c80af023648746d9820f0c3a428c0678d631202024404e8491191636d413b8f0f092e167c204852e8c3b046c90e8db3041e02bc11c82611ac612446da8f6b092e322c204842304ee0264297cdad1ea61efc78a874b0a5e395c3b487fb044a1f2c2f1844c892348746d9858d041e12442048423200636b4406874d1ea5124613c921d1b6618bc1078491240a119c6d6861d21e23d4a653c71700e5328e7da8f9a992f33fc2c68c0700a2360c10680291b5a46448b590690e3624043f890030c1b) (ReplayFast.packedGroup 6 0x99415f462d9afe18b46be41df83be2d02438c6310c6636ba0a8c0bb02a22f5a426cc1d18a6129462c45ab886e16ac11f8d1304fe35820a0c5f70bfa373c75181410b8520e632e8e1c88c3117c230427188be09c2408c8110cfe3c74385481183ba475c05e82b91812203e02b880d83c61d3221bcd1d1a9a0a2c6bf42b9857234747d88d7c817b10dc05e8d1c83bb196c0ee48038bfe2b023fbce6b1d5907760ee874d9402103478e874c8ba7174c639433d8e0223d2146c5b720ee15bc19e40dd836a03720d1c5bd03f600640048fe503a6484c6458da90bde0a340d1898c867b1a5c19e46f58dea41da09ac135157902fe05f8cdf17da08446be46f58b6e26bc03386f48cdb16f43368e608db30a6436c47f39ce608da0f3c5690ad6079c0fd47f19fde48da217c6830d0103fe07f842e8fdf1fcc708425b8142096c65a436f8a560dbc054862a8f7f070448a441d83822312104c409092d017672190a480b3016402e41e383c64862044c68b0d2e481c20e8088817702ec1048207180104c60988ece886f02f421b8cde8edb40cc4404293852630c236cc6d9140d06a60d488788ed706e44cf461d8096187478b8de909f248da3acc8710eab06ac43c475394021d3650286ff13fd1cf608f804e8e4f27fc0e188e08e370d2c43c467f8cfe2712385c9c513861bfc4e446f580ca393233fc9c30e02271a336c5bd205e07ec0098e5f0c5519a633b8564867b0cf456b460d892e17648ca45d18cfe0d32143c2870ba1174e643820518dd0a4e614820518a90a1e1498c73050e31e2149c293051a344a2e8cc851a660a246ad45cf9b5e357c1488c868b57315c618828b1871165e281834c845b33ec637829919e9005e3fb81f703f208b48ad8569002d15762d6858d0b9e3df47f0404f8aba013a2b2c6ef22b6459a2aec55d040a082c5e3456397c2300c1488bb48abb33e460082031a6d03c624d80f089a715742698d39050e35822aecd5b1b4e0a2c69944e3a42a155485786f509aa430a269c295051e344a0eec1dd1a72344c1488c7283bb134c0ee828b1911134e6b0829718f110f68178d1c886f080c5f6442f9622310a215c96712ca0fee37f896a87c7259c2cb896887a30c0c32643418026002c04542bd9ebe272c39e42a9928224b415488d085730ae4100820919f10ae6665820f1a6d095653e914b04aa0aac15688da84ab271415488f2844b15d48f0420d8aae47fa0f3c0130465078e0f18c7904e631ca0f1c27710f5077e0028aa4839b34ec69a84a5193d03fe0e68ba901fe2ed20e6c1030212305a044c089011a140c8e341c992ca25a437e896a82a3084c1038d368283134c34c4135927609e413b8c88824f357c13c8dae824734747d88d7d16822d0c09340d580b600e408d8c66817f02fc5e3821319f102fe107820d180102f691a820d04022f5a003c40907e1000600084590002111405f8007017a09945dc8c070b42179430380d51b663dc462d8b311b5a46442c581071fd903562d885d2817b001c0008cff017a01ac6038eb11a7a08146d9842d1d1501ae2f2806b135a2d9c2d880d4817b33fc00380bf000211145bf8b8108b2117c22e8dad18b602e46b18243068233540ef40b98bca095c3fa82310d521abc8738606803710242ee4007803636cc05f80071772099400084451ee2377c62d8dad23222cc42c58fed01f20af200dc0bf000e16841328db50002111475981ed1bbe011c6d68cb907a2006c6b181cd0bc202e469e85af117a0c0c6db8d9d0b1e0ae205cc007017e09942d081ed00123acc1a3905480ab329c390401b800e02fc13285a103da002c0008e0f045e151c35488bd0da9001e67f8007000202f400d8cff03ce02fc7f38c8b15ca316c4e88db30002111460389ad01f6050422c91908037001c67f8001017a000405f8cff03ce001c00d8d3d1b6a11147f38c8b00aa0a5c0918c5b166200bc07e80b90e421c7438587271ffa03841018467180e047c21684948247117c000401b8b2a3ad42438011003602f66b1824308be316a00dc5b703a616542f588031d2a405c83b8e6b0cfd001e67f8001088a001c6d9858d0036358c05e8d3d040a117c62d834119aa3f8205ecdb50bc202fc000844508be316c59883410e3a1da46e8822519160a3c5ba902a803733fc0038db30b1a079c6da80bf00023f9c645801b1a7a08147fe87590e9a077c7f08dad08c6316a00dccff1b661634000844516fe2e045728e8118b6004c005801b012200bc05e87210e9e370c87a89ad05ca07ec0fb85bf06660cec56b919302fe0542003ccff03ce36d405f8001088a001c6b185e1134a048c69e91dd0406301c09a8c5b166247441a0413582320b12091c5951b6a000422289e31d6a322c2048dd10eda1dc43dc87250682316c2318dad006e164c1ef4007817e33fc00084451fce322c1fd89d31a7a015412a8c5b166200bc05e8721000e11646d640078f721d3c0e483d10b260f8c00381e30946048c09a82e5236a32e21fdc00119fe079c05f85eb1d2a151c0ea85951702301c4d2820316ce34f424388030b6e004421e8e8083cf36d405f8001088a08e4134825718b6358c59885e106821c8438e874f0ed208946e891dd1916278c6d986ab03ce301a1a0c02f1c5d0ae66ed86430fdd079e08982c2824f10bc2168c09011a1a2c8e340bf817e)) (q (ReplayFast.packedGroup 6 0x49c6a68d79051e35fa093c213024d048e12e923c807b17947284017807a0b0c00b40ff84d20b12044c33b1921017e1a480ba807b022400c8017007a407415f874d019e095c132805f0cfe0cdc83c89d70b9e08442b1403d802e02241ea80191b361c2c15f874d04ae099430185f9007a173c02f8211023e158a01ed077066600f202fccfb18de0a4466b4017811200643a6813500be138c3348337002d033e2178be680bf02243a68135013a17ac1ea801903a6366c385805f0b6e165483b90251db20ccc23c40bb80b6140c8e2409d8bd609742d08ac480bf073405f89d7066e08b402f8c7d041e321a01ec1d30b6e165401e8608811300642de85e50c4a40bc3419213061e1bc202fc05f1afe1b646bc405f850a0a046d3403d9d4639ac2694019813a0064161805e80330274161803d013a006423080891d16179401e85b1013a0cf47f1842d01fd0276067805f007a19fc15f82650e79017e00c803d0cee19fc15c80bb1c1e095402b81e3081900f601e8f71011209c40ee805f0572401c0a8405f83ba006401e827113ce19dc3518555011217942d88e8b0c4e0ff4091809d00bd048e5728f7102a2078c05e918b0245077601e82711ee2033c15c811102a32b940f189a8819f04dc044403d807a0b0c01e8117007a0afc1328089023e04dc027887f007a006415f8265023e022409b804f0bfe180c2f280cf0c42123c0a884ff231e193c33183db125a292c4e089bd138626fc25384351d0d033e01e82bf04ca047c0448137009e17fc30182390bca189c067848b09ae140c27d81dd206616043fb851b0ea904de2f2842a807b00f400c8089026e3dac0448019026e19dc01e81ef231a3f3a0f7c089003204dc01e8f0f08a207bc00c867701121794249918d0c42033c34c866506ad07be0448019026e3c3c01e921d01fe23840f1825d017a236a01ec0190112179433b8137007a11f408a8627091e15a42d884ff052602ec289918f0cc617047028ff31dd62bf209bc6a30aaa17942a386030daa19947d08230807b022400c8677007a3c3c2d08fcf23ae140c292403d811200642d589e70cee1a8c2aa85e5047217fc2288137007a189c24781510d9e199428982bd06ae170201ec089003216ac11c81370bfe114431084750916048401e92051fa211442ff82390032279c35185550112179412e836f0572077436780cf206619f4281834122a900f600c86a3011217948eb81e3007a28040f79033060611e209bcb13157e2d045528b770c6604da2d5d02d1d150cf6479833d11e1017e02f868f0d2e479436a455d836221e2118d1d70a8e180c17e8249046114967d486f310f1145e2aa86eb06dd144e27f861d1f2a463a215c5b10c4e122c74542938cee2a1a0f6c12d05b506a6530899c80bb06a402e41dd939e27544e690cf07ba077200cc019052602246cd870b03da144c05d80570855144e2f285b108fa188a0f6c70b0f560ae200cc70b00320a4c15c80bb0b4200f40f6825d03c61d4a269ced90c9a37320a8c011091e3a8c5434019803202242f285b11d16122c31140cf82a21a6432e876d1cd5006614980890bca366c38580cf057202ec0e885a1007a0d5c0f686030cca0d2c8c68699010e006475140cf886e0a4c04484d31ee2033c07f44d3811217942d886231d16121c3858293243a02f2149c4d305260b0c089870b057e0994027429389a621ec289870b058a10dc13482650525134e3d580888527174c07e829286af0ae405d803d03dd07766298d3519ee15746d541418dfa22d2044c141242a155404481dd04ba3eec707826d8a8e073a0eec1410112077464a86af1e3507761ea826d028202242f581d503ba19fc15c80bd0cee3c6c2ed915b01be08dc1a5834083bb3c740a041cf8bd607743fa414186ae0504044870b0572073c05d41419b36134c044825706ae20e40a085138e7a1c2a0a0c1d51fce0f547dd88bd0281134e0448257058910de3bf88f086af02241ab84371c1e151c707825d0b2a17ac7db81ed1de2228221bc3571f7602221abc51309a6366c21b86030b2a10b424781150bba16d424285170a4a0d5a289c4d31b3610dc301921c886f134c2ca808905fa10dc2ec870b0a262c5457282490b56140c0bc8f568b570d04740451393a2134a124caf31682092455244d384da02f438544379b3617ac0ea8609107223046e7426d8112095c15f41dd8d5208c20e6c8710c59054633a876d1d45022640881dd039a05444068d9b101e09b408a808884db19dc12ac03d0fe1022690a8555007a02220d4c1c5214905460e681dd102216844068d9b02a2485433b8f1b1e9a09541368d9b0aaa1a5c06f834b091a17740d48f5684ab07340ee825484db02ec33f42558e9a095421b41cd83ba20440e6826d101a203c215c03d0b4207440f690bd1fde17e41a59237216e022c42e8ea284db073478e81dd01761c2a0a8c4d30e9902ee05d81511a3907360ee880d0a26045478e870b0b56180c408826d03ba1684866868f0fb23c5c0e6914d14b50736779884d039a081c5de81970855144e0ee880d1022144c01e9181069642da289c5ab0bf2180c40885a1219a1a3c34587d91e2e18342ba849f0d4a177423c86d50606144c2148335069a058c46c460d83a22204306903291030744459860d0b0916ae17e81dd10223dc42d5874c90f7) (ReplayFast.packedGroup 6 0x2994015807114ce0d2c038896500e2298c0158d9b050228ec1cb82fd05720d1c51542b9960620d473e883313fd0a06038802b1b36244c53189ff1d72211c7528347166e28aa038c07112d20d2c81a40b98fbe2c5c767407590f239cc87f4071868e0d2c01580711b3621e403a834b01721efc4b340b98a660dfc05c913b106a39f44a8827f88e6250205cc34b0172070448340b98d3a14cc05c82fd1606070c41a883f1cfa200442b8e470382243c160890a81730e5c87e407594d60a0415c40718056366c03a827f00e101d61bf80b90d3e0d3c299807511aa254436e8673108a212c7df8837100225747b2895f0636037672b896280eb03740e0807481bb1a7c29986731dfe0eb40e0876f10963efc4008fcb09da0a741a580dc817325ac0e080b8857314cc1bf896b123229041cb82fd038623dc8dc8ad9140a035c52c80fb054e11ba140c1c112d509fe0e0896680570d2c0154243a25621da10cc4ed203500ae43c806b10f200ac4e189130cee09fc51d83970d5e47bc1e0818f1d360bf44b28a630df2183c1578219148e2ce415f8f91057a04cc09c82d10bca181c1218a5a8433270c03785cb0c6e20743b08b39043109fe1a7802b14ca0e8c852827f09fe259453189130cee27fc59c8b2f0502296c09c82b9242e099c15ec31119350ae688286f913fe09f42468a4c8503061c2a0869f063629342458a5504fa185c37c8f3d057a206477d427f92ca244c523827794c6270c2e5806f09ee28ac0ae89ff16722cbc1d482190ebe1d943cb87370f8a0cbc0ba84c7026604e42078a5b07b6490a015c02b226e09fc015c879057209dc48483970cee3a6c1e0802a84ef09dc29984f5057219dc14083971d360bf430781c112ce24b41628558861f03ac4b042c5855e1ffc40f863a85730ae448a82b911f2245c299837f058a244427685590d3e14cc3fd88370d7d0c0647f890b0b96240c1558288858b061c48b869f0a660dfc77791ed121a1afc0928835097a13cc2a6890b121e070c160c48b11890ae615c8276857b19ac27d8698857307044b3892d06fe2544299902703e60aac15c895d09ea04944af81c5091a234215cc06f1c8e172c10c876710090ad6246895c851f185c79742898a66421a142c06f12b90a060e0895684ff07041f1427d830e1a7c2a0884284ef07044b4426d80ba107446842639f521ef4273856484bb13e41ba42558a7a21d2121c4f9161908c650c8a49154e295a0eec3dd0a6e0772116c53f016a3bdc7ce42138df60daa103ca6f000a29fa0face73068e0e820f7c1330fb204ea0f3c685175907961028bdc83c70f7409c84a91bae3e720eec3f9104107363d9896683970f341be41a38b9624b203bc54f00ed0546208892c826f242477f8906826b172c3e18410824f049c08091c2824f0434082810b1741048e1d983b1131903ee388923a81e739c489d40ef92120eb448340bb8176403451840bba09602ea070caed1ef10376486831b1215033e35084c8817740444c840b98696246203ac34b120d01c61a58914805700ac7bc406b963e05b41e1878e80572bb41808a7480332edc5d88205175d000600c865b002e301c00c8c8b17022dfc0358db3005636d40388d3d01f6358c1488017003200041388c5b032e32e403a82fd0486101a03ac019002e09944d689a88057005c0358db300322e045bf802b1a7a03ec0d18d6280d7005c6038019191601d40358db504e2316c15f8595002e2e045bf825704ca358c37a837119fd01ae00c8017180e04dc16288db04ca01ac5af4075802e03ca015c017191600640008b8116fe09c462d8b3101c20a246b18f8d04ae02e417e82c108ba02d482890e3149a167c873848b037246442f689948033005c6038d83021a005c6c18c07003200ac69e8fe51b6a01d46d9821304c501d600b801916d600ae00c80171b06301c0008207138a270c0158db30c5e36d423e8629037226a44c4827323de32546b1402b802e301c6c182070032005c6c180bb1b6a09fc4d44019802e360c6038c8b003200ac6d98213138a18bc6da866d1ac609dc4d4402b8b2a00642db85dd09fe005c5bf8b8108322d8200cc017180e322c0288d831a7a081c13e89c5003236cc0f2862f0b5a1d746da80ef0e3208e4067845f1ee23c3c67f859f0052464403a4019802e301c6c18d3d040e322c00c802b1d1502ee2f285b11fc5006600b8d83191636d41428595180e040c0288b8116fe34f47fe85af0eba03bc38c8729047202ec00c85eb1d2a09b43044019802e358c00c809908be037207dc5eb04ae079c828826d0c0d03ce07d827118b501c6105807081c3005c60380fb0416014c0e584690eba10248c8872908b203760708467091d01c600b800104e2316c01380fb16620a5c0298ffb0eba1c6439480dd00e103be70981f4819f08e46038c5b11ba45ec6ef91908057102413e8103040e005c21080bb1b5a1c4c38a8719005637dc3db878922da0ad42ad823907be111474840bb881210848b5802b1b59006613e8d6312361fba00bc0170cb6006400b80cf01e640ac05d834923ae03bc64a40f39b8a16fc03089af04a902ee08789750692043c4ba81d321f203cc05d40cf819e006400b8fe51b36161c27140cf8032005c7f280cf00c226bc09180bf0e15048e00c80171fca033c03089af0246161c385874d17c6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xea40f98b131a6634dc37485cb1a72283c30b87e514250c061c583830696286a03dc001010a01ec2b885791162226c43f85dd0b9636ca03dc08500f601fc0b187df0aae140c0bd8349069605d476790f705b622448408ea685bb066c63142d78aae40ac54d90c284ab0c743ad80471f4505d60b18557031638fc0d582dd01d615d43248174836706640cd8c20824b19e44ec407584da0136026807501be049437c8b00824b01341a68e73038201d492283c302da09540268557122e0504484869f0d7a244427d812501d606cc4ef81470a3627ba092c55702da01d43418255248a245c34f86bd122203c40c3804d01be2454782890f024a24341e1816d036212346fa4255809a0b5a092c255097a049216bc1c112090af617e826304bb0e3403b416b849e01dc4d98391026f0e0c51f40758382245418f8919009a241429a89030c2a01d418d89071eda20cc48488451092212c0c788370fae20042ac8e4709d6242c0b589170a8a4514331890d1f1204dc845416b872239a4109864f1f9101d60b5807502da240c48a831f123214d475c867b109620042ac8e4709da242c48891451c4e2434262890e82d705ac1a7807482d70134482891707221c1448a89191206185418f85351212093c75c8db5109618a4400848b2285053e1db8f5a809b0134136414192120e2c48b404d83820132067c2930916221431340c1828222e2055c6ff14a1013602680cf063e00ac03b86f923de24241c58917057a24442fc85ff0cca0cbc48a8603121a3c744318861033606640558575045e0b5c31380eb091606ac48583ef02d60f740608305183d02ae78e886310c21be483f872d121e0a4c746890a809b0704026814f04d90136026834701563bb418d414f922e013429a89030602245427d866b068e241c4318861068224641e085771ef23c0c30780eb029e0fb4487825d121a14e448543418cd619cc34e83b71f7e242c7e4802306b50c0648884ed009a0d1c0c785570a6a0c6c2ac83c10d5e15dc75e87f91ef2183c26e87d101ae03ac240890f08e20fe41a0413781ae03ac7b3890e809b07041a383010cca14d44308863122a04dc0e185591c8e231425f84c109da242c48885451f92013478183a7057a2464785835b8916243a09bc9150ff21ffc73e881f026e246478e89030c1e18ec15588fe8577166415d430183820c021abc617146d0c0648a826d1206245c484838b06022434092827d09e6243c245890a868312344854301891a0c0219ecb1710b50cbe28d8eaa81c30f04070431f922a1bfc48c431b8a6a24544818907123224443398615076e13b473f40f381e611ca188c6ff14810a661c98298819f070418880cf1d0a14d448a8903120e02ac7768911123213b437f83b70ce6087e30a8e7e819f087c188802b0382033a15ec6a30e060af2067c2bf05fa245447f8903120e242406782af03e60e1c21e8f1c843f0bf410f83c30382033e0678908843f0afc01581c105fa24544818909054e087a14cc387147d087e1c3821f1a9a0a647d48d7e8623070417e8535122a23fc89b81c3055e23148a0890b091a182a14cc29922fe353214ccd79053231f2070c57701c2469a168c6ff2465017607c805c81b300ac06c42cb804e2cea162c02b1da10b06270856e857b00ac76042b980560c7a13bc02b0749098e015839e849f00ac1d0422f8d4a11e210dc16d08fd078e7a2844282eb128455b4167845e3092077c7010c7502a676e8b2c802f005c6c140778df2005a015c02b01de2592015c34b005501ae27381670de100ae01580ef14c6244c1cc8a3b030e0e7417e837f13fe0a9c10f806b00ee293429f80b5049e1de43a0819f026604e44158a5a80ef01ac015839901de01dc43c8913073a02a418d8a5b02720bf451d89ff043e298c1538a8480d701dc43c806b01de291c489802b073203bc13b8a3a80ef0d2c0778a6314ce0d1c51590a501de244c03b826314b501de077802b073228ec1ce82fd0d42061c1bf84990a7604e403b8a4d03c63e74523873901371534882407786fe00ac1ce82fd073203bc51d83ad0ce614ec09c807702ea1be433286a1115a22bc04d8a4709fe121c52a86130dc6212440f85fd0bee3a8c78041758d42061c31886e3108a1cec7648acd033d026e222837f005603bc1cc8a3b027213c429d849902ba19cc1d686a10a9e061c4558ecd13860b2c03785cb02ea1cc439987350f461fac3f485d70ec60d742f1809b07a63f142c8821a80ef04e4278853b09320eb4350854f030e22ac77f8077108a1cec76485d70f8e3e741ae835b1f8a12a42f1809b149a0b2c2c783d3222d098e015839d0732098a140c6ff1345033e067891881bb25748a280dc84c739243ec41af940228144fe923313f503be1a580ee81531a8c2ab89e104c61ef411780a90d9a2272077c02b01de21e41a381af038225ac1cc839d0e06098c41e895112820bf434082bf117e24b20d7c02b073a0e6448c870304c600ac1cc8909073a0bf4481821f0e06241c48182fd0d020afc45f88fe81df00ac1cc839d10f20d1c36b83c7035e09b458b80ef038221a436d8941107a2544781800903ee0a0449640ef80560e641ce86d7078e06bc58b82fd01de240c4308909120e087c781800903ee23fc140c1f31a29033e48a890311f21bfc06740718f5e1ec43c8402b80e2) (ReplayFast.packedGroup 6 0x228c44d88b11c8e46e407d88b70ff1004606782310a8a02e4354807509fa126c7e887d9002201240a281e311d223cc10d81d68023033c03a814b0462004405c818f0fb20d240a285a9035e23a20ebc1d711c908c636b807502c614d403d88a3113622c445a8e471e221fe2067c6d7019d02e60e1800f112e1b5c03a80cf094602e2087c075001e0d2c03d80cf0dfe28f456c8011021e04cc75d83a72372035c1a4818f043e08c414e8a2914a629144fe89c11d1e11b433986190f3607cc28787d30fb60c9c39d8783058e449414f821d127108c603a8ad90dfe1c441188a4e843f2b641a491b92056180c0f0c2fd0e2218a45008a2d0e160afc0f982a31a49033e03a853503c2033c56c88e111de13b473988e50ce60edc10f88f284332b644748e73035f23940eb88f2819f078406788ed11de01d429a834911ca19cc14788f2819f06bc0f08075069246e475d80d7074e033c10c82d1091a28b45008a5f149d086651389bf13f6295c38880a9815220ca0d7c1e100ea0d248dc8ebb01ae0e9c06782190a6a06bc5738a270ce61c4473f410f8a06058c8dc8ebb0ac20a0c0c0835f06da0034089810f08b5078603a81e1001e14d44738a3914160d2409e8a210602122c2448a331cda28d2180ca37060228cc2468a3514be27d2180ce470ff21f4473e882f147903b60768cce851f13b4168861301ae39fc1d38f7883af14d47238b330ff1033e73980ce82eb290456c88f6819f27f4514829d14be294a05cc33d11ce28e41a483c70d6101ee0e18075001e29b438281e100f614d419e80b911ea23dc47188f311c20e4473980f311c902e60c7870514da01d42818163069246e475d8ad923420b5c06b83a70c5202e40678a6b140a272407d8ace819f01d40b187df14da1c4433986e110921f5c06784bf09da11c48d286ed14a5033e339871114da14d473f40b994da14d45168a2f1462289c07d8023063e0c0203dc24f147e239c505839100f5003e05c81d303ae05d41a780750692224c1a5816b111e0b240678373114e003c444813d193a07cc43f40cf817205d445c86ff116102e605c8175069e07840b580cf0df2037c71e8372817301d4067849b02ea0a241a78a6d0cde1f6489a814506920e0c16d8077045e070c1a480b8819f070c0ba86f90626078406f8e3d051e0d3c0b58289030e14d43b98f1d074e1a0430783590916033c03b8603070626c450c8a15141228444f88a1303e60aac24c843506821f240cd844c86b30d3c47788f311c6239447088db05860aac09e82c91539033e0ba834f03c205ac37c828f0626037c067828886831e5c3bd832705360b241ac8a110a9a284a067cf1d0da217e4067431380ea0a3c2808175069e07840b5828902c6155c21b83491c1a122c9118de10022148c1178340851f0a3c18981750df20a3c0f080df1c7a0d3c0b5828900ea23bc47988e911ca140c3b986771e3a2384301921311d63cb446d82c307ba0aac0f98d20862705d40f0834f02d60a2403a825f82c6155c2818677181a3c7412f84e90a46180c0d580eb091d0a3e0f08175051e01dc1c19134851f05d41a781e102d601d41a4922303160b6c1178523051202e621b870b0a06099c13581630aae0cf416b80b91b9a3d5c2124289869e098c890807682eb05d414481e1051e01d40b1850303860c4c8ce431b8d261092189c8db0706239447981870e4e0b5c16182ab062607cc694869f0e0623d2144c17503c20a24147c34900e90a260e1919d165623da0f0c34b00e905d60ba81e100ea0d3c29a85030cee0d2c92287031e3a0dcc90b8289070601ec131828f1126222443f88a7001e07cc09e8ca0851f14d403a85030cee0d2c92281630e063c741b992170512183c606834f0aae0c6c70681331bc20d6c164828f14590d6e1179177068304946e6428f8cee26dc4f98a29055613b41a081ab01d6289c14785590b8a1fec76982928683155c29184e90fca0fdc513848d1a22289218dc60f00ea058c2ab853504be13a48bb82c9060228b212fc1630b7637d40d5818b0506205412f4301936e27cc51182ab04a90a2630781630aae282450c89f1136228540f982ab164613a42dd8255141e383404287e517ba284c313828f0ad608448668cd284ab391c2e5911083c301d40f088b911263db414441e182ea01d40b187df069e155c29a850306960d240f083012446146c2918527031626d4767828304aa0c6c7b682c913920d045ff8cf30406389469843418d121a4c27481fd17aa33bc664820b17890c6e29a8075069228c4516831b1446122c5138bd3086a0c7e2468a24863728c429a8e470ff239f475c89f28603282450c8a1d1dfe19cc1d686a110963efc4008a0f0602122c509430197a610d472b8a11228a28520f0c89511763db4448417580ea0d3c0b1824f060201ec281834905ae07845018a2f138e0d2c0f98a1b059234ac6f082db1c1a05d20f0c075030e1a7c0f0887f1126222418982898696223a0f0c69f00ea058c38283490a060b5c33b83d7069e093c0c3853506961a4c18d86bd063e0e9c14482c91d7e1ea43d18801106a0d040f08e47115226ec24689bc868314d472388a913ee12344fc428980ea058c3ef8557145a26dc4f98a2905563f0407883d91446172c144431f869e3dd435882db145227f469689c08637282450c89b113e2)) (q (ReplayFast.packedGroup 6 0x16a657c82fc8b3308e4391428f851e0bf2144c23905110af611c82bc88d311a417e41cf8472073a2c3c239129d114622882fc889f113c17e458584723a022c1c2392231160611c887c8af308e446b456f847224fa2b5c2390fe9159611c85d48ac708e438645618472474a2adc2391c0d156611c90e28a9f08e472a454184723c3a29cc23920d914de77c82fc8a4b08e4759451384723f1a287c2390be513f611c85f489f308e486441e9847207a2278c239218913ae11c89d089cf08e483d44e384724222269c2391f4113262fd82fc898b17e417e426b84d60bf2132c26505f907c611c81f084cf099c17e426f84de0bf21cdc39b05f909a613482fc84c3098417e425984b20bf2129c25305f9095e12b82fc83d708e40f542bf84720afa260c2390c15034e11c80d2846b08e411a4233847208ca25ec60105f912ee2ff82fc895308e43034277847209da131c23904c5031606282fc845708ac17e44a78d4a1b0c14743ed87da0bf2064c0c905f90f5e2bd83d6890701dc6b1428f8bfe0a3a240ca6312ce06e423fc967133e11e60078a62848346f4012423b80fa090411e823b15e509065a0824115d511be237824b047a2e92238cc0717d209145d6446f974e09145ef4375919a0b24467428f86ea0a3a236c3750ac111a61ba84d288c30dd4550445b86ea1bb2141c375050511461ba8ac8889f0dd440140c786ea031a221c3751d4510f61ba907e886f0dd473242d586ea0b52217c3750bb510ae1ba8eb6884f0dd4710441d86ea3c0a20cc3750bdd104e1ba8f3a881f0dd476c440d86ea39aa203c3751d890fb61ba8dcc87d70dd42c2402586ea00921d9c3b31ac631041268cdc82630dd40bd813087c71b2c38243df83720df6172837c871f0e3c4b443d9884e2682091c1232202268a136c26d21490f5e7ba8e7305be29d21eacb490f822b421e9cc6518c2129461043bb9ade32942528d6887670ecc1208776876733fc1228c2c87630dd40928e6a848722b412183a5801e21a2121c24311590e8e6768fab19310e8630182fc873f0dd42f285b91db2161432286d4873b15a47c94399942e003c8ac4397858e24e21c0c3810d6d0df61c680ca86f3328c077437386e62b0a1bac8af10da003c82e4373923644bc626437184c237fa1b7d02913e90db6351870324590c6e18d81d682b714cc0ad436b9822080c6a2435d942e0e0c51d42979ce60b82148c38d0702255a145c28b198a0a44634428b852e0a2c635435b96162e541088a9086b3003c0654357928225ac1dd89208683362465484a51b190cf61228d4e865b1a74429431f89ea3f2a189c2ab0c790c062e5841285a3061472542a5926a26144c089550152251207bc12108f603da0f3c61507623612084c0d70151040e87681e70206042460d42a3973a2e342528ade824b13fc092429fa1d63f944f440a9876e1854054429d9e4e47ec8ec40d986fe0362147c5f91b9a3a8c8a3425f83ee40ac03281ab05ae1a44197423192fa256c1c2894c843f087c5218383143d087e1c8838b1419086e040812109162bf20f0c3150975075e0f081d7232e0a9210cc937123a24d449389290f161c22106c1f920ee430c2b4867922ba1a620f1cd871816042462e41e183ae2f3c1008bdc83af2fdc8cb8cea835f0d4456841758c9243020a7c6b3198d052e0fc81f70aea005416f414580ee032a087c3910905033e4eb9184818307cc19640b98a7a1aea03dc97f12a6250c0a7897a80eb180c03b838d05f9004615982ad1351003e0e18011001e01d405c80c1031e01ec7e887d90b063bb40248145117216a447b407b80ea003c00880b90182058c03d40c18936140c0b188971132239c52087df1f821ac41a4834b0cee0b5c1bc820d14420dcc0b58a0b137227d42b08a3f049e0e440f981451a7a00943748405147a0d5c69c40b980ea140c0088163001e02e40608eed11ee05d48dc8e7305ae28c450289c903e62814535862901f60aac08b8d24818302e403a85030022058c00785570a6a225c51c88e714820d241a587030cee279c78e92171442282c4dc83a70c1e27d409e81f3147a03040428e0d0916462451b80cf091a28d4087864f0d1e201c8fe83ea821f08bc78e870301db1cb414940cf9646395c24684e90ff2113c51a40c1801e004452089f500ea26e444b834b147a0aac78e860f141614d4519825504be0af205cc07502c6003c05c807b9d7a004445c807a8173140c0b18a3f1472093c1a4834b05ae28840b58a0b137227d432a839103e634ec3468d3c8023003c00886ff0172030437c84b3147903060e18075001e1b5c00886ff017228f406080cf0a6a1dfc52e8ebb237239cc56c834b1c1a0e9c06b90bf0ea6295c388913502661c2c8158f670ce607cc0f0879b064e47f41cd82eb00ed033e05c80110dfe1b5c03a877f043e293a060c0110dfe1b5c3bf88b1021d02e600886d7018201ea008c1c3019e01d40088501017206bc0eb85452226052c22285450d521b5c19e849b02c61f640a281e310b2086c4728a5f01da23b20ebc01101721b5c03a807b116a21644588ad911461234011889e835f033c03a801101721b5c444807b0a8a444c2c186df1112063c2d488e082971514889849b0fb245140a281e311d5033e0e180ce81a308e40684011838602e403a821901721b5c03a85350022) (ReplayFast.packedGroup 6 0x2ce66e8c2d179e025c01380b70e3a1da405982211a1a09cc78f8cd281cb0bbc6b78c6512b2025c01780b70e421c743a7876921b23f82026c21f005601348bb407b843e078c127848101b2079c154807b15b2148429181ca81b300ac1bf80d906b214d40dc903b1342268c079899080f7087c0f183d7049e00ac12181e705522b6409090d7079a122407480e500f63e1422d896f03ae08620f1cceb1b260bbc6bb402d83de05f40bd8177004209ac13782670056090c10f837f0736378401683d7041a0f1c17081b106b2232c0f381e31b3e03ac1ba420d898a12ec227840709d216ec234403d898a12ec221803d0d3107be015834c83cf120431487b31a1a368c1778dc0825f157c4d540cf83ae083428e80ce805b087c015802d025d0706267911d0d3104be5b7804d960e0bbc5ce403d9eae11a2010c6f904d6099c015824303820894368839b0976131414984810ea60aac22180210a060d2434c83c70f5641dc026803d0bba04bc7ab8b51168a0a54587412f82c605e41d78bee807b090c26284bb0886140c34c8349051e10b48c4822e804300ac12181c1044a131425d86f90526110c3a9848105560e841cd86d104ce0d3401083ed08d2189424f8331066a00f434c85dd0852013681c8b46807b01348c64021805607041a68243044a131425d86f90526110c3a9848105560e841cd86d30d8a1b4421c8267043e15d41858497091e0c7c26784d709f6055401083cb066e11dc0f78aba8043154c3a9802b009a00f423a8021068604bc74f404d90f2013451d81e714cd0c7e2ba802b069a090c22186990f56409418f841d096a1284010431f88060f2c19c80eb21aa12d2185c4ff051d0a4e26284bb07421b14368802b0486101c378830b069a0cc41178469087a2214149430b8d8a090c25d84c5080e113c1cd86d100d6140c34c85b11c023d042b642258df200ac1218d9b049e155433b80df0ee60d8c1df915b069a1794281830b1f9e117422983c90856126c11241c18df216ac0e08d9b06160c7c26784ff091e19dc2aa802b049e152406f877306c639bc8ad41c193860e6c49681c1001e1be4015870b11fe0f3c3b945ab874219fa248c02b1fca36e46d1835f214d120e5cd862f172910760b6887887f7154c87743d796e22c2c1778b9e8793117441843a389b2127c2e1845085b700ac1b3812f05b50e7e58c8caa871305ec43c431f89f60c2e37c8a731b350a4e149848e8313087c15a88d9031221e215ac3a319e60ad46d242e181760f246dd8d0105de367a16ecdbb1a020be465d42b585f232c214cc00f0b690a1e015898b10f10a160b1826c85070bbc6b742598b963512119c6771e51087e015821f142d08c6400831e843f00ac118821f001e252a118c1a10056456210fc02b131d050e25f8e668283050447c400d801a050c03a87030615050e006807503a216842f2830b080e151c3518eeb04c608e436a400d87420034007860f018e24b44b48967128214cc15582550569031e4b4870112cd003603a800d0056031c13b824f04b2063c1e0872b028603ac1eb414393d2277c16f84890af5031e03a800d1dda17b2006c075001a1c0c03a800d0a8e07441d085fd073e3bac1fd801fa25a2592006c48900ea00344ff8e0f0bca0c2c8d3862704ca05442de801700ee1244241400d861601d437286e9003e12242bd80c703a2087c023804b001a050c17082831116261c8308284843f1ba420e40c780ea1ba437281d1083a050c73d401f80ea1ba40e8801f0012106200fc0750dd227fc4ef84890af6074400f8025018e050c805821f0dce27a416f421f8c560a1c10f8230818f031c8d3823320160a1a119c2990711031e2f88232803f074403a86e913be031c0c6801f22610a1651589ff12ca174c51d8a5b12260ea41c58b20834701dc0a8c96514760e2c5324075891218a40d1848102a2003c533837d00ea366c06c82851b6a0e4c06482dc86fb184c59a415180ea366c240896512d60a142998489091a25844ae8e470ff21ff43e88e7d1d5e20bc4a8834902a223e2185c5a10b550a1603a81cd8ba625a203ac075050a25940e68a1706fa0e820e6c28500ea259406c81cd0a8e068c1858a3b0b420e841c383fb8a720002185c6a9031e24e418586d4850b01d414284d307410a161d0800f005607340d1834b11f216844968f710a721234142847080eb120403a800f07f501d62a381a312ca176c03a83a11de20a2451d407580ea285a2edc5db0bdb098c1d045db8056134c1cd404d890201341fd41e99566092c5ab41cd8742151c0d1856b0b0a002c77881e8834707442ed800d008e0a0c246870509121be424081a3001e244c5338a4714aa184c4e18135055e0e820d1c481091a07340d1895c8507140c14141cd8df21c142ed804b1fa2123424484810bda073431a45ed92ca208c40088190fa2395c4bc897112da184c72385051a81178e4bf861312e5176e38283a10b4214ba1aec963001e296a0a2c00f06ba05122eac95112d623e44a5884112ad174e0078a648713255c1c489688b9f35e4628823f1ab5170601285bf862a0c0c71f45b980ee2dfa2dbc997221229322dac1b9132d16be532849d801e12722d6c6750cf20fb2253c479133e06e4531447988f2259a17ec4a705f908e611c8df881c308e407045ab8472388a0b3c23902cd))) (q (q (ReplayFast.packedGroup 6 0x156c27181808417082c66242238446345c1018be4844708441028bd0841b0c6434c42079a16334c1058bce81cb090c22180e48297052c4e141df823a0342067c0cf033b067456982f315dd067617482e7159504fe10682490496093457540cf96ba2bcc1768ad4808f0e141c88956800b00143ad834b093600141128f16800b011c18a8047062e3dc4023802b045210240e8849f0942136426d84dd099e033c218813f04d6081c0ef8273000a2a4c5568a9f1c5a3d047dd87b5155e01f46fb876904f21784887885f048e088c54c8aa31b8e0d3c171833f155100160ef849b000a2b440ce896284e72ac40028b5284d7033c135413f808e033c09f826b07a904fe150813e819f011c5dc80cf04e60f5409fc13f000a2ac20efc02b03bd033e0238bb90056033c09f849b04f70d7453c413f87aa001409f4275869609b2139c49b12c504fe54984a51559011e09f8046819f2b74558819d16f5011e13a8021099e1364218859b03a2127c1398047211a133c26c84311e9e148c290849b0a2a0d3434986d50002033c4b182a310f23c346cd40cf8366033c6cd4275899e1364292843084e745742ec83ec84df259c155894084d7148c26e908d10f2196c0d5426780fa091e1238aa5047a2a7a123c245047e2d02114c229008e08a426e8225010642f2114c34b044b12341364047808e45f2106c20d049107b60f6833c83c730f40f18c548443088411e8c550c5e315a110cc3f0c5e30f210cc5cf03da3112106ca9f048e2a520fac305218d07be07b88d883db092c11e8c3a83cf1b2423284c083c708f46244197832e24020ebc24719b1072e22f80d0835f16140059152835b0e644a541979e9e0dca0c9c0a50b0906265b68e83101505fe380837882b71bf40ad417d871a0e3a01bc037105905e62a2836c82eb12ec234416b8a3225da0abc393071a286a087c2e5021d052e007892c8133178404c822882630ac407b412f831e098a092c29114160e1c4a540f381e6158a091ca2b001e254207bc8f1001e2342079c5450b0103a64c88e5f132503961a480d98b2e1a62045c4090115033e72f816a816705b41de834280c310940bd834c807b297c4b0403392d625a44af8965065a2582016c12306dd008601e8021016600b436583e31dca093a016c061004300f40168021087209ac133821f00560dfc067824f14ea0f8c2408359073e0aa4135802d0042087c1f182b50b3a03e4133839f06fe00ac1ac80cf087209bc34780d901ca00cc65f862f1981039658d8d0a81b318a42448fd6806700cc1768d59189e368404b901910dd033e10f86d10d960ad2059c03d00560184365824f01660b641a6407fa032370a030c03d005a008421c826b04ce087c03f80610166192432580e501b2033c66e82f91add0366059849f0c9200ac06c40e5807a02cc3258649043e09ac010802d00fe099c030843900562b7c65280cf01b30cc41af82db049e07b41e381ab0da60e8443240cf843e00ac1bf82dd0de209d41ac8940816700ac8278f75052e0b7a03fce450c8e0c2482781ac807b21e401e802d004210e4135826f04ce02cc3ab817f02f2087c06782b5073e01fc88e88d9010a0362067c17f02f2087c01580cf11b202141a4913901b233ac0308d290d1e08146c740d981b233746168c9919a6065c139894081b3083c1008b250f1a3512067c33313ad02ce01e802d004209ac133802b0eae075c03f80a78666052a03fc21f056a2b8488e86911c4901866758cab05f2364a01ec02104d6099c1f186950aaa21e403f8e2500c200f203fc0a710f20b4c365824f0d1a1a2434983e3005a10e413582670486087c26c851f0a460bc43ab872b0dd202cc4eb807f07463f5424740b3835e0d441768b3c80ff021446c403d8d1a00ac1f180df014e3c8c43c85550d96093c3448695004209ac1338e2509d201fc05981250cbe00f2059c02b01be1554121848f08a20f242dd83630ded01fe34a868907c61554274802b10f2389434680df014e3c8c365824f005a0084135826704861694201840508a21d5c18d9205097223642a4807f084e110409840a790f20b4c01583e301be1554365824f0d121a54010826b04ce0d7c89c814b0dee179403084e90b760fec313406182f200f618d8756805b018443c802d007a1b2c0fa403d805a05b4015806102aa155c0fa84fb093600ac12186d10da63e2c01e407b81be38f2030c349005b0084135826f04ce07bc0bd802d0d960f8c1278ee50eae0c6c4a488d8805b07bc0be817b02ee008421c826b04de099c01686d1223a0c34127807b01ae029c2ab8a7500c2120406c81d709020dfc49282a5125224dc498853301e5029e133826f04d610e401081ef02e205dc0bd817d005a4474368824f00f600ac46c80f90d0e1a3c067902b135204bc274815701ee1e9c0c980a7095e02cc13d83650a5502ce6c78ceb189a2fdc69486ab005e014c835407b8242333c46c402d83de05f40bd8177004209ac016824f009a01ec1af836706d205d48608ee721521e1c1e484810aa62e6c06c87b280f709ac010804d049e0d3c21c826f04ce087c1eb81e300f629d40c488d901f202cc81d80e500c203a4139828319b901860308f8481d3352c1778cd281cb356413a827304f2124469840b383c602cc0728d591b4a313c5ff80970b2200bc05b8cd51fd5) (ReplayFast.packedGroup 6 0xac3b98ebb1a022c2c5848b0506920134281837f1336268c4c884ed027a19cc64c817702f6205407281ff0492334c3458323064a13a417d83f70fd21e4a144c53504ee0e6c10f80b503b60a0c0e0802b0ee612041578ceb128e3aec58586a90a0615141ef9141132a12342c38f8f0b6d0a0e13b81c10a06090c240807923e619dc78e835f0d3208bc3964281801e09bc0a5427784c60082072c503038200ac2b485731eae0392139c8d5001e048c53383ad1475068e0d186f913ce29a48f98a3d14c6093c03b838b018d068e4f381a30e0209cc4d0800f12d109ce380903683471be48f989e7049e279c37c91f30345092e50d8701142d088624e80c683c7078c49189328433088411f862f049635820f6c5cf03da086212ec553082d09468118dc5024108961018d42807b048c4a0803d12d50876515899d20762ce459780db076a1d1416841c18d96067e13b8020826b09bc8a040dd87360dfc015835912ae2594240896b054204cc27a892d033e250475c8615109620047cd895f0912258409a80dc833f04cc0e280f6833b003c4b14187a076247a0bec689195d05a675d826c82af03e4112413391f2003c489413182962ce400780aa825f258c007877c819705a40b183aa816b270c496814b202502ae4a881f31281019e03380ca8137055c0be894a80f301e437f806712d501e64b2806780f2026c4ce80ab1b36019c3328a17057a0e343318a5b027a14ec3278a670e16076c7398a2b05fe1e4c3ca879717b612ac261881313fd02ae04d8d9b00ce199450b866314b604f429d865d00f226742ab88ad14ce00841d084c507da01dc0a2818f13fe18540558163165e0d2428189ff115a199450b866314b6193c51583b7167202d43ee84ad07b62c9c2ec83b1231e001489c817b033902d63bd879705360c9c10e83968157026c533802100ce366c03c899d0cca05144ff866314b6193c4898fc50fba1e5c7398a2b24361c2a033c09b00f226746cd86f9016a019c456834b02c6140c2ab8021098a12ec0a284430d521a6436a8515247e10a47444067816a02ac04d88ad1b361be40978a5b00ce00840cf412f89f63f442a287d9050601241f8802105fa1b52033c09b122602d40558067115a366c37c812f098a12ec185857502620b542e84131893214fc5338a3b030e1a849128a55091606fc0f7412f8136244c0558067148e0c0438540b581361be46cd8079133a0a2451d84b314b602ac03380b50a7e04bc12e8a1702621f3c405844d148e10d452a848b06961c1a098c09b051228ec6cd8079133a04bc12e8a171d0a28ac533879f0e160d2c489921b13fd04be04d86f91b3601e44ce8289147612cc52d80ab00ce02d41bf821f027a04bc3bc83770e1504be05a853f0e821f3c2868f9c815701e404d899d0aae22b46cd86f90a8e02ac10f8131148e13fc09982bd025e17f42fb84430d321764229842a82670e846cd413181560084055821f1b3601e404d899d0aae22b453386f9057a04bc35485fd0bee110c0e0813104e61a642e28133103618e430a89fe826707bc058807901362674098821f06fe1dd4099825084e7133c1e441c18156026c533837d091229541fc81c1086611ac3e888190e16172c1578638838301e404d899d00ea299c1be8d9b0bee22b42fe8443043e0af437c8d0703823d0457f813383b61c2a04dc079001e0a0203cc1b900f206146cd86f914ce296c3318fd10a8a1f64099827314aa184c5a78ed70692285c51587a514761aa436a839b0136116403342838b3e3f42139c273036a244a139c2791b3601e452d822d0342122446c422d8cc63ce203cc1851b36128c0da827300ce06e4533891300f2199450b813d045a29541478a47164e2db43ee87e30fce1e8c3e68743224e0d245158efd14760e6c03b819b089509e60db848b03dd08b60dc81b5122609cc033818506922984515815f1daa27fa04dc435071a08b203cc1b50372244c533827300ce14ec6cd834914c228ac0af8079097e13bc523809b05062954309893d0fa609e43ea4283837201e4277828f148d09e676487cb1d4a09e204dc1a1016a026c1418a54851f0684141c48b11b1026e21a86131e6224f203cc1b914ce06d448983491456057c530827300ce14ec24c81850342366c03c87dd0fc61e5c3d187cd11b209e405a880b0136291a13cc6f9069228ac33988ad0696285c77e8a3b073601dc0cd84c50976202c22180e50656291c2ec82c702e901e60da81b9122601e41a58a1680f3366c1398067037206d4489827914ce0d24515867314c214ec24c813d09562db40db8a4703de0a0c03c848b14aa184c3d28a3b0736067e0cd807680f304f40af853b030a067c175832b0f321f2c283848b00f22952141c1850e721cfc3d187cd1dfa28ec1cd848b00ee29540cd85070a9909e629d8499030a02d41a58a17027a2db489381b7148e1ce439f81ef0f9a026e283809a84e706d40d081b914ce244c1a48a611456057c33988d9091a12642a88a4709de122452a83f90c2613343ea884708d6142c37140ab9b36151c37c80770daa0e8435483870622007a033c0ab1499000e001906880cb019c032921f218509ae1358bc7179a0bac5e2426b84d62ff417a8bf884d70b9c1778c04844b2364112826c8493076c10342478d52143a114c34504d908960b185030696)) (q (ReplayFast.packedGroup 6 0x248406d90db0fb621e43c1834912a22cb4496407b801e1dac02680e9001e01ec06e84ff0cee068c37c846700d6187c310812f078a3f3c16a407b837203a402680dd018e1be42bd807b0cca03b203dc00f009a01ec4c7412f81ba13fc03b86f91cbe0d1c035912281d3031c02686a30df23c6a06ec0dd148e031c026817914b62934531807712ca03a450b8383027a28ec7468eed14aa267403581b50a06244a074c96502f2296c1a589130602270a06ec6f9018e0374332832f009a3c741a580d902f2183c03b8e8b15c629c44d3812f03ba09b443c819901d104be4d391db031209b443c819b01d30c3c0d540dd809a01ec0d640d98532257a065c5950d1e1764207832480d7090c06386f90d46068c33b8f1d0c3e18842068fcf064a1a6421e8515045e0cc4744806b09160f0446c40c781ba366a03dc0d90df2068c17280df1e36484c0658077018e24b413780ab00f60b941d085fd057e07ac0a740d980ee0e3403d83a10431032e1a4807700f621e40d181a10782032c14883a080f7086409786f909021a8c172824303463c7433b83a70c1e03a44af807b10f224841a489510eae065406c85950a8217144428175058e076c0558639064e1e8441241959e3a198432e8413128202ac4b080db053901ee37c807704323c740d186a305ca0f0403d829100e20c9425d851500d719dc1a680d900d6140c4428e010fca45ba074c1a3074e19dc03b86f90706003c0cc819b0372065443c88d9132e03a42818757207607cc1558215064e1e643ce85d70ec63c6432782f51519085624c82e705d63c643ee87e30ec61f3410a85cb132a141c2459165133104be0bc812e843301dc12582e50df208648f789a10372031a10cc0e500ed037603b80dd069608641108a6507222592110c0dd04420d2c10c807704970e4406340dd81ba1be455a421984962862010c0210431099e010826683c700840f140cf8042033a027c021009d09ae010826a827f008409f43998042221a1cbc021076505ae010816a832f00840cb4393804216e211dc02104750e3e010892a83db00840f64145804205121c3c02108e105e6010817882cf00840b34385804216a200bc021002d0cbe010832e80ef008403b40018042000205fc021017d0dfe0108ef2832300840c8437d80422b1a1b9c02106e50dee01088dc86f30084480437780421b9a1bac0211a350dbe010853686db00848d342f780420bda1b4c02123250d9e010851286cb008454b436380422ba21b0c0211f0d0d7e0108ea686bb00848eb435180422bc21a1c02117e50cfe0108cca867b008457a43398042315219ac0211a6d0cb60108cf88657008469d432580421b52191c02118a50c7e0108dac863700846ae4319804235ea18ac0211b550c460108d7e861b00846da430980422bca17fc02119fd0bf60108d9685f700845a042f980422d0a178c02116fd0bb60108d7085d3008460042e1804235f216ec0211b610b6e0108d8085b3008467e42d18042347215ec02119bd0aee0108ba8856b008469542a98042310a152c02117d90a8e010837a853700846af42978042353214ac02117c10a4e0108c7c851f00846d94289804234f2143c0211b6d0a0e0108d8284ef291c007895c84c7003c52a425f8042097a127c021049e097e22f91d6849f0afc1d0424993fe003c4a0423d874a22b2112c94b001e285a10fcc61048a35a2109cd8b047a35a2100c8cb001e048c4ff83a91475075e0108b6319fd07260108fb11afa080467c40bd804202f20e0c237080e3a6a0adc59b2199038601080e082ab00842a2885521562c742cc8ae882330084670823d03ad039609b89b280e300840268077034619940728071078a24840dd834911f101c6332804d03460f0c1a6802100ee01340d1866504861be43518f1b0cba19842098125074203944a589570786432c09182c90a06124c23690cd02f6097c347892d026201c2072c00f0372264c1c1898e81bb008403b8151018e06e4065c0c7001e267c38089a080f3303c1128d08805704644a34021804221e40e0802b00f201ec065407f805e01fa065c02b00420d3203cc02104da01e40aa800f12d6070406e80e5096625a434e85330392008409984f506fe259c0a3895f0a861234065895d0c9e39dc7234147842637543f640cb80f2055400781c10056037407284b312d225ac010813309ea13ec74b8f8b019625040a389510ce60edc0ad41478aae0ef40a340e580f2055400780dd09f6155c010802b049e1f643318545019601342ea867b01c90556015837f12ca04ee0338a6281bb0134015837f00f20d6401080dd050e175206ec1c1004200ac0aa813b00f20dfc1ac80dd03b632aa09dc0210276087a0edc26f125904de023813712d106a62b8857f0c09067e33d90e481e716742f584a881bb0084143802110f2098c1278021038200ac03d804d01b9039601081c10056055424d84fb1fa2198c34c8049057501e643c8021833e1b44010407197aa3322010c021033d013603c8480804301340388020817709cc05d40718056134a026c1c10692087c01582770d520e6c141804d016a076c58580e506be0d8415a82bf00e2115c07940e5843e09dc1cd80b503b60a0c0e0834900561dcc6808ebb035203940bbc96b12a20ee449040e583720a2413b839b043e02d40ed82830382) (ReplayFast.packedGroup 6 0xdea0f0c5af12d1046618980b48137026c010402d805a0f2c08c41d381f223620e6c5010279071e05a85cb038b30444288d0a833b06e4033419b94aa06e44b04155837228aa01ec03d12bd03ce427813c81630d3c0fa4021857e0082051c18710f1027e02284630b3e0fd42bc80d306e2027c05184c10aca103c0aa402b886204f2010c0210056000203ac00d00e900860ce835d004237bc010813d033a03cc0f18057038a102c0e34021833a02c41ae85a1091a15942a0840901e6078c07c848100420a94128819a81c303840d39201039308040f641c7857608fc14a41c5864608fc18d419d81e602c40ce8459091a04f402b8481055e02d20d7c5a10bd608d42b0800b163a07c20cec00109823eec364813e821b165424687ba816307bc058810d033a07ba058c2a505760ac405889668343013c05a4057854a015c170419d820e0aa20cdc2e105a20a5c18885cd0551048618b81e081ff0c7406ec59d02ed0356090812703dd02360b1818680b7140443c402b8d2609c4015819a80af102c18c402b80ae00ac13440579ee2015c08d88df011a016c05a842d019b072406e8334817b0dc406981e709820d8c11d86c11b91015e01c811b00ae3dc446c91cd031e03344f2825e80af3dc408880ff016a02f406a8056817b02fc4f180bc81ab07bc53e82b3037a11fa02bc2f905f6015c60482e101aa03720cdcf71031702fc05a4187a21a09020c1c2f5059904fe1ae8365027e073a0bbd0bb06b905d61fe813c82d339cc46c414b83a607440a3c4250169050e27f91be81ef126c0028de681b3031c0ce813c80cf1c6c05a892111b221e403b806701ee03641f240f78b5e01dc24080b501ee0aac0c340f7816a23644ce853f0df2450409e848b133240ec077c2ab0c2e05fc0a180ee81b31c0c07b80d920a603dc0a383b9076e061a0a3c67300ee036429f832109021be407b8147086a184c3708fc3025d051e06c80f7028e26640dc8a54828f19cc03b80d90a7e120437c80f7091604f40a3899d09e639fc30a8186828f1be40b7903a81b30c84240870301ee01dc4b2896b02ee19cc06c86f91f36423c25f813d1e160426245896081ef01dc281855702c60d2409180b50696090c11280f70df212043818689026a19cc084814512ae488c13989650d42146c0c185230a4e062c2988fbf136a0e04274813d07fe1a340ba4109a3720424124413592d6003c53340f78692058c0d080770a0605c407c8067038e1d2438f80f7010a01340ed813105ae34a45ee811d057e045c61a82cb18ed03de4b28349024604f4006896b009a259c84780d98ff239f413f407781b22932033c1ad00ee0e0c07b8a3b00ce39cc56c8ebb2372092452a83a701ae02d4098829d094d019e07b814700ce06b403b838301ee28ec354819b033204d452d81890279051e1a4848b14aa04be253903b0c2e087207bc1ad00ee0e0c0cd819900ce14fc00781b913261aa407b804d025e266c09ac5450cc60c92097ce570ff61f2c2458999086a113207bc04d027a1114736822d133501de033844500ee03dc00781b9026a04f40978fd10fb2012479b4135810a0002097c12f133503de03b8067027605e40008a5b025e03b6042813c80cf06b42d7839101da0134253806700020d640dc80851346268409e84f3028d03b602684a7035a037c0768001010a02d409e85cb051e221474440ed81ca0e4477283d8801b092400680f708f2013409e80b50b9603b4439813113ae0a24349833481db11e405a85cb00021a4c07682e8801b04f400681cd02d20e2c1a78151009a11e42998135016903de006847902d20d3c0a580eb01ee0ab40d7815101ca07141a58132835f04f407580b508f2172c16180170d260b820a5c0d7009a11e409e81af0c2e1f843e888190626052a006c7030019077623e81b0801b01340b4834f001a11e407b8249055a077406383a10ad6251c84e41dd888a125a0cecb2707ba06720dfc2490d4638f405a868102620aac694400d8d463c6c006848f0c4211e43518e3d009a04f405a868102623a2412c400d82d20d3c1d0800d0ad6093a0b4c169037e255c0078a3a837f3bb40e641af84c625820b4c1af147605a40d781bf1dca04f40998a63049229ec06b80eb14aa1f843ea8eaf0822270a0dfca3b035f003c4ab813d009a0f041198479050206ba0dac36714f506be299860f04aa052a0b4c3c102d1068e0078956832b1684302416585920ad20a7c6170626095440c85050fa22a0a09eca4704ee16ca097c409088a0f74867831e81e71a4c00040ed829601bc09981630296000423c85030692172c349813105ae0cd2074c2fb0aae430c09882d081bb0724168820f067d032e34980ca818f257c0078a4c80f705947014071809a08e41bd835d0d8e03ca035c1e907250136063806b074201ac2a386f9009a1a8c0d18f1d064a199403884fd0a2e2b940d782bf027d01c633284d3049d01ae06e804d00e2259427f807b00d60d2c489848b037e23c203dc0dd00e2031c0268f1d12ca293453186f9048601dc52a807b23de007c51d857b0706285c332830a80f7068c1d38965133a06144ff8ed502be2ca443c40718486013406e807b09fe01c4035834b11f2071424588d080e3013403d81a3074e259c4af894101d2183c06e80c70df215ec4b080ed23de01c42ac830a81db)))) (q (q (q (ReplayFast.packedGroup 6 0x3c4f4834708fa0894875810e80c700b4035806303de017446c816906960512031c06500d607bc01686a300c601c471e81b7133901c6381806580d623640358467005a155c0b6800f08f239cc30b815100ca1a0c00683c31e1a37f40d8852309fe023c07a406b80d6018e007806280d7120430b804d08ce00b40318e73147601ac0f0815104fa0194526848d001901ae0168063248a019e1a783470289019602686290e0a0c32031c2d30059016e7398a3a806b01940fd402d890200d4007804d005a016c09a8833108e3a944e1921b015204cc06b8e5280b7016c0f782ad006a003427f8677001e155c09882c301d2019c0a88a7b06da3a6c8158063161e0a142744067809a1c0c0df405b806a003427f800f005a016c0b18ee5010a0d2c16b8a3b231204c4112838302c9016e016803500b60034007891302ba019c0bc89c3165e12340f0800f14aa185c02680c704fa18ec51d881906ee1e5c3e882c7127a131c0604067806a016c006848d006a003c4898a5b0272295430b800d09fe155c033902f03ee430c7d98ada80cf00d411e800f14aa031c098891300ce296c09c800d09fe19dc026806b147609f40f08703194208341a6406b8cee3bb474d839d1fad019e00685d9085e1a4c8b78f1a80b7122c006403580b606e4033802d00b60ed40af8185006a01344568a4d1daa29545978b3900d600143818f1d13ce1a041be8d290c3e18841e2840d097609946a58cd305aa0bd48ac406b805a016c0af8185076a019c5268ed514aa09e403381e116722cbc4e180350aaa013409e85cb0c7e206c3e585d7106e21e4281806b09360d2c8618a1707220cd485c8e8880d704f4526804d14b62c9c5b681990891019e02d81b911b204bc59a405b80ce267402688d9016a0aac244848d1332053c09e4035805a00d44d18067009a2674419884b1002070c0f785351c8e010e246813c806b0134016818502be0ed401a8ff91066212c3a381b911b2069406d8b34806b3fe402688330c2a21243eb881f037216dc46c90db14aa01342458119027900b609181551321008602585a71e2e3e9c090875a803f03ec2404005800a036402d8158800b016c15f813f00e201ac021805b057e00d4360802108de099c1cc802d03de001424082b1003e1be422983c91a0e035408081a7020e07b461b8353146e290428491870f0901c6035805b057e00d400f8267005a008421d8d0704ea049201ac02d03de016c15f8193024d001600f805b005a0afc01a86a300e217dc46c81d10b42101c0068005013e06d40d7409f801a00140e885a1080e1554010836d024a09b40b1850109d20ffc1e883ea803f010c00f805b057e3eec1cc8267006a16843dd8df10bd21b042a0802d09262774035818f1e0a11dc0e4401f80b60afc7dd839904ce00d42d087bb1be217a402186c10a820084016806b031e124c4ee801f08ee065a035c02d11b1016e01681ca808700b4021825b008600b40f782bf006a01340388103064a02941234043857e3dc40268372805b01ac08d806b005a02842c2402d805a027c127402d809a02f4016813d00d60afc069804306f21a4c2408021057e016c5fd40bd80d60afc00580c3013e02f40268378813f3dc4035402d80d60afc04f802d019617ac08640cb805a01ac273824f019500b601a802100d60afc0a58f770222117c2b7856515ca00b407081fb028d00b615f85290d461aa420781ab0b4200b2070c005029101d62e5848080d7056415f806b091a122403a85a10a72035457e852e80d705642d082bf006a150403580050f763eec35385e9073214ac0c48539031e008406a801f034e03840cbc00f0db607b20c4c5a1043614ba035c1590b420afc09e8de90312065c03584811f7640f429c82a700420e3c237840b0d26078a0c4c1590b420afc24780eb031101ae02682bf006a01ac0e78372832f13442708b1d09c613e48af41898a7203520acc2bf027f00d409f40cb89e200d4065414980863d3c58e8582821340f430b899881a3137457b40838902016e2e580b4806b020c05786c900b600d406880d98b4214e2068c04d09d60dea02dc6c9010602bc02685450a8e3c5c2cf837b20a20e5a01ac0830042093436786c9015e01342a3851b006a0dec1cb8bcf1a0a17ac7f3854f1a16102c09e8f7703561c3c02d8698806b020c01082450d9e1b24057804d0a8e1ad406c80d11f7615946b7883b0a4a10242ad82e5006a329206ccfbb043d034604186c9015e01342a380d11f760dca068c5a10106008412286cf0d9202bc02685450a8e146c82883871ad6102c09e8f7709a6251c2ad852f022e06cc1dd814903560562041c1090106151c06885450a36077c08d811103561b2457283f500420134109837901b2139c7bb40838a8e042406880830d92077c08d8547027a01340c48fb90bd612043dd8595038d0626026871b032d020e36481090a8e03440c4811b010506262a28547008a442a041c1090312151c7b880d1009a0de41b885eb008204347bb808310f106262a381de8213079c4a3804d0a8a151c296818912c6257c4b28e570ff61f2c226880b086a042409e418983ce07a424085450a8e01dc0cc827b0312067409e91050a8e01dc150804d0a5a10d43c087cb103618ec30b89fe83d3047c010419d8a8e003c0ce41e7809a151c36483731f76) (ReplayFast.packedGroup 6 0x1a600c8d2480ab015464080fd1899015608581051835013e7ab801a8027010c0888043009e097c2c281930025013e0ab80438902043c02180b5009a057409380e9027d012678d801f1b2100fe0eb8288805315dc08d4019827e185c0ae4007800e02d2005c2231782082c66d4007800e030c060802100321094089800a8033002c0898018804f0d2c0d640198042001c038809f0182030c540800b09020acc0248b4d15d6084453f400b800e030c04f80c100e2008402180bd0016051c083810d0052006484d804d016a003c24086890b92009c01f8116804f02d453b8879004e05b454d84e8804f02d41a680ab05ca01a45df8c2318d23234013816700a205cc02a403f809a003c346848106920d2c0b08163035a40f417b82df0af62f2c08486170335006600580070182030c01080b5009a003c3468021000e01c4060809f018602d40058147020e04340398079007e04d40278591003101ce57d80728033080c00c81891755013e6668c75186616440c4403f800e00a4021909a8053002c00380c10186008405a8147021a041c027804d001e1204021809f00e2128c24d80cb007e01cc34680790b220bd40d6808d029a0c1443c8bd50c86023c35a865910521d440c18029005e2eaa047cbd5009e013400781470e0a0ddc08d90d306aa088a046c021000e030c06080b50016013c038809f028e041c086849b0902032c01f807300860134007868d00f20bd40d6808f14ee3a5c15c8fa7033e1c1434480f1069604b443c90a91fae15dc171407394ee31c46158ccd1792014401381670e421c5c039817110f202ac33d8882807f128c05a8a77009e013400785c90d1a1a24078803f10f205b41a682e500d202ac5df8cd1184631a4013816700a21c8438b882700e6195c0b986410c8632348608cc880d30844102801903122e8a01fc49b00d2276c1a582431ede00940d68e97096e04dc11580ac8017001c005849b017a027c03880490aae15542af801f03023ffc5c3400b800e010c0058f590ad207ec0fc8815068a3eca005c00b000e010c06180c100e2008405380b5030e00fc0d682c50119029e0038043021a029c046c1f7026607e2005c007017a010c06080210b4612c40468e050012002c08681f7014f0cec19b81170ab902360038043096202d4061809f018201c4010849b0fb242e4026868d05820d6c6914045860e39147ec80151f09002e2d1804d001601147c1835d01aa03744f6832921a217ac34684cb0d861b3c075818f003e2e6429540498112430a01fca8105ca029c712826b02720844575400780d60124003808d0042011401f835d0b3e116407c901f01a6043427d87d91d2e3f5c22a851b090a13943ac408d809a00842d1845900d6034c004803f0fb202d485c81fb00361a34007400788b2001a00ec71b0359001e010804904ae167c00387d901a5004e00e800b0026017404681d2819306ec09e4049809201ae2cf812e809704fc30a814a800f001c022817680431d6c1a5806b016a049c03b802103c2169c025800700ba120409f80ef017a0572045c16b023501ae1a588790116094c0cc80c9009607440358437031a038c898406b833204640e8804b01ce2c7402585a701ee074486685bf028647b401284e901a201aa08cc04b09aa169c0cb804281cf004c08c408b869621e40cc80c9163a012c2d380f703a2050c0ce808b01c610dc073408b81aa022c02140e781ee2c74064804b0b4e050c07381d102321702073c05901ce03520cec4c9088506661a5805c832f034485090cd1d31016e121805a801b003482c4189801a416a01ec00d007901fe006807e815700340554187801a076a019c00d0065061600685e2830300341ab4169801a16220b3c00d0595059600688ca82bf00341ca40b7801a02da0aec00d12c10566006895082ab00344b1414f801a23e20a5c00d12d50526006886a828b0034433413f801a250209ec00d1241033e006894b22fa033a09dc2b3090104e61708d8d05d635ca09ac34305ba32f41798d08813739cc08d400d801a092404d41338ad2186a097c459000d049e4ff800d12c904964ff81f314550486875811a81170164045403b825605ec182803a823f05b41e181dd24010476205802a823728ec82681a3132504660718186822f07340768180810f016404340f981f2082206cc0f901b1021e07c8086822b03e4249411381f20b0a088c0f9128d010e02181ee817b02f40f74081810207ba076c0ed03dd032606481ee821f12240f7410d822e07ba083c11d03dd040e08a81ee8203047c0f740fb823607ba073c0e703dd038e07181ee818b03140f740f5822607ba075c1d5038103a6155814e8137003481d4005800a026a070c0050981036e00283a081b3102424a40d388120fba068c40907e5032e1f4813c818f121c09e40c3884204f2060c423027902f6245813c8103020409e40a1883604f204fc4150279023e1f3813c810b10b409e4071883e04f2035c4010279019e1ff813c80cb13fc09e4063800a16b202dc00507d900b60b38384801f081c1b5821103c90036016834910f200b40069245005a018c114800f00ca016a031c063001e295401680eb13d2019c51d4065801e08941c1813a801b018c0078a55005a01941a3867b02da051400683c301be1bdc27f87e508fa0342032c1e1009a)) (q (ReplayFast.packedGroup 6 0x22940aa4003816a003c08480e1009a0004001810f0b2a006c2f585e50d262e7c6328b9d050e37046b7828d012e352c34d87710e4a004c687815b04ca330c6c9813b22e1004e10180851825000e0c38002800b1cbc0aa400381c20134000801300061c146df8d931a9609941028d0e800700040098023002a01d4013800500ba000a013c0650236041c0008349069601cc0938027021602ac693402781be01b4046813d0dd202ac6a381bd004b02f400c40158002004c01180e11b1a099412b8005002a009a002c04d03c221e40368005013e029c118883e8047038416d82dd0656099410282d8802b04d40bd80788013038413281f903f600d41a38009019d004e0838109009a0004009850306920d2c01381ff0012005485e82df06a20d7c067817c802704240708001002609940fc81fb068e0ccc16782f70359004e02680011b260b6c5aa8b5310f21c143448695195e023c1a38072801f04240268001215a041409b80b5030e364c5aa8b5319d21a2434a86931b1a08441028bf51a4e00e4077805900be0b0405140058d3e02e403b4001809a000418b83470d1a1a3c3438b1d0d22001400980b5001e04246574013800a000418b868706962c7434880130072021c07d401381ba040408980dc800b000418b83470d1a1a3c5838005016a2e4c583820513ae2c8a002cb93151e084405a40018052008c0098001009a1a1c347868d0cce03ac00280070542420c28c852d005e1bbc093804b006602d409280bc804700a4333868d009a000400980251f2a0a84343869103c206b405a83691c8a03dc07580d900ee049c0a5853d023e008c0ae80a104ba10fa014c671005100967ca8b0705e22b7c17981ac80270134347868d0d22039c01280130942126c8da80c6804b155c1c48b95171e137c08e8a9080271a443468687063a01343478e25016a003c01f817b007601cc1a680ad10f1000602682430d0e1a3c34686910b3a041c075915d01b244f42f3803d035a00047a78013095e01040888dc900ce04a48b180fb004a01ec0a340138d0e1a3c346869106d23914274802d028e03ec00980a0805b0ccc02240018d221a1c070804d0d1a1a3c2ce80eb000e00f40f080d90bce17ac083913d22ba03dc06e8f9501fe420c28d800100e600b403b814b024e391401184e902ba11ec06a403d82662d62017c01301f100a62ce80d8802f061c001c0e104c2027412b85c50006001c67180171786102c05e80d5028e3f9419482b7005e339a00bc0e104ae000c04e800719c6162c130808301c2309c0038ce30062040c6368093016e1c843dc808101da0f840268879094633ac8868153022a323c2528ce880070384130825703aa000c00b8ba7020602d403a8205010203b4617887923f2106200bc0e104ae000c1308007188e17ac2058211017a41a4026805300a230bc60a8fe5014a0ca40218c4b0052026c01e81308007005c2c6809d01c2095c2e280070006016c048805680b716342e2816900fe003421282f305ce0bd45dd8beb17ea04ac1998e3680af005c04980b5013a17ac07082570b8a084403a8425176602f481587f3065100be014801e800702fc15280570632000c03f401781c2098404e8257005e045400b809d01c2098412b802f022a016c04980e104ae040c0268c8080b7038412b809d04c200bc08a80dd0b1a01fc0068075040a0b9417380ed00b60134694405b8b8a0d3433d83330676019402d8b3d167e13a2017c58d013a038412b85c5005e024c0c4807f05ca01d410280ed069a019404482f505ce349c1998d7481130be417d80cd01420222017c0e104ae00bc0818292805f038412b802f0b1a040c63f82f5030600343a880910f5a02ec0af41158d8e0372033cdc90285016e47e80670cba016a07cc115000e05d4079401980321202025c04b0901004e00980f8822b004c08a414380264002008c011090103fe00980fe81bb004c06e403d802600f20a0c01302ed04e60098194826f004c0d44033802600ca099c483090104c60c2848081c3004c070412f82fe1202096c313090102a60548480824b0954240411fa282120208dc01314e504660b78480822f11cc240402380461202088c0131be5043e00991de8217004c8694109802642e2083c0132151041600990b481fb2f4c24040f780263d32077c0131f3103ae0098fd681d33ae424040e7802612c2072c5c70901038e317848081b7184424040d980261812069c6350901034631d848081970aac24040c98c7e1202063c4d9151e2e3408e8b9281870d240a74077802601da060c0c9024d00ae0fe903f005502ee1a790d081670d3c05d4047869e011a056c0b30235029e1a78140813f0d3c0a8408f853e046a046c191023501ce1a780e480e31ab408d406d86da046a034c3610235015674d811a809f063c08d4043869e08da016c2a30235004e22f8013097a02d4021805d03a6036c026802d018e07342408113030e013c02a834903a601740b18ebd02ca0b5c0368d1f0dd201a2036c13103a5015602a91af205604c4694404f8e0a01c2016c04300ba074c0b1855701b601342408113030e172c016870516ae363c281804e805b01cc24085cb030e010c089805d03a6058c79a806d01b607840268ebd023e00b40ec863f1046207440087611f9a049410b407381b2010a038c01f2455) (ReplayFast.packedGroup 5 0x2e0058d0318be00bc6b3400b801630ac66d80970062008c6f580b680172c7401b874b0ed2008c03e8d6b187a1a540c48347218631ec07a800a804717846f68099044e025c60c8dc51865006e18a832d053600cc19c40178012003c0268001016a04ec0648823100203840938e570045002600481ad00220d2c05a805d00ea009200ac01506b9002600880e3001e000c083810901c201340f080010caa006c2cf80170052008c002c005001100a617280010051005e00d859f03c2000c32a800f01c20004011801680370784001865505ca0044071800f020e0424070804d000203642f5801b00460014004802980e6055427d872f1d2601a404583312181002615e82ff06120cf408686951c4a0a2c09f400581c2195401182f505de0024014800480130d441af82ed0d2a04040048bd5016900a601d90c106660682008c0e1000e003c00180e103c200040088199035a1954011401180220a8402681e100520342019c58f005f025c006402d903e111c04a8510802300040f0804d0006003c00880e104c205042cf802f035a0664016402f81c21954011802d802e034c014c81910461f444008077024e3f347e580bd097e24f40ae402382aa13ec25c8023005d009e17782fc803f003c07d818a80230d7400881e100061954172800f020e00040aa84fb003612e47498027028e007c039808b00e24302013c0fb004705ec02e401f801e062a00dc0e1000d00460d6800f0212038402681e1002203ac2cf819900ee14f403b835d06960d1c05a814f002a40fc16081fd01e6006c037807502ba304454486890d2a0fea00ac0fb028d00460f080770a7a0d74057800f01c201340008015003e00443e5836f086610d40ae8175090a03bc017401190360044068401f803e1f2c40d808301a5007e03b880b089605541ed922700b9005603b835d015e038402681e10002031400a806b027e007c3e5880b02aa489c0a7812709ee061c097401f903604b405a401b886a3c8440b836e802b078403b853d009a02f403b80e102ba10d41b787cb1036004e0c380d0801f0424026810f0b2a17942f3800f215a004c34981870092006c05e4013821e003c85685e50afe165408480130d261182009c011009a012c3498d90801f043c2f285eb0afe1654001810901c2013400d869308c2003c1328113000e02f400f8d6d18c60c346868dbd012e164c17a800c801f042408785eb0bca15fc2ca869308c2006c05a85df0006038402681e1000205040ad80210e5e003c00980cb02aa05140a4814b0ca619442be83bb07a6036c40480971571004e62682831aaa32ac6c580971c5a378c8b8400f8276))) (q (q (ReplayFast.packedGroup 4 0x140614007809e04fc002814f009a473404d80d7024602a405a4005818201dc026812709ea3e6c3fc8e7d027e049c026811701d2026c09140038d6a000600281390bbe1684070802104ca02740078003021201340f08001028a05240038155016a433432986510caa061c452837f035a0d0434a8303068e01d4072802b0ace1eb40af80ab06e9001e00280e10042168400090cd0e5d00160708007002e003c08480e1000a002c1308009035a0d1c0fc80148013005c05a800501c2002c130804d001e002400c8705001a0784023801e801b02d400480110c1e003c0018109001a04840d681f900c20d0a00cc0fb03890036007804d0e3601b438281871b1d002e00280090022183c0078003009a002c0c38d8f05c23394382868905ea015400e400b8012003c001810703c2002c1a180470162009c196400b800a02d40078109035a002c06680bf068e40fa005c1e10d3e0014001800f0012008c00b80e1009a1ae404f80770a96061c5a58d8919ca3124064802d0019001605a801700120044007800301c201340f082a104ae42b4002801b00161ae404f8019023e02f2002c0e104ae0a8400b8011001e000c0838109009a0784000865500520012005d0ad01c2095c05a8003001e0024011801700220424026800b0359008e2c8858f1a05) (ReplayFast.packedGroup 2 0x14c40268001048600140a786d702c600340ac80b30ce63dec276815500c603c2006c005029e058c09f8007024e002c0ae800902ea154c02680e91096200433d80f11cae0552004c077000e013409385311c8e1fe473e8eff00120562005c0770a6210d407e4007800e04f409f804d0012056408c80b48013)) (q (ReplayFast.packedGroup 1 0x52c0268127000607840bc8f1d02aa183c72b87ff103e004a000c007024e002c0ae8009000204f40de80bc800301dc00381270016057400481750aa6) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26966 : (runProg 6 (evenMask 217) (s26966,get4 s26966 0) p26966).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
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
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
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
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6347 := (m.poolC false [17, 63] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 51] [40] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h78 h84 h87 h92 h96 h104 h112 h118 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s26966 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z990,(R (R (R (R Z5547 u32 32) u87 87) u96 96) u120 120),Z990,Z990⟩,⟨(R u107 Z1819 107),Z6851,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u118 Z2779 118)⟩,⟨⟨Z180,(R (R Z4300 u84 84) u120 120),Z180,Z180⟩,⟨Z1156,Z5984,Z1156,Z1156⟩,⟨Z2038,Z7117,Z2038,Z2038⟩,(R u107 Z3042 107)⟩,⟨⟨(R u16 Z358 16),(R (R Z4956 u32 32) u96 96),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u92 Z1334 92),Z6342,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u107 Z2277 107),Z7467,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3278⟩,⟨⟨(R Z613 u80 80),(R (R Z5188 u78 78) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1524,Z6600,Z1524,Z1524⟩,⟨(R u113 Z2518 113),Z7658,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1063,(R (R Z5653 u32 32) u96 96),Z1063,Z1063⟩,⟨(R u104 Z1875 104),Z6916,(R u104 Z1875 104),(R u104 Z1875 104)⟩,Z2830⟩,⟨⟨(R u65 Z226 65),(R (R Z4560 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1201,Z6056,Z1201,Z1201⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7214,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z400 u80 80),(R (R (R Z5063 u32 32) u78 78) u96 96),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1360,Z6394,Z1360,Z1360⟩,⟨(R u109 Z2323 109),Z7505,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3375⟩,⟨⟨Z724,(R (R Z5275 u32 32) u96 96),Z724,Z724⟩,⟨(R (R Z1568 u78 78) u96 96),Z6713,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7726,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1100,(R (R Z5716 u32 32) u96 96),Z1100,Z1100⟩,⟨(R u109 Z1931 109),Z6970,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2893⟩,⟨⟨Z276,(R Z4676 u112 112),Z276,Z276⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),Z6138,(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨(R u43 Z2213 43),Z7291,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u118 Z3186 118)⟩,⟨⟨Z484,(R (R (R (R Z5105 u32 32) u78 78) u87 87) u96 96),Z484,Z484⟩,⟨Z1403,Z6458,Z1403,Z1403⟩,⟨(R u45 Z2339 45),Z7558,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3456⟩,⟨⟨(R u16 Z790 16),(R (R (R Z5376 u32 32) u84 84) u96 96),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1614,Z6780,Z1614,Z1614⟩,⟨(R u113 Z2617 113),Z7852,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4082 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u118 Z1131 118),(R (R Z5778 u32 32) u96 96),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u118 Z1986 118),Z7021,(R u118 Z1986 118),(R u118 Z1986 118)⟩,(R u124 Z2983 124)⟩,⟨⟨Z323,(R (R (R Z4816 u32 32) u87 87) u96 96),Z323,Z323⟩,⟨Z1305,Z6232,Z1305,Z1305⟩,⟨(R u107 Z2237 107),Z7426,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3236⟩,⟨⟨(R u107 Z542 107),(R (R (R Z5150 u32 32) u78 78) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1494,Z6500,Z1494,Z1494⟩,⟨(R u49 Z2493 49),Z7602,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3510⟩,⟨⟨Z907,(R (R Z5454 u32 32) u96 96),Z907,Z907⟩,⟨Z1755,Z6809,Z1755,Z1755⟩,(R u49 Z2694 49),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3769,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z996,(R (R Z5588 u32 32) u96 96),Z996,Z996⟩,⟨Z1837,Z6860,Z1837,Z1837⟩,(R (R u118 Z2783 118) u120 120)⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4382 u32 32) u87 87) u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1160,Z6010,Z1160,Z1160⟩,⟨(R u104 Z2079 104),Z7142,(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R u124 (R u92 Z3085 92) 124)⟩,⟨⟨Z365,(R (R Z5002 u32 32) u96 96),Z365,Z365⟩,⟨Z1340,Z6347,Z1340,Z1340⟩,⟨(R u45 Z2306 45),Z7481,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3321⟩,⟨⟨(R u45 Z634 45),(R (R (R Z5198 u32 32) u84 84) u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1528,Z6622,Z1528,Z1528⟩,⟨(R u49 Z2524 49),Z7668,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3847,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1068,(R (R Z5666 u32 32) u96 96),Z1068,Z1068⟩,⟨(R u104 Z1880 104),Z6937,(R u104 Z1880 104),(R u104 Z1880 104)⟩,(R (R Z2837 u87 87) u120 120)⟩,⟨⟨(R u65 Z237 65),(R (R Z4568 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1207,Z6070,Z1207,Z1207⟩,⟨Z2177,Z7233,Z2177,Z2177⟩,(R u109 Z3141 109)⟩,⟨⟨(R u65 Z437 65),(R (R Z5076 u78 78) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1382 u28 28),Z6404,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2327 109),Z7511,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3388⟩,⟨⟨Z767,(R (R (R (R Z5330 u32 32) u84 84) u87 87) u96 96),Z767,Z767⟩,⟨Z1583,Z6722,Z1583,Z1583⟩,⟨Z2575,Z7775,Z2575,Z2575⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1107,(R (R (R Z5757 u32 32) u96 96) u120 120),Z1107,Z1107⟩,⟨(R (R Z1964 u40 40) u54 54),Z6977,(R (R Z1964 u40 40) u54 54),(R (R Z1964 u40 40) u54 54)⟩,(R u113 Z2934 113)⟩,⟨⟨Z289,(R Z4753 u78 78),Z289,Z289⟩,⟨Z1255,Z6166,Z1255,Z1255⟩,⟨(R u43 Z2223 43),Z7400,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u118 Z3198 118)⟩,⟨⟨Z499,(R Z5116 u78 78),Z499,Z499⟩,⟨(R u124 (R u92 Z1449 92) 124),Z6466,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R (R Z2381 u78 78) u112 112),Z7565,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3470⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5381 u32 32) u84 84) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1621 u96 96),Z6788,(R Z1621 u96 96),(R Z1621 u96 96)⟩,Z2641,Z3671⟩⟩,⟨⟨⟨Z139,(R (R (R Z4150 u32 32) u78 78) u96 96),Z139,Z139⟩,⟨(R u118 Z1137 118),(R (R (R Z5784 u32 32) u96 96) u120 120),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2012,Z7068,Z2012,Z2012⟩,(R u124 Z2987 124)⟩,⟨⟨Z333,(R (R Z4859 u32 32) u96 96),Z333,Z333⟩,⟨Z1313,Z6300,Z1313,Z1313⟩,⟨(R u107 Z2241 107),Z7432,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3246⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5155 u32 32) u78 78) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1499,Z6522,Z1499,Z1499⟩,⟨(R u113 Z2506 113),Z7617,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3517⟩,⟨⟨(R Z930 u84 84),(R (R (R Z5468 u32 32) u96 96) u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1772,Z6817,Z1772,Z1772⟩,(R u118 (R u113 Z2713 113) 118),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1005,(R (R Z5609 u32 32) u96 96),Z1005,Z1005⟩,⟨(R Z1862 u40 40),Z6877,(R Z1862 u40 40),(R Z1862 u40 40)⟩,Z2792⟩,⟨⟨Z194,(R (R Z4432 u32 32) u96 96),Z194,Z194⟩,⟨Z1164,Z6028,Z1164,Z1164⟩,⟨(R (R u104 Z2097 104) u112 112),Z7191,(R (R u104 Z2097 104) u112 112),(R (R u104 Z2097 104) u112 112)⟩,(R u124 (R u92 Z3094 92) 124)⟩,⟨⟨(R u104 Z383 104),(R (R Z5015 u32 32) u96 96),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u92 Z1345 92),Z6358,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u45 Z2312 45),Z7489,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3337⟩,⟨⟨(R u109 Z663 109),(R (R Z5248 u32 32) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1538,Z6682,Z1538,Z1538⟩,⟨(R u49 Z2531 49),Z7686,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1090 u87 87),(R (R Z5671 u32 32) u96 96),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1887,Z6950,Z1887,Z1887⟩,Z2849⟩,⟨⟨Z261,(R (R (R Z4574 u32 32) u96 96) u120 120),Z261,Z261⟩,⟨Z1217,Z6094,Z1217,Z1217⟩,⟨Z2201,Z7247,Z2201,Z2201⟩,(R u109 Z3150 109)⟩,⟨⟨Z455,(R (R (R Z5083 u78 78) u84 84) u112 112),Z455,Z455⟩,⟨(R u92 Z1387 92),Z6418,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2331 45),Z7521,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3432⟩,⟨⟨(R Z775 u80 80),(R (R (R Z5342 u32 32) u84 84) u96 96),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1587,Z6734,Z1587,Z1587⟩,⟨(R u113 Z2602 113),Z7789,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3978 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1121 u54 54),(R (R Z5767 u32 32) u96 96),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R Z1969 u40 40) u54 54),Z7001,(R (R Z1969 u40 40) u54 54),(R (R Z1969 u40 40) u54 54)⟩,Z2952⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4758 u32 32) u78 78) u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1279,Z6186,Z1279,Z1279⟩,⟨(R u107 Z2227 107),Z7409,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u118 Z3202 118)⟩,⟨⟨(R Z506 u78 78),(R (R (R Z5128 u32 32) u78 78) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1467,Z6482,Z1467,Z1467⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7571,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3493⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5399 u84 84) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6793,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2651,Z3680⟩⟩,⟨⟨⟨Z162,(R Z4168 u78 78),Z162,Z162⟩,⟨Z1142,Z5958,Z1142,Z1142⟩,⟨(R Z2021 u40 40),Z7077,(R Z2021 u40 40),(R Z2021 u40 40)⟩,Z2997⟩,⟨⟨(R Z347 u87 87),(R (R (R Z4863 u32 32) u96 96) u112 112),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1317,Z6308,Z1317,Z1317⟩,⟨(R u43 Z2246 43),Z7442,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3260⟩,⟨⟨Z565,(R Z5172 u78 78),Z565,Z565⟩,⟨Z1507,Z6532,Z1507,Z1507⟩,⟨(R u113 Z2510 113),Z7634,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3524⟩,⟨⟨Z934,(R (R (R Z5511 u32 32) u87 87) u96 96),Z934,Z934⟩,⟨Z1780,Z6824,Z1780,Z1780⟩,(R u113 Z2720 113),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1014 u28 28),(R (R (R Z5613 u32 32) u96 96) u120 120),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u104 Z1869 104),Z6896,(R u104 Z1869 104),(R u104 Z1869 104)⟩,Z2807⟩,⟨⟨(R u1 Z206 1),(R (R Z4516 u32 32) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1168,Z6046,Z1168,Z1168⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7201,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u124 Z3099 124)⟩,⟨⟨Z391,(R (R Z5020 u32 32) u96 96),Z391,Z391⟩,⟨(R u92 Z1349 92),Z6374,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 Z2316 109),Z7500,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3357⟩,⟨⟨(R u16 Z683 16),(R (R Z5270 u32 32) u96 96),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1552,Z6706,Z1552,Z1552⟩,⟨(R u113 Z2551 113),Z7702,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,(R (R Z5711 u32 32) u96 96),Z1095,Z1095⟩,⟨Z1913,Z6962,Z1913,Z1913⟩,(R (R Z2863 u40 40) u54 54)⟩,⟨⟨Z269,(R (R Z4586 u32 32) u96 96),Z269,Z269⟩,⟨Z1224,Z6114,Z1224,Z1224⟩,⟨Z2205,Z7264,Z2205,Z2205⟩,Z3177⟩,⟨⟨Z472,(R (R Z5088 u78 78) u87 87),Z472,Z472⟩,⟨(R u92 Z1392 92),Z6442,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u45 Z2335 45),Z7536,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3451⟩,⟨⟨(R u16 Z781 16),(R (R (R Z5363 u32 32) u84 84) u96 96),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1591,Z6747,Z1591,Z1591⟩,⟨(R u113 Z2612 113),Z7816,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4010 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1126,(R (R Z5773 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u118 (R u104 Z1981 104) 118),Z7007,(R u118 (R u104 Z1981 104) 118),(R u118 (R u104 Z1981 104) 118)⟩,Z2971⟩,⟨⟨Z310,(R (R Z4774 u32 32) u96 96),Z310,Z310⟩,⟨Z1293,Z6214,Z1293,Z1293⟩,⟨(R u107 Z2232 107),Z7415,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3220⟩,⟨⟨(R Z510 u78 78),(R Z5142 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1484,Z6492,Z1484,Z1484⟩,⟨(R Z2456 u40 40),Z7587,(R Z2456 u40 40),(R Z2456 u40 40)⟩,Z3500⟩,⟨⟨Z883,(R (R (R Z5421 u32 32) u87 87) u96 96),Z883,Z883⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6801,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u124 Z2662 124),Z3686⟩⟩,⟨⟨⟨Z167,(R (R Z4216 u32 32) u96 96),Z167,Z167⟩,⟨Z1152,Z5974,Z1152,Z1152⟩,⟨(R u104 Z2028 104),Z7098,(R u104 Z2028 104),(R u104 Z2028 104)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z353,(R (R (R Z4911 u32 32) u78 78) u96 96),Z353,Z353⟩,⟨Z1327,Z6322,Z1327,Z1327⟩,⟨(R u107 Z2270 107),Z7456,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3264⟩,⟨⟨(R u92 Z599 92),(R Z5182 u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1516,Z6590,Z1516,Z1516⟩,⟨(R u113 Z2514 113),Z7652,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3533⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R (R Z5543 u32 32) u87 87) u96 96),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u43 Z1789 43),Z6830,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u118 Z2769 118),Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z992,(R (R (R Z5549 u32 32) u87 87) u96 96),Z992,Z992⟩,⟨(R u107 Z1827 107),Z6853,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u118 Z2780 118)⟩,⟨⟨Z182,(R (R Z4330 u32 32) u96 96),Z182,Z182⟩,⟨Z1157,Z5986,Z1157,Z1157⟩,⟨Z2041,Z7119,Z2041,Z2041⟩,(R u107 Z3044 107)⟩,⟨⟨Z359,(R (R (R Z4969 u32 32) u87 87) u96 96),Z359,Z359⟩,⟨(R u92 Z1335 92),Z6344,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7469,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R u124 Z3291 124)⟩,⟨⟨Z618,(R (R Z5189 u78 78) u120 120),Z618,Z618⟩,⟨Z1525,Z6610,Z1525,Z1525⟩,⟨(R u113 Z2520 113),Z7659,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3831,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1064,(R (R Z5663 u32 32) u96 96),Z1064,Z1064⟩,⟨(R u104 Z1876 104),Z6932,(R u104 Z1876 104),(R u104 Z1876 104)⟩,(R Z2834 u120 120)⟩,⟨⟨(R u65 Z227 65),(R (R Z4562 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1202,Z6058,Z1202,Z1202⟩,⟨Z2155,Z7215,Z2155,Z2155⟩,(R u109 Z3134 109)⟩,⟨⟨Z406,(R Z5067 u78 78),Z406,Z406⟩,⟨Z1371,Z6398,Z1371,Z1371⟩,⟨(R u109 Z2324 109),Z7507,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3376⟩,⟨⟨(R u16 Z732 16),(R (R Z5276 u32 32) u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1569 u78 78) u96 96),Z6717,(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u113 Z2556 113),Z7731,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1101,(R Z5745 u112 112),Z1101,Z1101⟩,⟨Z1939,Z6973,Z1939,Z1939⟩,(R u49 Z2902 49)⟩,⟨⟨Z277,(R Z4704 u112 112),Z277,Z277⟩,⟨(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120),Z6142,(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120)⟩,⟨(R u43 Z2214 43),Z7292,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u118 Z3189 118)⟩,⟨⟨Z485,(R (R (R Z5110 u78 78) u87 87) u112 112),Z485,Z485⟩,⟨Z1412,Z6460,Z1412,Z1412⟩,⟨(R u109 Z2360 109),Z7559,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3458⟩,⟨⟨(R u16 Z792 16),(R (R (R (R Z5377 u32 32) u84 84) u96 96) u112 112),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1617,Z6781,Z1617,Z1617⟩,Z2626,Z3654⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4084 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1132,(R (R (R (R Z5779 u32 32) u96 96) u112 112) u120 120),Z1132,Z1132⟩,⟨(R u118 Z1988 118),Z7035,(R u118 Z1988 118),(R u118 Z1988 118)⟩,(R u124 Z2984 124)⟩,⟨⟨Z328,(R (R Z4828 u32 32) u96 96),Z328,Z328⟩,⟨Z1306,Z6294,Z1306,Z1306⟩,⟨(R u107 Z2238 107),Z7427,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3237⟩,⟨⟨(R u107 Z545 107),(R (R (R Z5151 u32 32) u78 78) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1495,Z6502,Z1495,Z1495⟩,⟨(R u49 Z2495 49),Z7604,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3512⟩,⟨⟨Z908,(R (R Z5464 u32 32) u96 96),Z908,Z908⟩,⟨Z1756,Z6810,Z1756,Z1756⟩,(R u49 Z2700 49),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3771,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,(R (R Z5598 u32 32) u96 96),Z999,Z999⟩,⟨Z1853,Z6862,Z1853,Z1853⟩,(R (R u118 Z2784 118) u120 120)⟩,⟨⟨(R Z191 u84 84),(R (R (R Z4384 u32 32) u87 87) u96 96),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1161,Z6012,Z1161,Z1161⟩,⟨(R u104 Z2082 104),Z7144,(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨(R u16 Z367 16),(R (R Z5012 u32 32) u96 96),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1342,Z6348,Z1342,Z1342⟩,⟨(R u45 Z2309 45),Z7482,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3322⟩,⟨⟨(R u109 Z657 109),(R (R Z5212 u32 32) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1529,Z6634,Z1529,Z1529⟩,⟨(R u49 Z2525 49),Z7672,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3848,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,(R (R (R Z5667 u32 32) u96 96) u112 112),Z1076,Z1076⟩,⟨(R u104 Z1881 104),Z6941,(R u104 Z1881 104),(R u104 Z1881 104)⟩,(R (R Z2838 u87 87) u120 120)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4569 u32 32) u96 96) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1208,Z6072,Z1208,Z1208⟩,⟨Z2178,Z7237,Z2178,Z2178⟩,(R u109 Z3143 109)⟩,⟨⟨(R u65 Z440 65),(R (R Z5077 u78 78) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1383 u28 28),Z6406,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2328 109),Z7513,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3415⟩,⟨⟨(R Z772 u80 80),(R (R Z5333 u84 84) u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1584,Z6726,Z1584,Z1584⟩,⟨(R u49 Z2576 49),Z7777,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1109,(R (R Z5762 u32 32) u96 96),Z1109,Z1109⟩,⟨(R (R Z1966 u40 40) u54 54),Z6979,(R (R Z1966 u40 40) u54 54),(R (R Z1966 u40 40) u54 54)⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z294 u78 78),(R (R Z4754 u78 78) u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1267,Z6174,Z1267,Z1267⟩,⟨(R u43 Z2224 43),Z7402,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u118 Z3199 118)⟩,⟨⟨Z500,(R (R (R Z5117 u32 32) u78 78) u96 96),Z500,Z500⟩,⟨(R u124 (R u92 Z1455 92) 124),Z6473,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7566,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5384 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1622 u87 87) u96 96),Z6790,(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,Z2647,Z3672⟩⟩,⟨⟨⟨Z141,(R (R (R Z4151 u32 32) u78 78) u96 96),Z141,Z141⟩,⟨(R u118 Z1139 118),(R (R (R Z5785 u32 32) u96 96) u120 120),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R Z2017 u40 40),Z7069,(R Z2017 u40 40),(R Z2017 u40 40)⟩,(R u124 Z2988 124)⟩,⟨⟨Z335,(R (R Z4860 u32 32) u96 96),Z335,Z335⟩,⟨Z1314,Z6302,Z1314,Z1314⟩,⟨Z2242,Z7433,Z2242,Z2242⟩,Z3252⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5156 u32 32) u78 78) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1500,Z6526,Z1500,Z1500⟩,⟨(R u113 Z2507 113),Z7626,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3519⟩,⟨⟨(R Z931 u84 84),(R (R (R Z5469 u32 32) u96 96) u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1774,Z6818,Z1774,Z1774⟩,(R u118 (R u113 Z2714 113) 118),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1008,(R (R Z5610 u32 32) u96 96),Z1008,Z1008⟩,⟨(R Z1863 u40 40),Z6883,(R Z1863 u40 40),(R Z1863 u40 40)⟩,Z2795⟩,⟨⟨(R u1 Z195 1),(R (R Z4474 u32 32) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1165,Z6034,Z1165,Z1165⟩,⟨(R (R (R u104 Z2099 104) u112 112) u120 120),Z7193,(R (R (R u104 Z2099 104) u112 112) u120 120),(R (R (R u104 Z2099 104) u112 112) u120 120)⟩,(R u124 (R u92 Z3096 92) 124)⟩,⟨⟨Z385,(R (R (R Z5016 u32 32) u96 96) u112 112),Z385,Z385⟩,⟨(R u92 Z1346 92),Z6366,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u109 Z2313 109),Z7492,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3351⟩,⟨⟨(R u109 Z664 109),(R (R Z5258 u32 32) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1539,Z6686,Z1539,Z1539⟩,⟨(R u49 Z2532 49),Z7687,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1091 u87 87),(R (R Z5708 u32 32) u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1890,Z6954,Z1890,Z1890⟩,Z2858⟩,⟨⟨Z262,(R (R (R Z4576 u32 32) u96 96) u120 120),Z262,Z262⟩,⟨Z1220,Z6098,Z1220,Z1220⟩,⟨Z2202,Z7257,Z2202,Z2202⟩,(R u109 Z3151 109)⟩,⟨⟨Z459,(R (R (R Z5084 u78 78) u84 84) u120 120),Z459,Z459⟩,⟨(R u92 Z1388 92),Z6422,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2332 45),Z7531,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3433⟩,⟨⟨Z776,(R Z5343 u84 84),Z776,Z776⟩,⟨Z1588,Z6736,Z1588,Z1588⟩,⟨(R u113 Z2603 113),Z7790,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3980 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1122,(R (R Z5768 u32 32) u96 96),Z1122,Z1122⟩,⟨(R u118 (R u104 Z1972 104) 118),Z7002,(R u118 (R u104 Z1972 104) 118),(R u118 (R u104 Z1972 104) 118)⟩,Z2963⟩,⟨⟨(R Z298 u78 78),(R (R Z4764 u78 78) u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1281,Z6190,Z1281,Z1281⟩,⟨(R u107 Z2228 107),Z7410,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u118 Z3204 118)⟩,⟨⟨(R Z507 u78 78),(R (R Z5133 u78 78) u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1468,Z6486,Z1468,Z1468⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7573,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5402 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6794,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R Z2652 u60 60),Z3682⟩⟩,⟨⟨⟨Z163,(R (R Z4172 u78 78) u112 112),Z163,Z163⟩,⟨Z1149,Z5962,Z1149,Z1149⟩,⟨Z2022,Z7086,Z2022,Z2022⟩,(R u43 Z3018 43)⟩,⟨⟨Z348,(R (R (R Z4864 u32 32) u96 96) u120 120),Z348,Z348⟩,⟨Z1324,Z6314,Z1324,Z1324⟩,⟨(R u43 Z2247 43),Z7443,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3261⟩,⟨⟨(R u16 Z576 16),(R (R Z5173 u78 78) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1513,Z6570,Z1513,Z1513⟩,⟨(R u113 Z2511 113),Z7638,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3525⟩,⟨⟨Z941,(R (R (R Z5522 u32 32) u87 87) u96 96),Z941,Z941⟩,⟨Z1781,Z6826,Z1781,Z1781⟩,(R u113 Z2725 113),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3827,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1015 u28 28),(R (R Z5615 u32 32) u96 96),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u104 Z1870 104),Z6900,(R u104 Z1870 104),(R u104 Z1870 104)⟩,Z2809⟩,⟨⟨(R u1 Z213 1),(R (R Z4554 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1170,Z6050,Z1170,Z1170⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7203,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3105⟩,⟨⟨(R u104 Z392 104),Z5023,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1352,Z6382,Z1352,Z1352⟩,⟨(R u109 Z2317 109),Z7501,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3359⟩,⟨⟨(R u16 Z685 16),(R (R Z5271 u32 32) u96 96),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1554,Z6708,Z1554,Z1554⟩,⟨(R u113 Z2552 113),Z7703,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1096,(R (R (R Z5712 u32 32) u96 96) u112 112),Z1096,Z1096⟩,⟨(R u109 Z1918 109),Z6963,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R (R Z2864 u40 40) u54 54)⟩,⟨⟨Z270,(R (R Z4588 u32 32) u96 96),Z270,Z270⟩,⟨(R Z1227 u32 32),Z6118,(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨Z2206,Z7271,Z2206,Z2206⟩,(R Z3179 u54 54)⟩,⟨⟨Z475,(R Z5089 u78 78),Z475,Z475⟩,⟨(R u92 Z1394 92),Z6446,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2336 45),Z7537,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3452⟩,⟨⟨(R u16 Z784 16),(R (R (R Z5373 u32 32) u84 84) u96 96),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1592,Z6752,Z1592,Z1592⟩,⟨(R u113 Z2613 113),Z7817,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4012 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1127,(R (R (R Z5774 u32 32) u96 96) u112 112),Z1127,Z1127⟩,⟨(R u104 Z1982 104),Z7008,(R u104 Z1982 104),(R u104 Z1982 104)⟩,(R Z2972 u60 60)⟩,⟨⟨Z320,(R (R (R Z4789 u32 32) u84 84) u96 96),Z320,Z320⟩,⟨Z1301,Z6222,Z1301,Z1301⟩,⟨(R u107 Z2233 107),Z7418,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3232⟩,⟨⟨(R Z511 u78 78),(R (R Z5143 u78 78) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1489,Z6497,Z1489,Z1489⟩,⟨(R u49 Z2490 49),Z7597,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3501⟩,⟨⟨Z894,(R (R Z5433 u32 32) u96 96),Z894,Z894⟩,⟨Z1731,Z6803,Z1731,Z1731⟩,(R u124 Z2668 124),Z3688⟩⟩,⟨⟨⟨Z172,(R (R Z4259 u84 84) u87 87),Z172,Z172⟩,⟨Z1153,Z5976,Z1153,Z1153⟩,⟨(R u104 Z2029 104),Z7102,(R u104 Z2029 104),(R u104 Z2029 104)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨Z354,(R Z4915 u78 78),Z354,Z354⟩,⟨(R Z1328 u28 28),Z6330,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7458,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3266⟩,⟨⟨(R u92 Z605 92),(R (R (R Z5183 u78 78) u112 112) u120 120),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1517,Z6594,Z1517,Z1517⟩,⟨(R u113 Z2515 113),Z7653,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3536⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R (R Z5544 u32 32) u87 87) u96 96),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u43 Z1792 43),Z6834,(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u118 Z2770 118),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3764,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z993,(R (R (R Z5550 u32 32) u87 87) u96 96),Z993,Z993⟩,⟨(R u107 Z1828 107),Z6854,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R (R u118 Z2781 118) u120 120)⟩,⟨⟨Z185,(R (R Z4332 u32 32) u96 96),Z185,Z185⟩,⟨Z1158,Z5994,Z1158,Z1158⟩,⟨Z2048,Z7137,Z2048,Z2048⟩,(R u107 Z3045 107)⟩,⟨⟨(R u16 Z361 16),(R (R Z4981 u32 32) u96 96),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u92 Z1336 92),Z6345,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u45 Z2299 45),Z7473,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u45 Z622 45),(R Z5192 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1526,Z6618,Z1526,Z1526⟩,⟨(R u113 Z2521 113),Z7664,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3832,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1065,(R (R Z5664 u32 32) u96 96),Z1065,Z1065⟩,⟨Z1877,Z6933,Z1877,Z1877⟩,(R (R Z2835 u87 87) u120 120)⟩,⟨⟨(R u65 Z232 65),(R (R Z4564 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1204,Z6066,Z1204,Z1204⟩,⟨Z2175,Z7226,Z2175,Z2175⟩,(R u109 Z3137 109)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5074 u78 78) u84 84) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1377,Z6400,Z1377,Z1377⟩,⟨(R u109 Z2325 109),Z7509,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3378⟩,⟨⟨Z750,(R (R (R Z5317 u32 32) u84 84) u96 96),Z750,Z750⟩,⟨(R (R Z1571 u78 78) u96 96),Z6718,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u113 Z2557 113),Z7732,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,(R (R Z5755 u32 32) u96 96),Z1103,Z1103⟩,⟨Z1943,Z6974,Z1943,Z1943⟩,(R u113 Z2921 113)⟩,⟨⟨Z285,(R (R Z4741 u32 32) u96 96),Z285,Z285⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),Z6158,(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨(R u43 Z2216 43),Z7398,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u118 Z3193 118)⟩,⟨⟨Z489,(R (R Z5113 u78 78) u87 87),Z489,Z489⟩,⟨(R u92 Z1442 92),Z6462,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 Z2361 109),Z7560,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3464⟩,⟨⟨(R u16 Z795 16),(R (R (R (R Z5378 u32 32) u84 84) u96 96) u120 120),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R (R Z1619 u87 87) u96 96),Z6782,(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,Z2628,Z3658⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4148 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u118 Z1134 118),(R (R (R Z5781 u32 32) u96 96) u112 112),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1989 118),Z7036,(R u118 Z1989 118),(R u118 Z1989 118)⟩,(R u124 Z2985 124)⟩,⟨⟨Z330,(R (R Z4839 u32 32) u96 96),Z330,Z330⟩,⟨Z1307,Z6296,Z1307,Z1307⟩,⟨(R u107 Z2239 107),Z7429,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3239⟩,⟨⟨(R u107 Z547 107),(R (R (R (R Z5152 u32 32) u78 78) u96 96) u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1496,Z6506,Z1496,Z1496⟩,⟨(R u49 Z2499 49),Z7611,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3514⟩,⟨⟨Z926,(R (R Z5466 u32 32) u96 96),Z926,Z926⟩,⟨Z1768,Z6813,Z1768,Z1768⟩,(R u118 (R u113 Z2708 113) 118),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1001,(R Z5603 u112 112),Z1001,Z1001⟩,⟨(R Z1858 u40 40),Z6875,(R Z1858 u40 40),(R Z1858 u40 40)⟩,(R (R u118 Z2786 118) u120 120)⟩,⟨⟨(R Z192 u84 84),(R (R Z4408 u87 87) u120 120),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1162,Z6022,Z1162,Z1162⟩,⟨(R u104 Z2088 104),Z7188,(R u104 Z2088 104),(R u104 Z2088 104)⟩,(R u124 (R u92 Z3091 92) 124)⟩,⟨⟨(R u16 Z370 16),(R (R Z5013 u32 32) u96 96),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1343,Z6350,Z1343,Z1343⟩,⟨(R u45 Z2310 45),Z7487,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3325⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5225 u32 32) u87 87) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1536,Z6650,Z1536,Z1536⟩,⟨(R u49 Z2526 49),Z7680,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,(R (R (R Z5668 u32 32) u96 96) u120 120),Z1077,Z1077⟩,⟨(R u104 Z1882 104),Z6945,(R u104 Z1882 104),(R u104 Z1882 104)⟩,Z2845⟩,⟨⟨Z244,(R (R (R Z4570 u32 32) u96 96) u112 112),Z244,Z244⟩,⟨Z1211,Z6074,Z1211,Z1211⟩,⟨Z2180,Z7239,Z2180,Z2180⟩,(R u109 Z3145 109)⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z5078 u32 32) u78 78) u84 84) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1384 u28 28),Z6414,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2329,Z7514,Z2329,Z2329⟩,Z3417⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5336 u84 84) u87 87) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1585,Z6730,Z1585,Z1585⟩,⟨(R u49 Z2579 49),Z7781,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3602⟩⟩,⟨⟨⟨Z87,Z3886,Z87,Z87⟩,⟨Z1112,(R (R (R Z5763 u32 32) u96 96) u112 112),Z1112,Z1112⟩,⟨(R (R Z1967 u40 40) u54 54),Z6981,(R (R Z1967 u40 40) u54 54),(R (R Z1967 u40 40) u54 54)⟩,Z2942⟩,⟨⟨(R Z295 u78 78),(R Z4756 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1276,Z6178,Z1276,Z1276⟩,⟨(R u43 Z2225 43),Z7406,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3200⟩,⟨⟨Z501,(R (R Z5122 u78 78) u112 112),Z501,Z501⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),Z6474,(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7569,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5386 u84 84) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1623 u87 87) u96 96),Z6791,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,(R Z2649 u60 60),Z3675⟩⟩,⟨⟨⟨Z160,(R (R (R Z4152 u32 32) u78 78) u96 96),Z160,Z160⟩,⟨(R u118 Z1140 118),(R (R Z5788 u32 32) u96 96),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z2018 u40 40),Z7070,(R Z2018 u40 40),(R Z2018 u40 40)⟩,Z2989⟩,⟨⟨Z341,(R (R Z4861 u32 32) u96 96),Z341,Z341⟩,⟨Z1315,Z6304,Z1315,Z1315⟩,⟨(R u43 Z2243 43),Z7435,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3255⟩,⟨⟨(R u107 Z557 107),(R Z5159 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1503,Z6528,Z1503,Z1503⟩,⟨(R u113 Z2508 113),Z7631,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3521⟩,⟨⟨(R Z932 u84 84),(R (R Z5471 u32 32) u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1775,Z6820,Z1775,Z1775⟩,(R u113 Z2718 113),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1011 u28 28),(R (R Z5611 u32 32) u96 96),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R u104 Z1864 104),Z6889,(R u104 Z1864 104),(R u104 Z1864 104)⟩,Z2796⟩,⟨⟨(R u1 Z199 1),(R (R Z4476 u32 32) u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1166,Z6042,Z1166,Z1166⟩,⟨(R (R (R u104 Z2100 104) u112 112) u120 120),Z7197,(R (R (R u104 Z2100 104) u112 112) u120 120),(R (R (R u104 Z2100 104) u112 112) u120 120)⟩,(R u124 (R u92 Z3097 92) 124)⟩,⟨⟨(R u104 Z386 104),(R (R (R Z5017 u32 32) u96 96) u120 120),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u92 Z1347 92),Z6368,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 Z2314 109),Z7493,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3352⟩,⟨⟨(R u16 Z674 16),(R (R Z5268 u32 32) u96 96),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R Z1540 u32 32),Z6688,(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7697,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1093,(R (R Z5709 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u45 Z1892 45),Z6958,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R Z2861 u40 40) u54 54)⟩,⟨⟨Z267,(R (R Z4582 u32 32) u96 96),Z267,Z267⟩,⟨(R Z1222 u32 32),Z6102,(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨Z2203,Z7260,Z2203,Z2203⟩,Z3158⟩,⟨⟨Z469,(R (R Z5086 u78 78) u84 84),Z469,Z469⟩,⟨(R u92 Z1389 92),Z6430,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2333 45),Z7532,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3436⟩,⟨⟨(R u16 Z778 16),(R Z5346 u84 84),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1589,Z6739,Z1589,Z1589⟩,⟨(R u113 Z2604 113),Z7795,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3984,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1124,(R (R (R Z5769 u32 32) u96 96) u112 112),Z1124,Z1124⟩,⟨(R u118 Z1975 118),Z7004,(R u118 Z1975 118),(R u118 Z1975 118)⟩,Z2965⟩,⟨⟨(R Z299 u78 78),(R Z4767 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1287,Z6198,Z1287,Z1287⟩,⟨(R u107 Z2229 107),Z7411,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3207⟩,⟨⟨(R Z508 u78 78),(R Z5136 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1471,Z6488,Z1471,Z1471⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7577,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5404 u84 84) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6795,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2653 u60 60),Z3683⟩⟩,⟨⟨⟨Z164,(R Z4184 u78 78),Z164,Z164⟩,⟨Z1150,Z5970,Z1150,Z1150⟩,⟨(R u104 Z2025 104),Z7090,(R u104 Z2025 104),(R u104 Z2025 104)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R Z349 u87 87),(R (R Z4866 u32 32) u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1325,Z6316,Z1325,Z1325⟩,⟨(R u43 Z2249 43),Z7453,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3262⟩,⟨⟨(R Z589 u28 28),(R Z5177 u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1514,Z6574,Z1514,Z1514⟩,⟨(R u113 Z2512 113),Z7641,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3528⟩,⟨⟨Z959,(R (R (R Z5532 u32 32) u87 87) u96 96),Z959,Z959⟩,⟨Z1782,Z6827,Z1782,Z1782⟩,(R u113 Z2726 113),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3828,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1042,(R (R Z5616 u32 32) u96 96),Z1042,Z1042⟩,⟨Z1873,Z6908,Z1873,Z1873⟩,Z2810⟩,⟨⟨(R u65 Z221 65),(R (R Z4556 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1173,Z6052,Z1173,Z1173⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7204,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u104 Z395 104),(R (R Z5057 u78 78) u84 84),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1353,Z6384,Z1353,Z1353⟩,⟨(R u109 Z2318 109),Z7503,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3372⟩,⟨⟨Z688,(R (R (R Z5272 u32 32) u96 96) u112 112),Z688,Z688⟩,⟨Z1563,Z6710,Z1563,Z1563⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7704,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1097,(R (R (R Z5713 u32 32) u96 96) u120 120),Z1097,Z1097⟩,⟨(R u109 Z1925 109),Z6966,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2865 u40 40)⟩,⟨⟨Z272,Z4600,Z272,Z272⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),Z6126,(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,⟨(R u43 Z2210 43),Z7285,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3181⟩,⟨⟨Z478,(R (R (R Z5092 u32 32) u78 78) u96 96),Z478,Z478⟩,⟨(R u92 Z1395 92),Z6450,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2337 45),Z7538,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3454⟩,⟨⟨(R u16 Z786 16),(R (R (R Z5374 u32 32) u84 84) u96 96),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1610,Z6755,Z1610,Z1610⟩,⟨(R u113 Z2614 113),Z7831,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4068 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u118 Z1128 118),(R (R (R Z5775 u32 32) u96 96) u120 120),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u118 (R u104 Z1983 104) 118),Z7015,(R u118 (R u104 Z1983 104) 118),(R u118 (R u104 Z1983 104) 118)⟩,(R u124 Z2973 124)⟩,⟨⟨Z321,(R Z4799 u87 87),Z321,Z321⟩,⟨Z1302,Z6226,Z1302,Z1302⟩,⟨(R u107 Z2234 107),Z7422,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3234⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5148 u32 32) u78 78) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1490,Z6498,Z1490,Z1490⟩,⟨(R u49 Z2491 49),Z7598,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3505⟩,⟨⟨Z904,Z5443,Z904,Z904⟩,⟨Z1742,Z6805,Z1742,Z1742⟩,(R (R Z2677 u84 84) u120 120),Z3707⟩⟩,⟨⟨⟨Z176,(R Z4262 u84 84),Z176,Z176⟩,⟨Z1154,Z5978,Z1154,Z1154⟩,⟨(R u104 Z2032 104),Z7109,(R u104 Z2032 104),(R u104 Z2032 104)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u16 Z355 16),(R (R Z4927 u32 32) u96 96),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1330 u28 28),Z6332,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u107 Z2272 107),Z7459,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3267⟩,⟨⟨(R u92 Z607 92),(R (R Z5185 u78 78) u112 112),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1518,Z6596,Z1518,Z1518⟩,⟨(R u113 Z2516 113),Z7655,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3539⟩,⟨⟨(R Z986 u84 84),(R (R (R Z5545 u32 32) u87 87) u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u107 Z1815 107),Z6837,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u118 Z2777 118),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z995,(R (R Z5583 u87 87) u120 120),Z995,Z995⟩,⟨Z1833,Z6855,Z1833,Z1833⟩,(R (R u118 Z2782 118) u120 120)⟩,⟨⟨(R Z188 u84 84),(R Z4376 u87 87),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1159,Z6002,Z1159,Z1159⟩,⟨(R u104 Z2076 104),Z7140,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u124 (R u92 Z3082 92) 124)⟩,⟨⟨(R u16 Z364 16),(R (R Z4992 u32 32) u96 96),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u92 Z1337 92),Z6346,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u45 Z2300 45),Z7480,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3319⟩,⟨⟨(R u45 Z628 45),(R (R Z5194 u84 84) u87 87),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1527,Z6620,Z1527,Z1527⟩,⟨Z2522,Z7666,Z2522,Z2522⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3845,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1067,(R (R Z5665 u32 32) u96 96),Z1067,Z1067⟩,⟨Z1879,Z6934,Z1879,Z1879⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨(R u65 Z233 65),(R (R Z4566 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1205,Z6068,Z1205,Z1205⟩,⟨Z2176,Z7229,Z2176,Z2176⟩,(R u109 Z3139 109)⟩,⟨⟨(R u65 Z434 65),(R (R Z5075 u78 78) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1381 u28 28),Z6402,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2326 109),Z7510,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3382⟩,⟨⟨Z764,(R (R Z5328 u84 84) u87 87),Z764,Z764⟩,⟨Z1572,Z6719,Z1572,Z1572⟩,⟨(R u113 Z2558 113),Z7773,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1106,(R (R (R Z5756 u32 32) u96 96) u112 112),Z1106,Z1106⟩,⟨Z1950,Z6975,Z1950,Z1950⟩,(R u113 Z2928 113)⟩,⟨⟨Z286,(R (R Z4752 u78 78) u84 84),Z286,Z286⟩,⟨Z1254,Z6162,Z1254,Z1254⟩,⟨(R u43 Z2222 43),Z7399,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u118 Z3195 118)⟩,⟨⟨Z495,(R (R Z5114 u78 78) u87 87),Z495,Z495⟩,⟨(R u124 (R u92 Z1443 92) 124),Z6464,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u109 Z2363 109),Z7564,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3465⟩,⟨⟨(R (R u16 Z798 16) u32 32),(R (R (R Z5380 u32 32) u84 84) u96 96),(R (R u16 Z798 16) u32 32),(R (R u16 Z798 16) u32 32)⟩,⟨(R (R Z1620 u87 87) u96 96),Z6784,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,Z2635,Z3665⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4149 u32 32) u78 78) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u118 Z1136 118),(R (R (R Z5782 u32 32) u96 96) u112 112),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z1996,Z7041,Z1996,Z1996⟩,(R u124 Z2986 124)⟩,⟨⟨Z331,(R (R Z4849 u32 32) u96 96),Z331,Z331⟩,⟨Z1312,Z6298,Z1312,Z1312⟩,⟨(R u107 Z2240 107),Z7431,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3241⟩,⟨⟨(R u107 Z548 107),(R (R (R (R Z5153 u32 32) u78 78) u96 96) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1498,Z6514,Z1498,Z1498⟩,⟨(R u49 Z2505 49),Z7613,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3515⟩,⟨⟨Z927,(R (R Z5467 u32 32) u96 96),Z927,Z927⟩,⟨Z1771,Z6815,Z1771,Z1771⟩,(R u118 (R u113 Z2712 113) 118),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3795,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1002,(R (R Z5608 u32 32) u96 96),Z1002,Z1002⟩,⟨Z1861,Z6876,Z1861,Z1861⟩,Z2787⟩,⟨⟨(R Z193 u84 84),(R (R Z4430 u32 32) u96 96),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1163,Z6026,Z1163,Z1163⟩,⟨(R (R (R u104 Z2096 104) u112 112) u120 120),Z7190,(R (R (R u104 Z2096 104) u112 112) u120 120),(R (R (R u104 Z2096 104) u112 112) u120 120)⟩,(R u124 (R u92 Z3093 92) 124)⟩,⟨⟨Z380,(R (R Z5014 u32 32) u96 96),Z380,Z380⟩,⟨(R u92 Z1344 92),Z6354,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u45 Z2311 45),Z7488,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3326⟩,⟨⟨(R u109 Z660 109),(R (R Z5237 u32 32) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1537,Z6652,Z1537,Z1537⟩,⟨(R u49 Z2530 49),Z7681,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1089 u87 87),(R (R Z5670 u32 32) u96 96),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1883,Z6947,Z1883,Z1883⟩,Z2847⟩,⟨⟨Z247,(R (R (R Z4572 u32 32) u96 96) u112 112),Z247,Z247⟩,⟨Z1214,Z6090,Z1214,Z1214⟩,⟨Z2200,Z7246,Z2200,Z2200⟩,(R u109 Z3147 109)⟩,⟨⟨(R u65 Z449 65),(R (R Z5079 u78 78) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1385 u28 28),Z6416,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2330 45),Z7517,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3418⟩,⟨⟨(R Z774 u80 80),(R (R Z5339 u84 84) u87 87),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1586,Z6733,Z1586,Z1586⟩,⟨(R u49 Z2588 49),Z7788,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3603⟩⟩,⟨⟨⟨Z88,Z3976,Z88,Z88⟩,⟨(R Z1119 u54 54),(R (R (R Z5764 u32 32) u96 96) u120 120),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R Z1968 u54 54),Z6991,(R Z1968 u54 54),(R Z1968 u54 54)⟩,Z2946⟩,⟨⟨Z296,(R Z4757 u78 78),Z296,Z296⟩,⟨Z1278,Z6182,Z1278,Z1278⟩,⟨(R u107 Z2226 107),Z7408,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u118 Z3201 118)⟩,⟨⟨Z505,(R Z5127 u78 78),Z505,Z505⟩,⟨Z1466,Z6476,Z1466,Z1466⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7570,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3491⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5393 u84 84) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1624 u87 87),Z6792,(R Z1624 u87 87),(R Z1624 u87 87)⟩,(R Z2650 u60 60),Z3677⟩⟩,⟨⟨⟨Z161,(R Z4166 u78 78),Z161,Z161⟩,⟨(R u118 Z1141 118),Z5954,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R Z2020 u40 40),Z7073,(R Z2020 u40 40),(R Z2020 u40 40)⟩,Z2991⟩,⟨⟨Z344,(R (R Z4862 u32 32) u96 96),Z344,Z344⟩,⟨Z1316,Z6306,Z1316,Z1316⟩,⟨(R u43 Z2244 43),Z7439,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3258⟩,⟨⟨(R u107 Z558 107),(R Z5166 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1506,Z6530,Z1506,Z1506⟩,⟨(R u113 Z2509 113),Z7632,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3522⟩,⟨⟨(R Z933 u84 84),(R (R Z5472 u32 32) u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1778,Z6821,Z1778,Z1778⟩,(R u113 Z2719 113),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3825,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1012,(R (R (R Z5612 u32 32) u96 96) u112 112),Z1012,Z1012⟩,⟨Z1866,Z6892,Z1866,Z1866⟩,Z2797⟩,⟨⟨(R u1 Z200 1),(R (R Z4514 u32 32) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1167,Z6044,Z1167,Z1167⟩,⟨(R (R (R u104 Z2101 104) u112 112) u120 120),Z7200,(R (R (R u104 Z2101 104) u112 112) u120 120),(R (R (R u104 Z2101 104) u112 112) u120 120)⟩,(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨(R u104 Z389 104),(R (R Z5019 u32 32) u96 96),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u92 Z1348 92),Z6370,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 Z2315 109),Z7496,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3353⟩,⟨⟨(R u16 Z682 16),(R (R Z5269 u32 32) u96 96),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1550,Z6702,Z1550,Z1550⟩,⟨(R u113 Z2550 113),Z7700,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1094 u87 87),(R (R Z5710 u32 32) u96 96),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u45 Z1899 45),Z6959,(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R Z2862 u54 54)⟩,⟨⟨Z268,(R (R Z4584 u32 32) u96 96),Z268,Z268⟩,⟨(R Z1223 u32 32),Z6110,(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨Z2204,Z7263,Z2204,Z2204⟩,Z3171⟩,⟨⟨Z471,(R (R Z5087 u78 78) u84 84),Z471,Z471⟩,⟨(R u92 Z1391 92),Z6438,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2334 45),Z7534,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3437⟩,⟨⟨(R u16 Z779 16),(R (R (R Z5353 u32 32) u84 84) u96 96),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1590,Z6743,Z1590,Z1590⟩,⟨(R u113 Z2605 113),Z7796,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4008,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u118 Z1125 118),(R (R (R Z5770 u32 32) u96 96) u120 120),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u118 Z1979 118),Z7006,(R u118 Z1979 118),(R u118 Z1979 118)⟩,(R Z2970 u60 60)⟩,⟨⟨Z300,(R Z4768 u84 84),Z300,Z300⟩,⟨Z1290,Z6202,Z1290,Z1290⟩,⟨(R u107 Z2230 107),Z7414,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3211⟩,⟨⟨Z509,(R (R (R Z5138 u32 32) u78 78) u96 96),Z509,Z509⟩,⟨Z1477,Z6490,Z1477,Z1477⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7579,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5414 u84 84) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6797,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R Z2654 u60 60),Z3684⟩⟩,⟨⟨⟨Z166,(R (R Z4214 u32 32) u96 96),Z166,Z166⟩,⟨Z1151,Z5972,Z1151,Z1151⟩,⟨(R u104 Z2026 104),Z7094,(R u104 Z2026 104),(R u104 Z2026 104)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R Z352 u87 87),(R (R Z4867 u32 32) u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1326,Z6318,Z1326,Z1326⟩,⟨(R u43 Z2251 43),Z7454,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3263⟩,⟨⟨(R u92 Z594 92),(R (R Z5178 u78 78) u112 112),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1515,Z6582,Z1515,Z1515⟩,⟨(R u113 Z2513 113),Z7642,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3531⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R (R Z5542 u32 32) u87 87) u96 96),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1784,Z6828,Z1784,Z1784⟩,(R u118 Z2768 118),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3829,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,(R Z5645 u112 112),Z1044,Z1044⟩,⟨(R u104 Z1874 104),Z6910,(R u104 Z1874 104),(R u104 Z1874 104)⟩,Z2827⟩,⟨⟨(R u65 Z225 65),(R (R Z4558 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1174,Z6054,Z1174,Z1174⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7206,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u104 Z398 104),(R (R Z5059 u78 78) u87 87),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1358,Z6390,Z1358,Z1358⟩,⟨(R u109 Z2322 109),Z7504,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3373⟩,⟨⟨Z696,(R (R (R Z5273 u32 32) u96 96) u120 120),Z696,Z696⟩,⟨(R (R Z1566 u78 78) u96 96),Z6712,(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7711,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1098,(R (R Z5715 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u109 Z1930 109),Z6968,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R (R Z2866 u40 40) u54 54)⟩,⟨⟨Z273,Z4616,Z273,Z273⟩,⟨(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120),Z6134,(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120)⟩,⟨(R u43 Z2212 43),Z7286,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3182 u54 54)⟩,⟨⟨Z480,(R Z5096 u78 78),Z480,Z480⟩,⟨Z1397,Z6452,Z1397,Z1397⟩,⟨(R u45 Z2338 45),Z7545,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3455⟩,⟨⟨(R u16 Z788 16),(R (R (R Z5375 u32 32) u84 84) u96 96),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1611,Z6779,Z1611,Z1611⟩,⟨(R u113 Z2616 113),Z7848,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4076,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u118 Z1130 118),(R (R Z5777 u32 32) u96 96),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u118 (R u104 Z1985 104) 118),Z7017,(R u118 (R u104 Z1985 104) 118),(R u118 (R u104 Z1985 104) 118)⟩,(R u124 Z2976 124)⟩,⟨⟨Z322,(R (R Z4803 u32 32) u96 96),Z322,Z322⟩,⟨Z1304,Z6230,Z1304,Z1304⟩,⟨(R u107 Z2235 107),Z7425,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3235⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5149 u32 32) u78 78) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1493,Z6499,Z1493,Z1493⟩,⟨(R u49 Z2492 49),Z7600,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3508⟩,⟨⟨Z906,(R (R Z5444 u32 32) u96 96),Z906,Z906⟩,⟨Z1754,Z6806,Z1754,Z1754⟩,Z2681,Z3708⟩⟩,⟨⟨⟨Z178,(R (R (R Z4274 u32 32) u84 84) u96 96),Z178,Z178⟩,⟨Z1155,Z5982,Z1155,Z1155⟩,⟨Z2035,Z7116,Z2035,Z2035⟩,(R u107 Z3041 107)⟩,⟨⟨Z356,(R (R (R Z4942 u32 32) u84 84) u96 96),Z356,Z356⟩,⟨(R Z1333 u28 28),Z6338,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7460,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3272⟩,⟨⟨(R u92 Z611 92),(R (R Z5186 u78 78) u112 112),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1519,Z6598,Z1519,Z1519⟩,⟨(R u113 Z2517 113),Z7657,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3540⟩,⟨⟨(R Z988 u87 87),(R (R (R (R Z5546 u32 32) u87 87) u96 96) u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1818 107),Z6838,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u118 Z2778 118),Z3761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26966 ok26966)
