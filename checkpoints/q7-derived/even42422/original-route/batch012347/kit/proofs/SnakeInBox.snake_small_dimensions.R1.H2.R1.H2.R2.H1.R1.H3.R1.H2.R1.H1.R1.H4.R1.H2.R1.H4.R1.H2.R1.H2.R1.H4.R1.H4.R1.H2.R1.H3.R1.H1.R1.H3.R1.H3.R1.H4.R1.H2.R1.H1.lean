import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)
private abbrev N := Store4.node
set_option maxRecDepth 524288 in
private def s21769 : Store4 := (N (N (N (N (N (L 4650039322884967428 8949220450527256 4650039322884967428 4650039322884967428) (L 31182112904 34403278886 31182112904 31182112904) (lf 8459670569720008) (lf 67492573)) (N (L 53288587 27690310686 53288587 53288587) (lf 32931932837) (lf 63051) (lf 200999)) (N (L 39660179 30113579066 39660179 39660179) (lf 17071673) (lf 8530729332999330) (lf 199029)) (N (L 12803069781130 14315162738700 12803069781130 12803069781130) (lf 5984586550283110412) (lf 34288819919) (lf 53577292))) (N (N (L 3412485 8951419473799192 3412485 3412485) (L 23264315532 34414305328 23264315532 23264315532) (lf 32939281045) (lf 34560929519)) (N (L 14038137640068 47274036 14038137640068 14038137640068) (lf 17068569) (lf 113245) (lf 215361)) (N (L 24333593221 28504533056 24333593221 24333593221) (lf 102083) (lf 61197991) (lf 42803216)) (N (L 25946308249 8388193296097294 25946308249 25946308249) (lf 27836386959) (lf 12955629021876304) (lf 10877012555792))) (N (N (L 3936775 13218315528220 3936775 3936775) (lf 31988468878) (lf 111315) (lf 34557248193)) (N (L 54337163 16520368414798 54337163 54337163) (lf 17205419664538) (lf 48671) (lf 216399)) (N (L 41758355 30118821966 41758355 41758355) (lf 27038279) (lf 29152843) (lf 14594742986782)) (N (L 22051 7331838297147412 22051 22051) (lf 13040393745) (lf 65922739) (lf 8457462797598736))) (N (N (L 20573393541 12804949570590 20573393541 20573393541) (lf 14969395) (lf 23374361) (lf 218393)) (N (L 9575653213215756 27427641396 9575653213215756 9575653213215756) (lf 16545311) (lf 9022690991124640) (lf 211297)) (N (L 7612489329617032 34418287666 7612489329617032 7612489329617032) (lf 8177645701662856) (lf 63298277) (lf 51210292)) (N (L 85543 16381584137284 85543 85543) (lf 30253883081) (lf 128635) (lf 6555171302161432)))) (N (N (N (L 83589 7471889128649752 83589 83589) (L 20492646372898 14316489170986 20492646372898 20492646372898) (lf 8459670569193616) (lf 34425399516)) (N (L 72205 8951420279105566 72205 72205) (lf 16792295924884) (lf 113355) (lf 203057)) (N (L 7400970914441363 7472856570040384 7400970914441363 7400970914441363) (lf 25954185889) (lf 62247653) (lf 199555)) (N (L 10069194215795726 34396463116 10069194215795726 10069194215795726) (lf 8318658068976836) (lf 66969323) (lf 55658068))) (N (N (L 18106885 13765120637980 18106885 18106885) (L 50157223 17624981891122 50157223 50157223) (lf 8600133718083732) (lf 9024756338244798)) (N (L 73231 14181221833786 73231 73231) (lf 48589465) (lf 24422989) (lf 204101)) (N (L 12389946041476 34141699136 12389946041476 12389946041476) (lf 5840188786643076100) (lf 64868007) (lf 26217623576)) (N (L 30249665183 16376749153300 30249665183 30249665183) (lf 8389164252632206) (lf 32409246417) (lf 6555170228419600))) (N (N (L 70153 50364444 70153 70153) (lf 40818991632) (lf 111255) (lf 222127)) (N (L 54345359 16521173721172 54345359 54345359) (lf 17069621) (lf 114335) (lf 214357)) (N (L 7656974857 30120394836 7656974857 7656974857) (lf 60661447) (lf 65920747) (lf 17480961031198)) (N (L 87715 24738033712 87715 87715) (lf 10891858449) (lf 64349909) (lf 27686640656))) (N (N (L 52761221 6556683935967262 52761221 52761221) (lf 14969381) (lf 59093717) (lf 215325)) (N (L 21647138445 8951423231895604 21647138445 21647138445) (lf 50691771) (lf 54885) (lf 218465)) (N (L 8141339 17611012184072 8141339 8141339) (lf 61709003) (lf 62245581) (lf 51213370)) (N (L 60640903 17614509198372 60640903 60640903) (lf 30253883025) (lf 130811) (lf 12804947997720)))) (N (N (N (L 99975 7472301445513240 99975 99975) (L 61692587 34408001584 61692587 61692587) (lf 124627) (lf 130687)) (N (L 23257750155 34132786206 23257750155 23257750155) (lf 10915272581997606) (lf 128735) (lf 210231)) (N (L 11416121877 7895343916161088 11416121877 11416121877) (lf 25953923232) (lf 62245573) (lf 211867)) (N (L 5155429569463331854 16376747580430 5155429569463331854 5155429569463331854) (lf 8318658068973708) (lf 66969295) (lf 62998128))) (N (N (L 51712645 41434140 51712645 51712645) (L 62750379 17620153180222 62750379 62750379) (lf 61017) (lf 67501793)) (N (L 38084235 17479756741690 38084235 38084235) (lf 15492635) (lf 59095757) (lf 211277)) (N (L 14592728181380 32264740936 14592728181380 14592728181380) (lf 28641168005) (lf 32407670473) (lf 45172252)) (N (L 30249665169 8596276678510612 30249665169 30249665169) (lf 10892384841) (lf 17624595028176) (lf 45162512))) (N (N (L 9290325648739332 54041628 9290325648739332 9290325648739332) (lf 5516420955041973266) (lf 114327) (lf 199949)) (N (L 6581132813 63002736 6581132813 6581132813) (lf 42429609012) (lf 12391577405141072) (lf 214359)) (N (L 5047131659050690568 34146942036 5047131659050690568 5047131659050690568) (lf 14112033289) (lf 61707947) (lf 27431622732)) (N (L 20079518696452 31985818672 20079518696452 20079518696452) (lf 15192072777) (lf 64334517) (lf 32250060816))) (N (N (L 52769417 7894102402167838 52769417 52769417) (lf 30698021) (lf 59093657) (lf 215327)) (N (L 28093784717 25818595386 28093784717 28093784717) (lf 66945727) (lf 117443) (lf 200035)) (N (L 8140307 14315161690120 8140307 8140307) (lf 8247326714725514) (lf 122479) (lf 51216448)) (N (L 61174439 14315683864612 61174439 61174439) (lf 28105347729) (lf 66975475) (lf 45166616)))) (N (N (N (L 83603 27688737816 83603 83603) (L 23264578189 34409577520 23264578189 23264578189) (lf 6128138514200037396) (lf 13449173378055230)) (N (L 27552717445 14180416527412 27552717445 27552717445) (lf 10915272580418582) (lf 128715) (lf 205117)) (N (L 4974933053048890372 7895481355115584 4974933053048890372 4974933053048890372) (lf 34410426528) (lf 60132005) (lf 219519)) (N (L 7824008820896910 17616919359502 7824008820896910 7824008820896910) (lf 6020121941324106766) (lf 15195757137) (lf 5569595485728784))) (N (N (L 43330181 27693980700 43330181 43330181) (lf 62738063) (lf 60999) (lf 34560918209)) (N (L 27824824975 52516936 27824824975 27824824975) (lf 25684694683) (lf 113357) (lf 221517)) (N (L 15895 30118297676 15895 15895) (lf 8036632260609156) (lf 61197001) (lf 99868)) (N (L 15418974878864 6697282644239380 15418974878864 15418974878864) (lf 13040393801) (lf 30729779) (lf 7050087903559696))) (N (N (L 38081159 58769436 38081159 38081159) (lf 16655125145250) (lf 8670640303869078) (lf 205077)) (N (L 10884489743 25011713076 10884489743 10884489743) (lf 17062723131) (lf 30257029793) (lf 212315)) (N (L 24872563349 34396481036 24872563349 24872563349) (lf 7614145052117128) (lf 15195228749) (lf 100012)) (N (L 47532677 13081438616632 47532677 47532677) (lf 28105874121) (lf 65143) (lf 12389920552984))) (N (N (L 37558923 7472302250819614 37558923 37558923) (lf 32931932851) (lf 63069) (lf 198949)) (N (L 14315164081292 7895892866672698 14315164081292 14315164081292) (lf 34275686047) (lf 118435) (lf 213361)) (N (L 41760395 7328126371634188 41760395 41760395) (lf 5984586550283113540) (lf 63299307) (lf 52512328)) (N (L 61164169 8597653215539236 61164169 61164169) (lf 32405562057) (lf 65918651) (lf 7190001832978456))))) (N (N (N (N (L 69253 6768201681630232 69253 69253) (L 15967658264712 17616925650982 15967658264712 15967658264712) (lf 8458639374389392) (lf 64346845)) (N (L 44906123 7895889108576286 44906123 44906123) (lf 32931932821) (lf 38427) (lf 197931)) (N (L 40708755 8952248670928954 40708755 40708755) (lf 17071665) (lf 30722629) (lf 205173)) (N (L 7612941 34401753100 7612941 7612941) (lf 31863445189) (lf 66970351) (lf 54101582))) (N (N (L 5509637 30104666136 5509637 5509637) (L 31720821924 34423760944 31720821924 31720821924) (lf 8600134121530564) (lf 34560925375)) (N (L 14041896524426 17478951435316 14041896524426 14041896524426) (lf 8739121689) (lf 25475669) (lf 217409)) (N (L 28628560517 8459668263321664 28628560517 28628560517) (lf 104131) (lf 64872167) (lf 51191824)) (N (L 30241275545 8389842563551246 30241275545 30241275545) (lf 32132404879) (lf 12955629021863984) (lf 37763088))) (N (N (L 10228231 47212572 10228231 10228231) (lf 31993713806) (lf 114393) (lf 17695059853504)) (N (L 41754247 54089806 41754247 41754247) (lf 17205419660442) (lf 115423) (lf 221519)) (N (L 41758343 32266313806 41758343 41758343) (lf 54366919) (lf 29152811) (lf 42810398)) (N (L 26147 17620142170132 26147 26147) (lf 15187877393) (lf 8813030826419378) (lf 25807585296))) (N (N (L 38081157 14591655979038 38081157 38081157) (lf 13919781) (lf 25473609) (lf 220441)) (N (L 9575653213215752 27696077876 9575653213215752 9575653213215752) (lf 33324603) (lf 9022690991120544) (lf 213345)) (N (L 7612490269928584 14319174328382 7612490269928584 7612490269928584) (lf 104011) (lf 63298253) (lf 48788515)) (N (L 20217226609670 34411200580 20217226609670 20217226609670) (lf 32401366729) (lf 33355379) (lf 7469964983286808)))) (N (N (N (L 99973 7894101596861464 99973 99973) (L 20492642436106 34404327466 20492642436106 20492642436106) (lf 43603) (lf 34425395420)) (N (L 3896777221 30106239006 3896777221 3896777221) (lf 16791892478100) (lf 128733) (lf 207153)) (N (L 76309 7895069038252096 76309 76309) (lf 34544647865) (lf 64344805) (lf 201607)) (N (L 10069198377858070 17617724144652 10069198377858070 10069198377858070) (lf 7754883078391948) (lf 34288291535) (lf 55674452))) (N (N (L 37032581 14039999593500 37032581 37032581) (L 44912271 17617735679032 44912271 44912271) (lf 45651) (lf 9024755801373886)) (N (L 4165213703 14593538697274 4165213703 4165213703) (lf 50688665) (lf 24422941) (lf 209221)) (N (L 14588969297028 27432884296 14588969297028 14588969297028) (lf 28642218693) (lf 60657319) (lf 12803740038168)) (N (L 25946305169 34401757204 25946305169 25946305169) (lf 8389164252630158) (lf 32408720081) (lf 7892176377756688))) (N (N (L 3359904263 52465692 3359904263 3359904263) (lf 20905770115600) (lf 108231) (lf 198921)) (N (L 7258857692533894 55662676 7258857692533894 7258857692533894) (lf 17069597) (lf 115297) (lf 217429)) (N (L 9855475836790792 8952252160589908 9855475836790792 9855475836790792) (lf 54365831) (lf 62772939) (lf 24204363316)) (N (L 91811 25543343152 91811 91811) (lf 15192072781) (lf 64349877) (lf 28491950096))) (N (N (L 40182409 7471477617092638 40182409 40182409) (lf 14969365) (lf 56994505) (lf 220445)) (N (L 21647138441 30112006196 21647138441 21647138441) (lf 25954186911) (lf 54887) (lf 220075)) (N (L 7616019 11014210853896 7616019 7616019) (lf 53843595) (lf 62245549) (lf 14594341644352)) (N (L 48582309 17615046071332 48582309 48582309) (lf 32401366673) (lf 128755) (lf 14179337542680)))) (N (N (N (L 75403 25809682456 75403 75403) (L 49108619 14319173532720 49108619 49108619) (lf 108179) (lf 13449173917031518)) (N (L 27552717451 12806026982452 27552717451 27552717451) (lf 10915272581997590) (lf 114331) (lf 214327)) (N (L 11422413333 8458293873776704 11422413333 11422413333) (lf 34410429624) (lf 62245541) (lf 213375)) (N (L 25677346455 34401754126 25677346455 25677346455) (lf 106063) (lf 8953355324476622) (lf 63014512))) (N (N (L 39131781 24204306460 39131781 39131781) (L 62740111 17623374417982 62740111 62740111) (lf 45591) (lf 67501761)) (N (L 21378702983 50419776 21378702983 21378702983) (lf 32273971) (lf 115421) (lf 212301)) (N (L 77335 34143796296 77335 77335) (lf 28642216581) (lf 63296231) (lf 51206172)) (N (L 13215790084240 17614236567572 13215790084240 13215790084240) (lf 13040393805) (lf 17624595026128) (lf 17477870353424))) (N (N (L 9293624183622660 16521157978140 9293624183622660 9293624183622660) (lf 25146254995) (lf 126663) (lf 211217)) (N (L 10876100109 17487004499056 10876100109 10876100109) (lf 97855) (lf 24202299619416) (lf 218455)) (N (L 9857679021583368 32271032416 9857679021583368 9857679021583368) (lf 5912387943877872708) (lf 8812479994762410) (lf 30115977312)) (N (L 10280715586651140 32791128112 10280715586651140 10280715586651140) (lf 13040390673) (lf 16868812368052) (lf 34129116176))) (N (N (L 7047339141565572 25005945886 7047339141565572 7047339141565572) (lf 30698005) (lf 56988313) (lf 217375)) (N (L 28093784713 26892341306 28093784713 28093784713) (lf 34276212383) (lf 117411) (lf 209251)) (N (L 8140299 16376746007560 8140299 8140299) (lf 105037) (lf 17075330663) (lf 14045667956808)) (N (L 61165193 34402754596 61165193 61165193) (lf 32405562061) (lf 66975467) (lf 6556683130660888)))) (N (N (N (L 99987 7895888303269912 99987 99987) (L 31855040165 34411153456 31855040165 31855040165) (lf 6128983214411523092) (lf 6885977045520137278)) (N (L 27560059533 14592733390900 27560059533 27560059533) (lf 94777) (lf 104091) (lf 209815)) (N (L 24333593235 8458431312731200 24333593235 24333593235) (lf 35395) (lf 29150759) (lf 221567)) (N (L 7824008820894862 7331425174977550 7824008820894862 7824008820894862) (lf 6020685853485732878) (lf 15195757105) (lf 6343651677450256))) (N (N (L 51718789 30109909020 51718789 51718789) (lf 62750351) (lf 36375) (lf 67494625)) (N (L 54338191 17481635789896 54338191 54338191) (lf 33738815147) (lf 49759) (lf 210255)) (N (L 40185491 32265789516 40185491 40185491) (lf 8036632797480068) (lf 63296201) (lf 34142485532)) (N (L 15418974875792 17616115622932 15418974875792 15418974875792) (lf 15187877449) (lf 64875251) (lf 7190825392963600))) (N (N (L 27015844487 62971932 27015844487 27015844487) (lf 16654319568018) (lf 111193) (lf 211225)) (N (L 6581131785 7472305203609652 6581131785 6581131785) (lf 17071647) (lf 34553045665) (lf 215387)) (N (L 6484940155332744 67190867 6484940155332744 6484940155332744) (lf 8177095005538440) (lf 63298283) (lf 47212579)) (N (L 60123813 34408054840 60123813 60123813) (lf 30253883085) (lf 66973427) (lf 14588952197144))) (N (N (L 40704651 25811255326 40704651 40704651) (lf 24340417173) (lf 47643) (lf 202021)) (N (L 14315164081288 8458842824288314 14315164081288 14315164081288) (lf 66944671) (lf 124651) (lf 216433)) (N (L 49102491 8383657542163468 49102491 49102491) (lf 5984022775292528652) (lf 34288819943) (lf 52528712)) (N (L 61174409 17616925126692 61174409 61174409) (lf 30253879953) (lf 67499765) (lf 7471476811786264))))) (N (N (N (N (L 71301 7049676660438040 71301 71301) (L 31186832520 17623904999462 31186832520 31186832520) (lf 8459670569719952) (lf 17625804560604)) (N (L 53302923 8458839066191902 53302923 53302923) (lf 12668723873940) (lf 63003) (lf 199979)) (N (L 47000211 32261070906 47000211 47000211) (lf 17068593) (lf 30722597) (lf 203659)) (N (L 9998687764228108 17615039779852 9998687764228108 9998687764228108) (lf 31864494789) (lf 63299279) (lf 15421659725908))) (N (N (L 18092549 32252157976 18092549 18092549) (L 31720821900 17616928796722 31720821900 31720821900) (lf 7755433910044820) (lf 9024756340350174)) (N (L 14041895736452 13768904970298 14041895736452 14041895736452) (lf 50688693) (lf 25475661) (lf 220481)) (N (L 28635902613 30115151936 28635902613 28635902613) (lf 100933) (lf 62770887) (lf 17480957361168)) (N (L 25946308241 21513658388 25946308241 25946308241) (lf 8389164252632262) (lf 12955628752379952) (lf 17474107488272))) (N (N (L 10231303 15418152481820 10231303 10231303) (lf 31993711758) (lf 111303) (lf 204035)) (N (L 27824823943 17482441096270 27824823943 27824823943) (lf 17205014647962) (lf 114383) (lf 211285)) (N (L 10878118077574 34145369166 10878118077574 10878118077574) (lf 60658375) (lf 62773995) (lf 51199006)) (N (L 84643 12666437398564 84643 84643) (lf 13040392777) (lf 125557) (lf 26881331216))) (N (N (L 27015844485 15416289706014 27015844485 27015844485) (lf 13919765) (lf 25473561) (lf 211229)) (N (L 9575653213214728 7895892061366324 9575653213214728 9575653213214728) (lf 17062196767) (lf 9022690990071968) (lf 215393)) (N (L 7612490269927560 11013942417416 7612490269927560 7612490269927560) (lf 20748875) (lf 63298221) (lf 48842298)) (N (L 85639 16386415975528 85639 85639) (lf 28105872017) (lf 33355371) (lf 21246262296)))) (N (N (N (L 71303 25004373016 71303 71303) (L 49109675 17616926699562 49109675 49109675) (lf 109267) (lf 33618516188)) (N (L 10342375949 8952244912832542 10342375949 10342375949) (lf 16792295917716) (lf 113307) (lf 197939)) (N (L 3898878483 8458018995867712 3898878483 3898878483) (lf 34544647841) (lf 61196997) (lf 213919)) (N (L 10069198377858062 21512085518 10069198377858062 10069198377858062) (lf 8318658068976780) (lf 66969319) (lf 58803808))) (N (N (L 39129733 14177439071260 39129733 39129733) (L 62740135 8177093504442430 62740135 62740135) (lf 48729) (lf 8989227831901374)) (N (L 10611335695 15418172424250 10611335695 10611335695) (lf 25818392728) (lf 24418845) (lf 213321)) (N (L 14592728181394 28506630216 14592728181394 14592728181394) (lf 27567426181) (lf 8671741968485542) (lf 42807320)) (N (L 30241272465 6485214337452052 30241272465 30241272465) (lf 8389164117101710) (lf 17624595028200) (lf 21244165136))) (N (N (L 3359904261 14595931543580 3359904261 3359904261) (lf 91699) (lf 126675) (lf 200969)) (N (L 74257 58808416 74257 74257) (lf 15493661) (lf 13043544657) (lf 221525)) (N (L 9857674860046344 32267886676 9857674860046344 9857674860046344) (lf 102985) (lf 62772907) (lf 25009669690)) (N (L 20073076245508 26348652592 20073076245508 20073076245508) (lf 13040392721) (lf 64342741) (lf 30102568976))) (N (N (L 27017945737 24200636446 27017945737 27017945737) (lf 30700085) (lf 56994457) (lf 210207)) (N (L 28093784719 32259498036 28093784719 28093784719) (lf 34276212411) (lf 6381115388755739682) (lf 221537)) (N (L 7616011 8383657005292552 7616011 7616011) (lf 61710027) (lf 62233261) (lf 14594751899712)) (N (L 43862665 12666410131492 43862665 43862665) (lf 30253882057) (lf 128747) (lf 14591654406168)))) (N (N (N (L 83595 26883428376 83595 83595) (L 61699755 16243326221360 61699755 61699755) (lf 109141) (lf 13449173917023294)) (N (L 27560057483 13768099663924 27560057483 27560057483) (lf 10915271775112214) (lf 108235) (lf 219447)) (N (L 11416119813 27430787136 11416119813 11416119813) (lf 34410429600) (lf 64342725) (lf 215423)) (N (L 7821947101064334 17614234994702 7821947101064334 7821947101064334) (lf 14919441935) (lf 123505) (lf 66668158))) (N (N (L 43326085 25009615900 43326085 43326085) (L 50155151 17620154753092 50155151 50155151) (lf 42567) (lf 34560926433)) (N (L 38084231 14045661927496 38084231 38084231) (lf 25684698795) (lf 58043085) (lf 216397)) (N (L 8139287 27702369356 8139287 8139287) (lf 8036632798268098) (lf 61198025) (lf 26221245468)) (N (L 15414813339792 14313536380948 15414813339792 15414813339792) (lf 15187877453) (lf 17624594501840) (lf 24196966416))) (N (N (L 9293625257364484 55617564 9293625257364484 9293625257364484) (lf 32664021683) (lf 102039) (lf 216337)) (N (L 6581132809 66672766 6581132809 6581132809) (lf 17071675) (lf 24202299619408) (lf 221527)) (N (L 9857679021582344 34150087776 9857679021582344 9857679021582344) (lf 31327621829) (lf 121453) (lf 88099)) (N (L 47536805 67190832 47536805 47536805) (lf 15187874321) (lf 126583) (lf 10878086297624))) (N (N (L 3938827 7050089782607902 3938827 3938827) (lf 24877819557) (lf 48733) (lf 218399)) (N (L 11014615144584 27429214266 11014615144584 11014615144584) (lf 50165407) (lf 124647) (lf 205711)) (N (L 15482395 17617723096072 15482395 15482395) (lf 14649955909) (lf 17075330639) (lf 14183106911304)) (N (L 48581257 17616119817252 48581257 48581257) (lf 30253882001) (lf 66975419) (lf 6767789364766744)))) (N (N (N (L 6836920372497540 8458838260885528 6836920372497540 6836920372497540) (L 31855040141 16383181627440 31855040141 31855040141) (lf 6128983214008076308) (lf 34560931575)) (N (L 27560057477 15417367117876 27560057477 27560057477) (lf 17068597) (lf 128667) (lf 211265)) (N (L 28628560531 27699223616 28628560531 28628560531) (lf 36419) (lf 27037223) (lf 23128252432)) (N (L 7824008685366414 17617724668942 7824008685366414 7824008685366414) (lf 6020685853485730830) (lf 15195755057) (lf 6554757911556112))) (N (N (L 51726981 32257400860 51726981 51726981) (lf 25546017934) (lf 60951) (lf 67494593)) (N (L 41754251 53565516 41754251 41754251) (lf 13081846043802) (lf 48719) (lf 213327)) (N (L 41759383 34144844876 41759383 41759383) (lf 101959) (lf 16524007557320) (lf 26217626654)) (N (L 18979 8597651068055572 18979 18979) (lf 10892382737) (lf 64349875) (lf 7261194137665552))) (N (N (L 40178311 66649116 40178311 40178311) (lf 16655124874386) (lf 25473621) (lf 213273)) (N (L 10876099081 25817022516 10876099081 10876099081) (lf 33325631) (lf 9022690991124688) (lf 218459)) (N (L 7610840062175368 67190879 7610840062175368 7610840062175368) (lf 8177644761352328) (lf 62248653) (lf 47269428)) (N (L 24338844293 15968461967422 24338844293 24338844293) (lf 32401366733) (lf 66973415) (lf 39860248))) (N (N (L 44898955 26885001246 44898955 44898955) (lf 32930883237) (lf 42571) (lf 208165)) (N (L 14315164080264 28502960186 14315164080264 14315164080264) (lf 17480567059614) (lf 120515) (lf 218023)) (N (L 49100435 17611281669132 49100435 49100435) (lf 5984585725245949964) (lf 32409243343) (lf 14183643782220)) (N (L 24739661960 17617730436132 24739661960 24739661960) (lf 32401363601) (lf 65923821) (lf 8456639237613592))))) (N (N (N (N (L 75397 7190414149841944 75397 75397) (L 31186831496 17624173435942 31186831496 31186831496) (lf 8459670569717904) (lf 34425399532)) (N (L 7118946179815563 28495620126 7118946179815563 7118946179815563) (lf 16792295924900) (lf 6237280849675981850) (lf 198961)) (N (L 47003283 34140126266 47003283 47003283) (lf 21998972989488) (lf 26511909) (lf 215971)) (N (L 81439 14312462639116 81439 81439) (lf 31863442061) (lf 34288293583) (lf 15421668114516))) (N (N (L 9705989 34131213336 9705989 9705989) (L 31720818828 17617734106162 31720818828 31720818828) (lf 8600134121530516) (lf 9024756340341950)) (N (L 14041896524420 14043782879290 14041896524420 14041896524420) (lf 25952610969) (lf 25475613) (lf 222127)) (N (L 28635900549 32262643776 28635900549 28635900549) (lf 11428729413) (lf 62770855) (lf 26212317208)) (N (L 30241275537 12665897381908 30241275537 30241275537) (lf 7825252091006094) (lf 32409246441) (lf 6344063994313744))) (N (N (L 6977933276680327 48788508 6977933276680327 6977933276680327) (lf 15183667729) (lf 126681) (lf 209815)) (N (L 54337159 15421662085204 54337159 54337159) (lf 8809174868251802) (lf 130783) (lf 212309)) (N (L 78361 8459670947676244 78361 78361) (lf 52792967) (lf 62248619) (lf 17476666063902)) (N (L 85667 13078754262052 85667 85667) (lf 15187876425) (lf 25579378755636) (lf 27418204176))) (N (N (L 40178309 45169694 40178309 40178309) (lf 30698035) (lf 23368217) (lf 212253)) (N (L 19499129481 28501387316 19499129481 19499129481) (lf 33324575) (lf 52837) (lf 217441)) (N (L 79387 7327988395808776 79387 79387) (lf 54368971) (lf 32408705709) (lf 48793146)) (N (L 118439 34421686380 118439 118439) (lf 32405562063) (lf 33355323) (lf 12392631134232)))) (N (N (N (L 75399 8949632767390744 75399 75399) (L 45438603 14318368223280 45438603 45438603) (lf 108227) (lf 34423822556)) (N (L 9431338016052228 32253730846 9431338016052228 9431338016052228) (lf 10911423484414998) (lf 114379) (lf 199987)) (N (L 7121154581 26893914176 7121154581 7121154581) (lf 34544644769) (lf 64346853) (lf 210303)) (N (L 10069198377856014 13078212672526 10069198377856014 10069198377856014) (lf 8318657665534092) (lf 62770895) (lf 58820192))) (N (N (L 43324037 14589757504540 43324037 43324037) (L 50157199 8317830993846334 50157199 50157199) (lf 45639) (lf 67501809)) (N (L 21378702987 48846906 21378702987 21378702987) (lf 95803) (lf 59095765) (lf 214345)) (N (L 14592727393412 30117249096 14592727393412 14592727393412) (lf 30791799493) (lf 119401) (lf 51195928)) (N (L 30249665177 6696320571557908 30249665177 30249665177) (lf 107089) (lf 16593399697616) (lf 8947707548285968))) (N (N (L 9804456457 53516316 9804456457 9804456457) (lf 15493683) (lf 108183) (lf 206089)) (N (L 2285640201 17484857015392 2285640201 2285640201) (lf 17066525) (lf 12391577405141072) (lf 210263)) (N (L 9857679021583380 8953351672225876 9857679021583380 9857679021583380) (lf 9816541705) (lf 65918635) (lf 27425588812)) (N (L 20079522630178 27959271472 20079522630178 20079522630178) (lf 15187876369) (lf 64342709) (lf 8952243033784336))) (N (N (L 52765321 7471889933956126 52765321 52765321) (lf 13912597) (lf 59093705) (lf 213279)) (N (L 21647137417 34138553396 21647137417 21647137417) (lf 50691743) (lf 124645) (lf 197987)) (N (L 15481371 21510512648 15481371 15481371) (lf 54367883) (lf 8460567284127916) (lf 50415168)) (N (L 61165221 13078728564772 61165221 61165221) (lf 32401365705) (lf 128699) (lf 15416288133144)))) (N (N (N (L 99979 27420301336 99979 99979) (L 8245948021818506 16380765699120 8245948021818506 8245948021818506) (lf 6128983214411523140) (lf 13449173914926142)) (N (L 23257750149 14042977572916 23257750149 23257750149) (lf 10915272581991446) (lf 128723) (lf 220471)) (N (L 11422415381 7473268886903872 11422415381 11422415381) (lf 17618139967648) (lf 64342693) (lf 217471)) (N (L 7824008820896918 34396987406 7824008820896918 7824008820896918) (lf 6020685853485732934) (lf 15195757161) (lf 66684542))) (N (N (L 51714693 26888671260 51714693 51714693) (lf 62750375) (lf 61011) (lf 34560926401)) (N (L 41755279 16519563108424 41755279 41755279) (lf 25684698779) (lf 113365) (lf 218445)) (N (L 12823 28507678796 12823 12823) (lf 8036082504795268) (lf 32407669449) (lf 83484)) (N (L 15418974878872 34398560276 15418974878872 15418974878872) (lf 10892384785) (lf 32303731) (lf 25002275856))) (N (N (L 20573393543 17483234322460 20573393543 20573393543) (lf 32662447763) (lf 126615) (lf 220433)) (N (L 10876100105 7471892886746164 10876100105 10876100105) (lf 8740697631) (lf 24202299617360) (lf 210267)) (N (L 21649239701 34154282096 21649239701 21649239701) (lf 8177645701663940) (lf 15195231821) (lf 88227)) (N (L 45435525 34406481970 45435525 45435525) (lf 15192072721) (lf 33353331) (lf 23125309464))) (N (N (L 11279883 7190827272011806 11279883 11279883) (lf 24877819541) (lf 47691) (lf 220447)) (N (L 14313150027912 27697650746 14313150027912 14313150027912) (lf 66944699) (lf 118467) (lf 211313)) (N (L 41760403 11014211902476 41760403 41760403) (lf 10891856397) (lf 34288819947) (lf 14595423774792)) (N (L 61174437 6697697108586532 61174437 61174437) (lf 32401365649) (lf 65922747) (lf 7049264343574552)))) (N (N (N (L 68101 28494047256 68101 68101) (L 31855037069 16795500060720 31855037069 31855037069) (lf 32940337813) (lf 34560931567)) (N (L 11839114384516 16516878753844 11839114384516 11839114384516) (lf 14969369) (lf 8811378329097370) (lf 213313)) (N (L 28635900563 8458843629594688 28635900563 28635900563) (lf 101059) (lf 62771943) (lf 26217619472)) (N (L 21650813585 8387368662370318 21650813585 21650813585) (lf 6020685853350202382) (lf 15195742769) (lf 20438855696))) (N (N (L 6907426824589445 88092 6907426824589445 6907426824589445) (lf 31993713830) (lf 6165082517612825622) (lf 67486401)) (N (L 27824823947 17482172660812 27824823947 27824823947) (lf 17205419664554) (lf 65119) (lf 215375)) (N (L 40185479 28508203086 40185479 40185479) (lf 20746823) (lf 28628523) (lf 14590448019486)) (N (L 20003 17616920932372 20003 20003) (lf 15192072783) (lf 64874163) (lf 7894512839983120))) (N (N (L 52761223 12392632707102 52761223 52761223) (lf 92725) (lf 23374409) (lf 214297)) (N (L 10884489737 26890768436 10884489737 10884489737) (lf 17062723103) (lf 7931769028452512) (lf 207763)) (N (L 7612490269928596 34418280484 7612490269928596 7612490269928596) (lf 8177645701663880) (lf 62248621) (lf 47220276)) (N (L 8034429470852228 34409627710 8034429470852228 8034429470852228) (lf 28105874065) (lf 34156176614) (lf 17475181230104))) (N (N (L 44899979 27421874206 44899979 44899979) (lf 24877812373) (lf 63059) (lf 197927)) (N (L 13383187 8951424037201978 13383187 13383187) (lf 98881) (lf 124611) (lf 219505)) (N (L 49100427 21511561228 49100427 49100427) (lf 5984586550283113484) (lf 63299303) (lf 53560908)) (N (L 31186832548 17624978221092 31186832548 31186832548) (lf 32405562001) (lf 67496685) (lf 24199063576))))))
set_option maxRecDepth 524288 in
private def p21769 : Prog := (q (q (q (q (packedGroup 6 0x9e833e03682b95c4cb0a52f570f165915d5c2cc5e2f495a55c1cbd217d8df55c0c9862598c762704e1f388897e3878c29569c98e56956ff2b18c0d5becbce25f85c62ec8c295bdc94e2f382de172956355896f3219886215f5647261834e59156ef2aa8c1558ec8da58e56eb04486fd52fc99206494bd20cc81620c56e72648966238834627056e326189c226e96df1ff83655b6c22255a555726095555b5ca8a59c56d30aa8ca55a5c95a5a556cf0d694fd5b2c38a14356bb2f796b95b1c94e0b49613260961158ecba258e56c309a829d213c81a25b884d5afc11207b56bb17b8df551ec982173947952ec816085883535dc17652e4caf3538cad0aace2235d42970aa88660a556b731d9669576c9860d195d937dc98e37d56b357c8d414ecc81a4ec56af046876e0704a572068a5537dcc5e2c18c51211cdfa37d465f1978845331c81a25b8ba233156ab16791415a9cd3a1835653230965158ec81a25b9639334c5ca15fc97e15f4cbf256811a32f8cd20c256a32e28c115a7c24e08f80395a6c96e306569704683095a4cc7a189568f1b3893d5a2cb9a2e48a0115fc57e0c5565f2638c66597568705a81f5555c316555860d5a0c0da5394c832618c8259140af03080ae00e567f31e863159ec816193882d348ce2234856772c49671367ce22367887d59ccbb62ee8a0159bc90a55f484f236884d59ac9861fc88de26e4d4b3538d49599ce2e360cdfa36056632b187ee1c6565f2f48c4d596c09e0a956572e8896e3045653088829d593c54e18c564b1768629591c7fe27154ab52a95c558fcc7e58f549326485f25245643318963f25989c158ec24a21356372f58c1158cc7d61d5562f25887e626e562b0278299589cab62f68c09588c9921759491587c176533561b3888e1e56055772539575585c16e0dd554b2069549584d57609a8dda0c58cef3538ced583c9621fa89bd582c93a304560713893e9580cce257fc526349ce0e34955fb25388ca55d829e57dcdca57cce0e32f55ef25995eb2f78c11579c4ce3888d2214955235488e1d578c99217a9491577c992576c5ea33f55d726385e60cb893a313559f09b85c25754cdb5678cd9575c8ca25d82ea56d8315574cbe62f88a01573c066094802605255cb2088be22e155c72638bea17c8c59570c81a25a884d56fc81a21353b319588454e5d3b2182939556ec81a2114dd33758dd156dd4a20a74d8f09a8d8d56cc98e17d8c4d56bc96630455ab2c48b1a28055a72c18c492bdcaee2bd8a01568c53e149556325f9561567ce2237055632698dc23888cda3879561566c2f2057832955ac8c2205956934bcd4e34b55970858509564cdc2563ce22387558b0678309561c9722b18c15560c97e2ec85ba30a557f25f8bb21738c2955ec42a280557723289a555cc6861af4d8f26085ae0ba8315356cd8e3868d5955bc81622e8836538948155ac8360a795673638e1a32e55630c5887a30a555f17b8c4d556cd8e3868cdd33acdd633a4ccf3868ccd555ccda548ce2234e4d0b3368e223324cff09e9491325c98654843a301483a1295c96a1958849029c0a633f8e123254a532958a5222c4cf30198149330cdd633049d322a86b1273ca8e03e843a10b414f041893d051c146002814d0e7ca86553408b022837a27483c627389d60e7954655349d30de8cfe3408e123858cf2342839e274954d34ccdea34c55532f48c11553c0ee105554b257884d551cd0633c55431a3803954fc8d622c439b0de839954ec2fe0be8039346c5d215e4ca33858ca119dc63e1c38675331c8d62134c933848d19307cc923314c0f3038916307553718f8675381cdea3814de73848cfd323c9da3238de554cc38a28b8b7a0ef800e12d552f18f807a28c866d54ac63e01e8a3219c4d073848d05382ca8e2b74d1f3858d1d1c8c9721c84cf73828cf5549caa2042842d548c95e23489bd547c38202283c5546cca6545ce2233655132888c09543c87e3388e0e368550b2de84fa2e955073da8ffe02791bd540c10a24f4afb2808afa2b754ff26188de1fd89bd53ec9861ed86ce1d354f726294bd53cca922c954ef2b4833a1b0c2f200e46b71b0888a1ad4a932a58a9224f54eb23982c1539c8e60b154e337194df3868d8d364c95620c830a3648cd33838cd1536c94e0c289a2535ccce3868dc5534c6ca1bd54cf26286861b387b21d354cb2f794c71068585530c9861f094bf1a1875552ec68626187c21d354b72fa8c5152cc9861f6896226e54af2f78c1952ac46616154a70a994a33368e2232d457f30a82cb33a8dd638c42b70b288920ad457b15f893a15e4ad30a082ee0ce4abb2ae8ad2280549f123879e04681c1526c9820b49485525cabe2b58a01524c2f60cb548f09b82260a8548b3b08eba280548716d947923ac0d60ae485b205885a23a8835520c97622e8946269547f51f854214f91b951fd02614e8ffd51ec2720c55477252879a1bd547325d87ae23289ad267c8ca267546f08284b5) (packedGroup 6 0xa758bb52098b75e98dc162cc64624f58af62389a562acb0652d58a71748625628c946268589f3369481626c2ca30c589722b8339624d482623c5c20ba988b37095165d4573b09a822614f829e55a8cb623d9739621cd2a3498cea620ce2a59b55630ba85ca2f3956161fca6a29c8a0161ec3ca0fe58773058a1e59796d631458732878ba561bca8a280586b2fa8581619ca9a28057f305697f21cd57fb02482925fe586310a8585617c15a0c457db0ba97d93f7cfde3f688ca4634fdf23088ba3f74d3734d8cf92c3cb162c38a01616ca2219b5857193822e364585300e82f205f8329613c2d251e584b0b48315342c15a342584709c8cd135ac15a5e5482f20b8d6a1c04d6f35b8e315bbcda61bf8bc25bb5803600831153ec69606394f9610d6ae2cd86fd535d4d6269583f2fa8c5960ec6861d2583724086fd60ccdd226a573f2b0973d60bcac61fb8b6960ac9361c658270568319608c67e536581f25188ba1e2864e5dc57775dd88355e2c33a05ec17a06180391eec7ba1b3978937ec67e37e57c75f18c19606cb0a36d58170f2808d604ccda268580f03582b55fed7fa20c580b3608dcd601c27a0b1580321d87315ffc76653657fb19286b95fdc5c20ba97515fcc9060c457ef33383095fad5f638857e722987595f8c11a5ed4e131958e115f7cd8238b8c315f6c5ca5c8546f01b866d2e0cb8251b57d725f826e2ec8c8a38c8c255f4cb0a1d257cf1cb96663094a9357c8a915f2c8ae0cb55fb57e883534ccd3200057c724c871d56ccbd256c4dfb0568df95f0cbea31357bf1cd97bb3608ce552ecb8a52e467324c871a1c4806e19c57b72568cce359830a24186f55ecc6d228057af2408c255eac42616157a7545958e59bd66e51e4e0f2348e0d5e8c2f60ce4d7f0098251356cd5a20b4a933388d7e37e47472a487461b8579f09b853e0a9579b1b587155e5c67e1cc46b70378a7607e81f61ad806e03c81495e4c1761d4578f09a82d20c4578b2c28751538d4e220b578725389a60b49783370977f5458311342c30a34283115ded59226957775378dc62694d9719388321bc8d6b35a8d955dcc8325378dc6268572f254864e5cb88315dbc28200e576b24d87595d9ca2a19b538319393815d8c6ce1d2575f2b8815219f87395d6c9061cc575709b829d5d1c9a25388835355c85254b8519159c566355573b5459479592cb2e1cb563309b965157ed5660a6556f2a6842d28cc07a28c83bd553cbd231354ef2f48c492bdcaf631254db1b2872d523ca5e1034e23253974d386c07619b4e172ba872d286ca1a19a4afb2be8b65384c6861ab406301680622124e0f25789b937ec97a5d14deb23697392beca8a2be4de325d95f9377c99253b4d932058d91375c9765364dbf251956d36ec8c25234db7262963136ccc6659243a328383a126bc37e553431b2608319128c97626b44170e184a10f1c37e0f143830e08415104c382104465318d86510e9c37a0e9473325e873120dc81620d482f205882d20ec81620e49ab25d89a930ac97e30a432326083210c4c9820c4431f260831d30bc97e30b4c2725f8c2530dc97e30d473f25e873d1cec97a1ce472f25e872d1cdc97a1cd4daf3758dad322cdd63224dab3858db135acdfa35a4cab37e8ca9368ce0e3684da73868da5359ce1a3594d573888da934dcd363554c9f36f8c9d32ccdea32c49db3848dde2764db337889d9243cdb62434daf36e890d36acdae2434da736c890d21fcdaa21f4da3368887d322cda621f40033228001334cbce0ba8cd15d4c2720c5c9820c5574f23289a325d89a14ecc8d625a93b130cc97e30c54872609485197c96e197560f261960d591cc76591571723997155c4c7c65c44df72f48df5320c3623204cff2648cfd590c98e590563f261963d0e7c3820e7550b28b950954cc4fa54c54b726394b50efc38a0ef466b18f866919cc63e19c4b872088b85084c82608449c726189c5270c98627049bf26189bd26ec98626e48532068851212c81a21246e319186e119bc63e19b474f262874d272c986272442f0e4842d1d4c98a1d4474b26287491d5c98a1d5475b2628759316c98e3164c4b2638c49314c98e31444bb0e584b912dc39612d44b30e584b151bc39651b433726483350cac9920ca432f264832d0ccc9920cc4c4f2638c4d315c98e31557332379731572cbb657249cf0e489cd549c39254954b323794b12b4c9922b4574b09d82b90cec9920ce57470c489061cc499f23289760a995f626757431f886b1197c81a2e6865d2bdcb9a2e48af55cfcab659c573b0af82c608e80ad566c9925665737024864a1ac573326189621f689bd35bcdd635b562f261962d557c98e2fa955d5cbcd5a1a9557725d9575057c15e0598039269c976269572b25887b61c45727261834633f5723260826a0c55523548860d5c7cbda2f58a01357ce0e357571b2b09719353cc5e2f49585335cd4e33556b725996b5582c91a582564725996455c6cab62805717)) (q (packedGroup 6 0x4834c8b09b85362ec859a47e8cc23229651579c5563f28556166901a575c2f62f798da3f846b71fe86b5562c21e55ac26e37855531b287354dcc2f653242a32f782f663641a3644855615285360a8861218781a14d7caca305535764597f536ec41a15e4d2b24c8c512e9caea30c41a70be84b5068c3620d48ba63ff91ce42187c64368f6a09b89560888cb632e82d25458cce0c4830a05681a604681a247191c21ed93692e9c3620d485fe08989663078ba642a8fba42e906209b88c22ec85ce0a7973a322d5e632d4ba73228ba62f78d2a166990a4834d2b16691f92e9c26e3048c162e28a1e2e98b7a33092a244385ce166937247e84c606e857a10d935d330c95655a4c8b40f8fca3cf89560b4904e6138cde1668cce406830a06e8bde0468c162b6902d307d65e2f48bb63049872305422730790aa0898fb9307c21e08b903d0a8cc7e0a8485b0a1976d0a8c54a155958a14d935642a908620588c209b82a22e2896657a89c65fe908e425955212790ba25f8bb2171852634a8cc23228dba19f809e42887d23d142a342a908608988c20a88f466489936427909625498d236282aa216991e1d787fe1f4972e42d8d96428485b64d909619f993242842a309b90aa42182262308816592909602782a232d8cba30782aa537885a20d98d225088ee42789c61d787b6428867e21f87322ec815a575564b42a90860899949575d0ba5759061385c78e1b2867e3854d971e386ca5928d9564cc7d264753571528556644958a64c9356473596f05b833164cc54a155991264c9589648c962648596b4768aea471590b642995e659c59a439595f08888c261dc2d256d558b3ee996631f995e3ee8c7e3ff903e08b89563968e5e259963e562889222d904e58888363f2987636259673ff99631669019657cb8a57b595b1748629655cc725755953588889258f594f237963d652d7fa2509569651c5de650c16e0cd55d765089c222388925755943246891617997ca1798c4d4d5c21e4d5593f177833564ecb062d6593723787f6272593308893555b6c95609b96d964bc5d618a592b0b49721649caca30359231fa89c5647c966271573719e9735646c6e224f591733a8d29529d0da3ff98fa54194a65fd4323632832120bc952193882d644c5561528259643caca11358f763d990b17185ce43959070808289640ca2e0ef58ff2b2844556dc26a56d972163dd2aa63d920d58ccbce58c58fb09c826e3f258f7448959e41358d32548835514d4521d3560740f88ca4a4545311d8749285ca1663453ff4ff84ce58153ff51493fd63ccbb2342cd0a26858eb28998e963bca5e10058eb10f83bd638c29e57d89a54b0c64e20c52bf4af84c64b054531319451636c5d253158bf106844158cd63230a4d2f34b8e355fec8de270563357f8e291f1d6323ff46bf1a187c61af4fdf1eb89a906ec1ba4654e3b0878de1387cb9e3034d9b08798bd06ec1ba3f846735ad89661f98ac619c958529cc8de1fc8a761ab41bb45981ba29c907d06ec1ba3f84d0b3878dc1335ccda62841bb5fe8fde41f8e3a06e8d09098c9722b18711096c262003825906ed19a45998da0d298e209b82222558f6263a8b8a20d95fa1898d9a53785d63358dc645781ba26858eb1898c0e1758ac6457917a0b798e71e6811a37558e314d98df09b98d70888de161dd5166134d0b34291a138fc1925334e3b41f97fa3f78d0a45991a2466987638e862617991a938ec34a088895614d861238e826e0888956594956a57c8b8a3728c0e268879a6354e3b184853638e8e3e09b8f6655a965e2e2973e303587761d90cd635cac645f8e9e3a8973e59741bb06e82de0c2587709a82225b18de2382c5a638257fb342916631e91a1342cd0a465558b2f485da61d95e9342d1661018d0a41f557b09a82d2230822225595fa20d8d8a3669516335958a0c44e0b14d8625342cfe229cc352433826a230822231f89662558a72342917202795fa0a68b8a32d95ea54597f64574d0b0b488de52c89ba45e87c20468d0a4614a730d88f61101c4064654a6b087853e37844073f7907e6378fe2459919a088834a25588162ca94823708dc637294de57c883620c8b8a19298ea46a98e23d88a6a303958e25d826e5be8bb20a68d9e4578092027867a17598d638291721ae8a2622498ee1014a6b639834a08898e263a91aa186948237295f23d882222558dc65378dc25638976205826e14f96fa2ec829a3678eb23ab9142457809e19e8bde0bd8582161917212a97fa29a8a7255e57fb02497fa102889263b58e7639948163bcbde0bd85861158339638d48237295f263858eb520822237295f231985e66388625639c22237295f25d558e314d9755637d19a3f894823709516459822209b8de214d98da46a98de45797f643358df31985da18958db5208dc2563951659b90cd635ce0a634ca1230358cf1699889382cbde0bd85d657a8586303897238258cb5ee8739631c91226e58c3152862562fc53e) (q (packedGroup 6 0x51dc88e66495ba288932700c803659c4e13004801659c4bf725788d22704a571ab83f61ac499f094803a18f8849000c54a15580023ff46bf29d86bd000c00215290850e1c94a268418b2fd893d05fc94a1e589a1000c54a0e180023da40f325b8851000d4a6660957637295f23718d660e1894e26788ca00081a2155854a14d826e37882a60858ec23ae90da38495062358a56470811a4c9864a19880f2534861647196a21b0818a05f80394c9c96e21241ab01b8df903cd30601b81424ea80f206a932537ec0f2050499f00094a666081a22068556152853609b90da264834a3da8dfa4218e120bd894e55d8de22678dc6085950635988d629591c2046959e212864a51d86c62f7893d567c96e0684dfb15291b218786125299982068854a3b08eba4219576370958e5be91de450896e5978bd26674387000854a0e1834a4364cb301c88510e1c00215283864364af70c194d10e1c386179994622b965d14ac07201e88490e1c0025299982068854a3b08eba43690864779576370958e5be91b217599310b9d8b626942e33058af6304429f0df838614a409b2118b45000c54a000809a31e91d9026c002529998215285563ff809a3da829e51c409b00094a6660854a1558ffe23281a202684a20a7cdc2545958e59b823331991dd026c75e1df87a21e591c646f91c21a188d603786561ac4003529998215285563ff81a214d809a08c82160a785a65c8951637082e600082e247640030a7861200094a6660854a1558ffe232853609b809a169972233895f20a980925458dc20b9875e07d84762d88aca45042e738890850a7c54a1558ffe026829e5c89516370908615285563ff94a655d99810b8c7a21e591be65d91c10a7c53615281a252999821558ffe02682320858eba3b085ce66191dd08cc8ca3ae8ec256795b646c85a617391de52d8b122c69689026c54a0b49085000d4a6660854a1558ffe232826e3ad8ebe068882a14d8f6a384977e37e974e66988f60b982e2268899e372809a02595f2000829e32c82315d3c8d62328ce254595f2370829e5d382162528a5647059a75fd947a5d4831246c91de169815a66d4dfb3ff88ca0c3950626782a623d8cb637e95161699751384c75e1e687ae1e9878247091da46f91c629d88d6384577f0c394a6155836a0b49982253854a3ff88ca2688dc254597521698629529c1a2155854a14d895e23499a6184861e0d48362383875e3ff9086436826e3da82d237e94b21f0977e47091c6192815a212831208597ed37ecf6a4368ffe46f950623382a65298cb646c95160aa947a37e91de66dd9ae471577f0b4875e52c87c247091c6046895a1b286f6056977e35859b33398d823388982056867e36888fa1cc59af2c894b55fbccde046895a5fb59ab240872d669c1a2668c8d258f599356e999256f599f2ed8bba666d49630559970bd8369664c076094598f245891a161598b106844564cc34a64c598725b965e2f4888e31495be2c48b9a59c589b173989a613568b25b968a57a593364c815d660c54a475597f203997620246df1b7803965ec7561d488aa24d833965dc8d62955933177816e651833264c88922469973019806e212415f5a8815d652d71e3054af72f4973e2bd4b831618b8215e59370f28479057c15e1b0d6a20cd83320a186c164cd6a2651816e0a1833207a82f2031803964bd672315591f058816a00e591703180b200e58eb01a98e95fad7ea59456775748227313967631441a3089855615281a23ff59130d29945642c36a31e9959627c2720b485ce627831563dc34a64b58e329d8b655ddcbce34241a30688226152977647558d30bd833161cc91a5325777089854a09b91ce14d98d6421576f62797515cec26a635537303786b142bd6fa42b4d3731e95850fad6fa44442270fa90aa34d83ea15582264dc56a30bb82820cb53731558fba25188ba14d9371579c9465dd537309b98e136ccbb21494d370fa81a242c4cc334d8651322c5d60cc44cf09a8e39101c41a11243eb1558406089973a0fa8556322830e63e840625382260b4853640f88ba133904e2f48c6636c8cde33094de40b883625c96a136cc5565fd8db240643eb1558c8a0c398fa101894e08982d21528536184861e0fa903e22e84ce4138c1e246897240b8cc25fd901a5328fe1330c8ba2538cde5458cce5378dc20c288321bb89a1133cbb2173984e3378ce25378d2620d84ce14943eb0688c8a0c385560da861e18498fa101894e08982d2152853617f88ca56d959e0a78cb632e95f25458cce37283120c28e2205481121d781ba07b83ea11384422af8ad60e48cc210698f5330d65e307967224694ca3b444071558226322830e068853617f90464a48f1e3c698fa65785a61738cc24aa8b8a5978df63198c0e2ee8bb618a92a65258405322d5e615582260688536322956a4454c8b068855608995e6322973a16692024dc91995cec26e14d8de1592c9722b68c15322c5a617985d6322859a) (packedGroup 6 0x2a886e1534c76e5345acf1db873135ac7921b28d6931acc6a62ac5ee62a554b2349549550c6425505acb31d935d35cca221114caf32b8d71694c64a1be551b32981c14b4c64a67752cf5c79a51350cd421834df354681c121ac9821b2815a1db8df20c4886a3698cdd4b2d2ce4b489b64b2573f1f48c95347ca1229e4d033408d1e105570b2f48c5e5cf97096b1cb9e2e595a96b0cb9a56f5abf2a3847d6aecb9a2b08c19580c26a56d9752132960153dc7ca53d5ab72f48c5e4d75a533058c122e494954fcc4de4fc4bbf27b89fe2ef9a5127cc9e227b8a79279c9e627c838e0e28a7a0ff5ab306886316abd58e30c5aab66786696a9d88617385256a8c0722895a9f0ea8519660d982143553f234954a5d999dd1a3c68e54f5a9b2a3842d1c0c38a0e484411bec6fa23b8701481c5c21739205513c4ca5135a973199a6d512c4ca51257c32e88d55270cc7217697c22705a930ea844d6a3c20a13b84b56a2c20a1605a8706886216a0c15a1cc553728a806e54d4887221893d69fca1e288885169ec09207d5a771d98385289ca260ef5a7305d94f5620cce26205a6f2f48c1569ac7d62c29791699c98a1a1953d698c67e37c5a5f106847d696c0fe1225a57063803960dc5da52d573f5cf8c155f0c88e5f054e31e2864e53889a155cc7521d6868620455032638bea5408585355d5be2358d55511c38a14243b70ed851950fc26a33453a723787c255c4df31b2815a0c497ba1cc4dab51193a626d943d30acdee37c958e3598c2a2acc8f260d4aaf2ac8aae36a554f318954d694c64220788b1693c12204b80395d2c8da08e97491aac3ee1aa807d084c4a609d8211692c27e02358171a39815691c68e0235a4320589523694d5b35686a5554caea30c96665545a3f146850a2de84b968ec5ea6345a372f48c4e089888e5295a332ed84b568bc8de1f089bd68ac1762c88755689c7d226f888a224874e24d83294b0c9524b0577f25382e5366c26e366467331d8671040c91204048a315588a10f4c38e0f4574725197455b5c9625b5443309e977d0e8c0fa10c437b0de83a15dcc8ba2519771588c27a58859df23499dd5a2c8e25a259570d49955197c8d61975a232f79655687c4aa57259ab2ba99aa30b46df1d587521a586dd588c342588553f206953d1d1c77219f872d040c1021d15a1b0bd89922f7897224f5a172ec8c294e5c2f60ca53934e586021819391178c5e20ac5a131748621683cbb2307572b18f86465ca5a0b234895e56e5a0719186421f481761d3537318f864223787f64dc5a0324e8c1567fcbfe111418b18f8646207896e06295b967ec5d20c059f71fe99e567cc5ca30a99ef21e831567ac01600b813e05287ee098457315c893d609c79220b4efb2f78c153bac5ca6094ee73b987661e28ee93b9cefa1dc8ee5098c63e1918261679c63e19080da23986b1335ccd60c5572f0ea850d365c67e25688ce193822220c972e36282aa36559e3106844613e8579677c95e21259db2389641228c8a222180de0d582c5675c5c25b159d31528621673d576564d5925be59cb05682720c459c71268521584c8f22429611670c5d2273467701b8a2219d587b02c98793a9cafe2bc8a0139ec46e10245232ec8521399ce663948e7a5b18ea52a1c01205244132a18411249c92624894c566dc12a00e43d327b83d200e554730499b630643a755183a513ac4ea16040a30798b65020c19e02080a166fc3aa11058472ec9845651c3960f2994627f8039159c3ce0ff4563158856566ec94e23182e50f1c946558438302183c503bc0ee0e043c728d83c566dcaca32159a70b4894e0c258a322e98a1013c04e0e6596f23889c1148c272173988614c451f148887a147443731e843559bc5de59b5933238835a583574f1df873559bc34a65b565f0d5862155bc8c64984dfb2de84b5015c0560738df920bc8be20b4e9b23184a1342caea3858bb25f742bb23680c209182b9307c8c61e88d0910dca8e28984362b7443310c806a05242b3319966e0ac499f3978f163c08f2639c99323c742b33a6956e597863e27e888e319899e0ac8c1d267c99e319854e189499f3a6956e005803600b8022597888e2f48c665d39656267574f31998c23074e9b3a683920e2801200a974e0e4838a0e38c6618a844207484793a6c3920e5857a31986263a680015d3d74e111556f319862655b81a11aec8a622386b9667ca2228a8c0d1aec6ba1ab81e62025987003814155bcbd2319896e595956d660c51a651c20a12e59331e5826e5fa401f001801e095574722e974562dccae376577f0d0832d335c8ba335547704681c90acc84a5978c6618a86260ac94755d3cada05084415b5c7b626e568b0d7963d59bc96e567c1a2189556f597888e3198bd23148c1e30594a65b5551303e956d51dc88e2f4896e51d94a725b8b9a54495b951dd47600b94a551dc96e2f496722e694763025507421849e42354a72238e124c99672008899d3a6ce9a1668e61)))) (q (q (packedGroup 6 0x25a86561c454e717d8192316893224e875a22a83392b7cc6268d442f15480e2539414f5498a8e053842d19bcba225b8c7e6cc8e0e6828c0e304824e288870a2f6866e59a8add6d9c40e10283b20f297a9430c59a4305aef06782992cbc2d255540f703d8141163c3960e4858d1a9c6f22cb86a56a9c8ce5d553f30bc83294d6c00e12e44e74d684e64fc4e1f2b08e1d0c8c67e1de815a0c857f31e197f169fc9722b694ad322c35232259ff21c8c25176c5da0ac59fb2589aed65dc79626a59471778629600c2f660058972e29b95600c5ea53257df1ed9b655bcd6f267c8dc128ad89631646731f98ac631d89663058c0e19c893228a412b04a813a00e56170cb96160ce579b174842d5dbc5964594a7f69f885256f870e235946d03bca7e03b49cb23889c92ddc5d236e41ab2dd8b7e145405706a80561ac57571509755596c7f623789b9554c8ce596551b05697f254655430aa95160b49801241c7d2241416709f833e0598329036c0da239896a19599761f8807e1ac823a55081265e653eb2ec9aa54d9c76a55444df137936613293e9137c4de131937511ac76a5f74277480859a42c42070818301062c18a0d580da06894e60ad827611a812e048825e18c83aa18883fa174994611499fe143446b062835603681ea06894e609d82b618881a211a83fa0ea83ae097574b2ba9ba9426c946252894e4264dff0b4978226a48a30b4976d062c0da062838a0e385560fe418b0d580da5d288e66ed88a21558dfe00b862218c99fa0625bb70d580da5d29bb6693827e1559681669c94e6698cce37189a96edc556036835607a974a0ad82466475bb30d394fd62dc8ee070d8b607045e717982b118bc5de18b593f09e834264f5baf2de84b107dc27a64440af09e959a0ca81f60bb80ad6b6c5f20bd8bea2639ad9696da5a10b54ab0bd8bea52a56ff2e896fd2a7ca9e10b5bab0aa958e1cd5b972f489663188c116e4c5fe51f58432ec852d37fc27a0d094e523bc94a1e689a9217cdee37f82aa37489aa12888ee217872d5b4d6d25ab4c0b25b8bd2302566708182514e9c0e24e9537b00085591cdc73a1cd88725eb490705c9a260d38912246874e22a832921ecb0a1ef473f1e097f23709b926e5431f0c7831a21d887a241890a1cf966630d4d871b2876e056895a04682d20c48d863378ce63598caa61052472fa8c49485c19a3dc92161ea92454d6d37a13893596e9c94e26956f30ba8bce5bc84a15fcc2aa54597f16e8cd8221787396e5c9aa12888ee6e546af1e09b6e37086ad6e7c1a2156581702f9815689c34e689410324d81014b0c8be4b05947082994566cc77a66c585722f985557ec8c257e4d971da8d95315d7e63155b9b21c8c356ddc6d22a959f30ba958e5458bce67c59ef16f8aea67b5a8309c9b751abc15a1e086ae12888f623b885e0c697ba6a05b972198d856e4c8f626a4d870568d861cd5b8f2c8983d6e2d7a66e14e9b1e98e991abc78226a9b6e370468b1a286ad60fc5ee60f59ef545958e30b8c3224299ed6e1cdc226a4cdb33689a96e0cbde1615b7f191863e1c74d372f78d356decb221ef49db2768b8d66acc3221c99a9043c42604343b715283b5584c8ca09a85ce2ec82e658488f615f5b772ec857d6dcd91e07b583360c8e3128aca2a1c45b6f0aa9516056975b0c7831a21d975953ac55253a4a6f29b8a6228058b320798b16abc7ae128521b6ab8dc13dcdb6e3dc87ae4865b6f1e987a23e05b6b2b187de1c454470e594451efc1761ef9b671b387516d8cada3064827209882212e5a4b0f29a4953ac0e253a568f262968d695c66621241830609a555fcc15a5fc88761ce5b5f2c887b31b387b260e5b5b17b8225600c6ca05698016d5c1e22da581b1a19819598c97259854d725394d66695b031549b015f7caea5f794d914cc49a14c57ab54e97a920dc22220d5b530048032094447311c84096d3d5be21488d654b5b4b2b29b116d1c7a21285767212976656f57ff19f8e9a37082aa5ff5b2f32193b76cb93b5084c236084542f50c8c4250b5b430858dd56cfc41a11e5b3b09c85b60c7407f239824601f5b372598c761ff89c56cccba2552554f590888e55355b70b4821e56d5b2f18293a9181d3be18193a96cac3960e485796c9cba24ec569b2e896995f0c96e5f05b2316d96c5606c1766065b1f2b3844d6c6c5ee52d5b170198255361cd8633b83116c4c3aa6625b0f69384416c2d91e07a5b0703181e9694cd6669442130be82116c0c0ce09082b5555c5b609c95556bfc7ea32549db2768e015ead7aa00e4df337c83196bec5ee61c5af725887e626f4eeb17b8db9198c2ea3ba407f198806265c852a01f58231d898216bcc1361c85aef1ed89bd6bac8e226f5ae71b4842a2a95ae324086f16b3c67e6b35adf1549a9d1a3c27e1a35adb6b4893d1afc0e21af5acf05686ca6b3466b28886696b5cb9e2e58a015bac4461108aaa5ba4d7354b8d7219b5acf0c797ba6b35ad32fa95021618aa3) (q (packedGroup 6 0x17f81ba23496b658b87ce20b912a44b9a6244c482f5a289660d88c7e714827219b872621f96b617f81ba234962e0b4882d21fcfae41e906614f96b61f3906e2a490711c9d68a17f81ba0d8866e2598c7e714907e0b48272234968a31f91421c987c25b5882f3f8917245e853e0878cbe554472709c968a31f8fe2461853e2a48d86705470b433863a25991661c2819a0d988e21c9887e26e907e167976e3ac8eae450915e58e8bde57b91963058b8a2e78aaa20b918670b9b5a46a482f1d787c25b5917245e811a20b487f31889b641f85b609c8982526859e3398cee46a914232a8e362ec9c2e58e957e30c918646588fe2b8880619e868621f88be45c48075d8875652791791c9c72631d91a11c9d16616d8272238896626e875e1c9962e5b594b241e916e46082d2526859e19f815a0c88ce633b913e2b88d8238d963a1cc919224088be56099b24698baa53b4727238896626e916646896b61f3918616d875e6db8d62056975a1c9819a05189822018e1641b916a0b4895a04686ca4ac96ed385c15a6ce8cee38d8ce6360872616d8272066867e35a87323a78ea224095825c28f651c2cf6218e870a0d68fe11c2c63a43392ba0a38fd245985b60a383661c2907e526859e1658ce633b8d8238d8e1626d8eb23ab914246a9b32093823e2ec8c326478ae22ba86de4614e17259965a38387ea1f48e62458914e4528e164544e6368891411c2c8d20a3836645989663188bd21c2965a38394a61fa953e5a98e6241985922b790695a9c59e1658e966d691252b7c5ee2b752bb46891660a390ce31d96de708517718396b25544d4302788ce1508d420a94eab3189a6d1a0c48e16e99aa5a9463b18e90ce1a08eaa6489afe31f8fd370891653aac6823f89b3646894fe259917a3aa916631f8bf62719196706907d3aad17a53f86823f888ce09c9b3646885b61508eaa46a97a63428cb646182a61f4817669e4eab3188bf670846836cd91a253f89665a299da238993245991aa26f917a16d87d2342918518ec63a3d890ce25988e226f875e5c0968a45999da53f85b609c907e46891aa0b4859e2ec97a670a857e4508d6246188f2240963a1ed919645e864e04686f518ed17617891aa433907e3d882721738bb20b4857e2f28bc623c94fe31f92ba4ad963e22d9882368868218e93be5e98d8a32d98462fd8eaa1748fd13aac09e5e78eaa711919545dd4fe459917643391aa3d88fe209a97a61509c39708cfe241f9bee465517753f869a3189642553888e16994ee2b88b2245d47bb06487b919bc36619b9c21527c1525275c532718e0e7085c4f31d962d712d76e4575c4720d9bda276ca062765c17705917134bcd2e5685c431ff8c95568c26e12795a170fc9b64c35c3b32d9551578c27a0cf95e170dc272621984170cc5ba5e985425a95c2f1e19c2966ad58e0aa8aea1e199a94cfc15a1238d8621d933d70ac5be0c75c2735886fd0cac27a05b83290c7caea1cd815a0c754ff53f9171653c11a4bf54ff7099732653896653f814645e907e3d89166046848e4bf595f16f995d709d6b6468594f6539171632c26a361585f19f8aea05698ca6175c230d99c1f17f81b958ac8ce58a5c1b19388c20b482223658d92461811a1f48f612a4c15a1de867e09a8a925545c1752c91794bbc11a4bb5177433827245d5c1314a99011c2c96626e96422e88c0a58e9b3209395ba0d9870a1fd9859356c8be193876219f8d59703c5425b6553f00d8016094953d6b3c9162a956030d5967d2bbcaee2a94c0b2e88c094d6c5ce2ec96014d5c8ca366518b09c9356149517f00b80360c098b1214cba225b8cc62149b4e616935a14549cb0d689c945dd07e3d8917246182d20c84f673d9917645f9ace46256030ba9601702d5ee2e296d95b7cbf65b78e0d0b8c96e2f482e157dd5f65d55c0706886122fd54f324f8bd253c5c0323695b96ffcaca3be5bfb1238b2d614c17a377442f09e9b02154842e0b182be20180ba08d985138ec54638e473733b8e363398d820568aea1cd5bf723787c263198395f7d7de6f4cae230c575b35e8cde5d652c36f492c132cc07a32c535f31e935d6fcc3760dc827a5e85bef16d85426575beb03581e96f9c67e1de87396f8cbce30b57af5eb87456f7c9722b68ef96f6c22220c5bd716f96c5486d21a55d5bd336282aa608597309a82d216f857d018c16e057997201881e934ac34a18848372558835315cd2a3155bcf0d499516f2c95608883095e5c77a5e55bc70d4963d534c95a04694d16f0d69e56f5bbf25b893d6eec2f609e833e0cb539709e833e4e55bb709e85ea5e85bab03382c15b4c57a5b485855f1c05e0ad56d30be8df95b0cada101551f10689d5070c1c226a54cf2a99ad52a5ca961b8534705b9a39350d5f23504e0b1ec84765334de70b4972238296c11acc9722b697c5073c6ce53386861c581ce1ac49d70bd8bea17c858526bcde6341951e27589ad4cfc6ca5b487314b6d3464cf86a24b6566b) (packedGroup 6 0x4d18e8a52681963b8413f3978f060988ed200880e63c78e7204f834a3a281973c087663888dc2545984e1768f2d04fcf023c182623b480220398f1e1d9836e0bd8ee23978f1e39c816e17a833a09b854222497ea2128f15039ce723c080e63c9813e1d8819504fd06e1ff813e065d6b63bd413f397863e00580363c582560889381039ce5e3c093723bd8d9641b8f15008cf06005802e39181c60c68e720c48ee204f8f2612383220088f02050994d008c3223c182623b481c60c68e46397801600b80225cc8ef6039809e0d78e8a06591490d7c6462079a190c8c3120988ed20718646207836668681c60c483663918ee23c182623b4831a04f8f26123878639c801600b8f02050811a4c389b2350413f3918e5e39c801600b802204f8a723c081423bd80e6046876e02792c90c4c31a008802e0c481960989bce3b443133c182623b48e460c6835e0718e5e39c83223a2826a0b483123398d821ce8f261a88d863cb8f0231c94b260d8ef62b89be51cece4604f8a723c08d6a3bd46a33088e720b481c6397826a391831a3c189fa27b8f262c987863618aea61793421ce8f010d7c1520568e8a0c8c2f6322431b0c68e8a0988ed26008eb10c6ce460718e5e3c78f061e0815a09a8e720b4978238841c73c186a20718e8a3c78e722538e461e0815a09c8dfd071cf0639186a23a2815a008802e06582623b489fa27b88e207183220c689626bd932265b8b2631189c24c785b63b8431b23883226bd831a3c9432339c8e46005802e25e8f01071ce461a88e8a3c1815a008802e06582623b4801639c81c60c68f2604f8f02050811a1db92f23ac89b226d9bfd0c6cae22ba8f2e2fa85ee3188c51071c6a23a28e720b4835e3b88e463c1815a008802e06582623b489fa27b81c60c68f262c987864cf85ee3c0827216d83221ce93350c6ce720b48e460568c6a04f8f2e3c085be1b2876e5ef8319071ce72391815a005802e071813e3c0814204692f5071c15a18f8f2612387864cf97f24d08f0232987da0718ef627c80924b6473b1f68ef51a8c2623b486a25768f1d1a8c2623b486a23cb8eb22fa8cbe17c98711a8cf0639187820988ed209e8992191881e3088bbe22d88e623684a23bd8f163718d666868e723d98f01098cf063f482623c9873a3a285e63cb86a23c7877e39c886b2538e151a8cf060988f263f4873a3a285e63cb8aea27e89ee2c9968a31f9bc60d488de27c8ef62fd8f1618f801600893c24f2864e1a88f024b99922039473b39c82623c98f061ce8f1e253877e62389a91cec02e00d830e15783023f482623c98f06005864620789ee261968a41b89663eb8e5e3c5825653c8f2e0888aea5f693521ce836239142633f48f064548cd63978e723a88f2e2f397da33995163608dc20988f1e41b89665ad8d2e320886a3c042632328e2269d875e0988f013a8ccd6397830e1578ea23eb8f0244f8f1d335d68a3c7912e5a28f1e0ba89fa27f89ee27885c209c8cd63c5963a39c859a52251533a28fd239c8c7a1668ec2453c5de630514b05692d525ec14225e513f232988e69d51330d88bf544bc7821dc8e4667d8ef541ac98e41a4faf25989866558fad41ac5e63eb484b25b863e005803641a88493bbcc7a651486b21a8f9635a8eed41cc33e09e907144ac33e09e96813f4cfd23b8506b41a95b941ec17e602982141cc5f66504d5f0cf99411a9c77e6288dca3578dc63598946231867e1b2864e1a997fd41bc63e00580366779a0a41acba20944fd31658e713ebcbd245f4f6719394d104fc63e005864600b813d3b9c7de2b396691f9c34e6bf47171ff834e325413f25887e61c4813e1c54a7318f864229c413f2b3813d3a8cbd2263897245f4e9f22e94e11cec15a2f387861ce4e4b3709a75385d8325be4d93604984925ec15a4bb4433177843121ac6ca0ba897a2549a4221a8cde5f68e4921ac26a21a473b33b8e363398d822ba85ca6e68739351c5b230bcbce2ba8c2d350cbde32f4d2f1f9826132fc9920bd98b1323c75e6798ee524bc2d25fb984922cc92e24888b12a4c91a6804a6b0568ca65ab49bb25889b928dc96626e4983564947123fc2de233864e0468222364437f0df8a36323487f09b8a691a0c5c62ec8d2e5be463b18e866e41f9646241834e1c9868223888d253f915e46891864658fe2365917a6488c7e5db468353f964258f960e459915e16a86811c9c34e4d1468346a91a24618d0a45e466f18e907e19b8682654866e1a0916621f8f62577872521fc5f2553472753f91aa1c985ba31d85ea4ef480731f86311a0c66e7128c7e2fd9ab119bc352712866e0d491660d1870a3f8868270291951a0da225aa466f0d491660d18c7631889b63d891aa19b870a16e91a21c9848e1a09172183918634e8d461a1958e32a9bd2201482f09b8d411c9c70a3f891a246a826e12385ba45d470b1508fe119bcbb246a463b18e90ce1c283623d88726468968a259836231f9c5219b872621f82d209c875e))) (q (packedGroup 6 0x1448b8a20d910d330c5fe6e78b8706e86312a6cbde140839231e896e2f59a2228081065e6995a1a8c3ce4a043a331e98f625388ca14083a268889a643396c63708dca169951657c86261a893790e8c50218b8ab617f83a22a6979a03f81ba07c4a9b31e90c10e8cc7a18b8ab62b08ac6140839267a99c203e83a265698a633c81d22549b9e06acbde12a8b9606a8b85254ca023a9848a2908b6518bc5020e48c7a18b8d5a4c08efa30389123308b622a684664cd89526294cc317f875e33085a641953031409526356862e0e48c7a303935a4c0875e2d88a9a1199336118895218953030c3894e23289a23308dc237285a654595f20ac86a24c0535b31e8c0e356862e3878b964f28b621d78cc2169959d430c5fe419c1ba18a4d5b140839231e896e3be8c0e3058bd62e68a9e3a9802e4d48b5918bc62e31e89963564107002810635f88825d94d5b140896e3be8a923039a9659b8ba2430906518bcc7a303894e2328c7a2e28d5a2a68b621d789a237194de20d81a2443834a18b4d5b3568c7a2a4966e4434d5b31e8b8a08897461d78b621408466253822209b96da57e8536024862607b80fa5e645031068501254d3c26b59b9d1d0c9521d0450331e8aca2a4966e3568c7a0e485e24d685a618a85022b28c0e6e78bd62e694460fb9341511cc7a2b28c0e2e68bd6511450331e8aca3038e1e2e58502511d90e07893ca2d8535b356935a06853cb0e48ea54d6cd5a14d8c7a2b28c0e44c8ba209d93794d0cea62d6427709d9342232935a42395b6439535b2329359356cc7a2b2839218986320d8834a11884222d88b5a07887ee1fe87d628580223568bd62998a014d6c59a42e859a4d69061356c39231e8aca18984622d6990e2d8875e169802231e8a162978aca3038b8a0ea8a665c7935e25093ca4608d5a2688dc254597f641893eb16690d94f2d202406908e33090e5208ca3e20853c32d88a3e2da53830789b5628f8b612f5c96e2f58b9230453371909336008516f35f8026002896e66480f223598593a5c39645b8e953a9cb0a0088ea54a0cb660768489497caca6624033004803209594452a1c02a2a14d5b4a093824a48d5a497538340b926e42790fe4d8c83655699292bec7d62be5353299971d4d0d9623ee533f47191c2475863e46f514725b9509449c026003814942fc81a6ef506744e914641991265bd90bd4cdc7d61d346c305e86c101cc38a64f8192008807205e532305b9b054c7c8da4bd531b1e3864e1be530345185c617390d14bdc96e28c9c1256e52f335f966664652ef2c68bba60f4cc309a88ca33052e7009998501cc0725f152e337b8b45349c9726d842b72ec8ce234995a1030c35603082b51f8cbde5ea472312a8b8506dc7e22b6872106bc1ae06d46b319286b14b7c5ba63c52db4b6859e164908d4b6d08616591b14b5c5b616a90e5454c25a454850d452c96e6b04e1b1549ba906fda0a386954906cc5f245241af06b81b206f92d506bd2de06b931906dd39e4b881b64c052cb325861e383471b25c87194aec96668b52b300896762c951931f49791460d60622e88c24114be72f88be656a992d45ec38e0e4847d45dd04640a903218f902d35fc00a35f516f6d484dd45ad65a0d95163035840d221c35a60344db13684d636f482329383fd207c8222078a1261b488322088851d0c8be59e457726288961d0893d139c4e613584d2136936115cc57615c51530828255452c2f661a513f2fa9b5944bc5f252a4dff2538dfd0dec5ae5bc40530148379020c04202049fb22e89f941ac5da41a4d5b2548d592bbcbe62bb506f02e9a493f4c3566fa4faf2309bd93d9cc7a5bf4e9f2528e9d185c616701483723088353c1da060084ef705c9a25040c92a0404aa30428aa13a8d72a0084e4b2449ad11aac3f61aa4e2309c93e937ac2fe5404de704d9b1d365c9726da4d932319b45360c0b25a14d5f2599ac9350c96e6ae4cc32538d910a4c79a62d40ab0a480a90deca0e330837934bd1c2476879e3da4cd725a9a5532fd49222b95c5315cb225394c3b17d8b220648c565398c3a28a4c8f2c8827a17d8192539833a322c8a65da425f2f48c5e314422b097803a09f8de9045c956045822a0c24c83174965d31cc9662f79ac9271c9662718a36238836531acaea6264c2762596d92fdc5561884a73024948d27ec22257949c309e8d5d25ec96e350431f1e1831d1cdc7861cd48731d9894a2188872268980a536473b0db93911a8c8ca0878de518fc8c660882aa392435f6fc9a390c8cbb20c4431b2ba8bb230943132ba97ad098c54263540e70889755008c0e600882623b48eb2071c1365b04197224884904fc59e52240e700882623b48f02039813e3c78c8e25295e23a289aa3708dda33b97a63cb95e23a285e23b8949a39c413f0398f0200882623b48f060d695de3a2819604f8f2d065c35a676413f4dc8ef60d685ce3429b363c940e73c180220988ed239780e63c7813e3c0876639c8e223709516) (q (packedGroup 6 0x44d41d73ed90221678ff5031d1fa03181076009195040caea5d340c7031903e03bd61244340c717692a1028d0421769011022d5821509521013d7ce23e97d500dc362668402f1728c2d009c9625a3401b42689a5005c0061559601002c356155980d001c00a001801a2b28c7a3038a9263f8bde3be9146162400b001801a63f838a31e8aca112800a4e08c0e28b81d2013971e4d7896e6d583ee0788b620d8813617f8b2a06683aa29d83de6eb825a140800e2b88b0a4cf400f13084d64dd400b001801a63f8c7a2b28c0e28b838a18c81a20fb8bd64d0400731e802e001800a01a8016152863207881de00340172899902303400f2da8b6663a854a39e98c1002cc7a00b80260688bd61528002001982e57384de44984b5001c02e31e800a005862e2f580266a3854a0008e9635f93fe2e6883e21280062fe971e00d8b5a0808a4e6458401001cc7a002801600b862e2f580266a380024af93fe20f884a2e6854a35f8e9625b881a60b8c162ad8afa5c686e24bc893e001800e0318402294828a0d2832618a40372fe971e2d68a4a29188b1009c0a218c4017005801a0028c7a00b982e18b8bd6022802600d80a318983fe103846e0284037184937a13784b612c820e6e0402731e800a00b982e005862e0228e962f5896e2ad8ac218c862a4de84de1ad84b612c856e009800e00d8bde5d98afa1b88881022cbd66888851005c00a00b8c7a2d68b6a1f5802218b896e3be8c0e25b8bd62e68ba23058e9612c971e137937a208400b00b8c7a17f838a0228a2e0028b5a041802e31e800a0228b5a28b80ee0ef805e18a847607a400b0228a2e03b83be01780160e2802e31e8ab6002863207e81a20f58b522f592f6280888a2238a59002cc7a00b982e0228a2e03b83be002805e2ad81023018bfa0039532006834a0758d1a0c0410324786e21f58b6604081ed075c5fe2209c1206e40ef0228c7a17f854a2e88b85022cc7a00b982e303808a01e985a28c87fa03798e2152847207b408b31e8c0e2b0838a00b85fe03b9aa213f86320228952041c1ba2f58ea503fcbde162408b31e8c0e03b9aa213f86326308ac20e285fe02283ce5c7965606e40ef31e80f218b408b190864600887d6514404f191933500bcc7a013808a0d2838a28585fe18e81ba25b8bd60fb86261698e6600b8a665c68c15022c3ee18c404f013801a04180fe31e8a16068854a0f883f62f581fa1848e963a9847d013c01a041863a31e85fe2ca819a18c86260d281ba1698e6625b8bd607c81d60f9850201393d64f9932a0e893d1013c5fe01394164cb94021348089013cb2a1258d123438cf634186a2013839e03b89ae5038b4e502404f01393091a8d2fa013c4d2013450350694224cc94060e8c49626b8d0d041cc7a17f810618c99ea07781ba25b8bd607cca1629983fa0e3971a652410703f81062d38ab62b1810a31e8a160688a662f58a86280410b19086461d28021041c0fe31e8c0e068854a000896e2f58efa30584b224c84de210871257340ff31e8b561f5802204186320fb8c7a18c81a23038a1625b8ba203f8c15041cb5631e8c0e1f5802228585fe06e896e2e88c1600b80ff3a5935100bc38a4d4401b31e85fe140802e03f801a3be896e06e401b03f850217f801a06e40ff59f854a31e995a59f801a6e7402f03f810a1408ab600b81060e48c7a0d88626670979a002802607c801a095846211486a268f89522d583f26dc41f331e98a6042c54a00b839231e9b9e00685d20e8995900bc64219180221f597d1006c96e1408c7a268810a0068612117846203f81f207a401b00689a231e85020e4862a22d9a9a00b83a122dcbd625b83923038c162e68bda2a793ca00b9a5a2d68a42280410b03e89ce2a78c15006c9a214d8c7a25b85021788bd644c881a041810a0e48e1e2e896564f28c0e589892224e8a9e03f885259b801a00b861208599065c79a5a29488b62a6920643885c64464a9b2a6901642298764384a9b432984646749a331e85020e4952644c81061898632117846211493361a88e1e595971e29989532a68b651a8d13a456859a41d462f7079ab115ac1a262943a32b08c7a6e78bd65c68ea629986a1041c5020418fe107cc3f62d6410b31e8d361fb8ac65498b625449661041c3a2140907d03fcc7a18a86321408ac62ad99c25e680fe04281f21fe81a2152896e45b8bfa04143a3140862e2ad8ac20e48c7a0e889ce6a6802e03f856a26881f218489522f581a1268c56a14d894e232875e2688dca57c8aa2024829608780012a8c62e2d487fa15a85020e89a9a03f89ce2ad8ac22b18c7a07a861269686126a6802e549839206898c20f3896e5c7810515ac62e31e862618c845215a8b562a6c1e6102456b18b83a21408c7a189846218c9a9a00b85fe2d98392299971a2f581b90e8c62e2b18ac22ad83a21fe8b522d587d60088aa22a688ca253875e2688dc65378dc231e98f61408cc2068951618985a65e6856a64a800a0098256) (packedGroup 6 0x6359199140c44e13fd19a6358fe1016c82a095805a01981ee113875e1c2919a5fa8fe103bc76e03b44f32c8802256a44eb1fa89b9098c26e09843bf31c86390e7c39e0ef84df06a80d231c919506ac1aa4a641df2ec936506ac1aa077800649084de44395da03444df3c58f12490949a3378cee3598e3613792a256096fa16788f224091fa47391966c484b60ea841a2b68f9649b879e5ba44df4908f163c4859e473859613591f90ffc3aa154835a22180d661e9b0208d84c9077c00649092920ff894e1e581de26a44d717b8c6252d9ac657b44d312a9495132da4e6c244b710682121548201125c5f20d741ab06a929911fd16a5fe41ab40f839e06a859604191f906ac39e44383be16591fa0b494863378d663338f163c485421679556473848e18e8f960ea81c66c498be2b5926e2aa8abe044895a0c2821606a8a024bb92a22ec989a65c8b3e2ac44031c9980219b43e74d2936e26d93690efd03e0e7929255d81df1658dc247e951652681dd0e8d49605840d316591f902fc0d202f87e10e7c006490427f17c89d632f84660d7421b16791cd001c00642a40731b68aa5001c00601c9622443839e01c827e49b821a3e585da23b8dc2545984e4a8432718983036a78bfe6c442c709c984e1738bb224b8ce213284d657f427f001968a4a4421b01c821a00141f31538c81058c1f252b40a309f82c501cc302001807205880a10c0c00601c80a20d083e507dc24203040a301c839e49b895a001968a0058f9602890de47c879a17891fe5a29b8a47c40a344380065a280720058f960e7926e25685e207d96f61e680a107dd8464a5414735a97ba198407347e800605181f63e583025a283a23c28f0e16691ca0d080710c0c5e60d0859a474854e11c41f705181f6001414705180065a2830247d910a5bd928d0c0c0065a281460e7926e256830243791f21e59b890c0c00605183025a283be44143036118147178839e00191fe5a285e24a5929e49b879625680a333680a103bc11a25686ca5509c25001c0ee0018c7e15a40ef03b800631f83526ac40ef47e840217892a1028d7f6444400742a80a20c080a2001990a05140a305180ee40e80a26008fd90a4c11a0a440a303b90360e7926e1e5814615780a22569b8a3f14303068846d03bc14603b85d6600830103bd29205185da03b92a10c0c5fe06e9a85080c3aa61e9b0d07ec3c214c414747e929205190aa17881f9051c39e49b92920c081460018f960c988ed051c3024a49182051820210ccc7a45341470c0839e49b9292252897631b80061798f960da811a23b93064ad8dc205199262b2863213c95364f393ae4f186ea15843034a491820e7926e0c090a605f8327370951656390ae17984310c0d292460839e49b830240e817e370958e17896fa41043034a4830255d8dc254585e60c9446f17796910e7c46e0e78c7e6f7863911dc93224d98d90e7c39e47e446f1b983fe4a4439f11b863a0e744335fd905d0e7c46e1b983fe4634073153827a10c85de0e782ee090807268f446f0a292a206884021b983fe4a4846e11cc5de188446f0d48403611910d0ffc0c642a43ef6239aad0fad9f23709aae219886233443d71089b750e7d6a205e83350c4c94e3f740c7031839e17880c60c483ea0f581f63e592a20e8c94e0e892990fac0c60c483d60d08eed0f9cc7a166964e47343d74a883bf5bd910d0e8c7ae385431303183120e7c59649043130c480c50c9d7f64434313178903e0c0d9ce4a8428b25c8ada6a541fb07e859a474420325389a6370951656397f60fa41fb673859a3fd40c703190a9061c7822ec85ba66a8ba62ba8dc238b9ba26ab40c703191f9058c432246893a4d79155043c1261b582fe058810d031c0c6080828a26581fa44395de57885ea6fc8192008818617a82f60848bde16397aa161845615480cf0ec80cd07ec1fa0c0924107ec1fa43c40cf03383f90c0d8020c0428b49b820249083125ae8c222538272526951637089aa0a2929a1df8f966de927d0c4c5b652695163709ba64a88862231989a4968ae21ec927e1ab8f9607191950c0c59e44d413b04e9539080c0c649b9622080830217691110c0c27234d821a3e5828b4a692a21eb8dfe054815a49f86ce2c897e660f421b17481a259742030809622443420334d894e2ec82e662688c64a68ae22ba925a1ec927d07ec59e43541f3542844507ac40a13a8401075c75a22a97a1032c34a67440c749b80c607590aa40f91fa12f81ea0329242041957637095165268bde4448e7e3a090c64bb8ada69f841a6b19b766b540cb09b957637295f2370958e34888ca2ec961203285425d585ba040d58248682a6610821a1498bc63408381032cbb22f7958e0aa89722658ed63b6923e43c82f617a9616224889e22a82860a09a1a5a397aa1b1922e040831205492120d7865a032974107acd4e4a89612077c10644341d742a80c6075957637295f24d591ae55d8dca57c8dc2545935646d949a4359802))))) (q (q (q (packedGroup 6 0x2682f617a8fe26ee835e1618212154817a11580cd12dc56e14341eb4668596480805217f980207a904612d837217f85526c48aca6cb44b71659202466980207a90463c68f1e12d409b16580990a7c0524aa859648391aa5208dc2545949a600912107fc8e61af41c32b2840505cc306070409b25f88c22059c0e09b809a1508bb216e817232d8cba57c8d9e18d8a06348958e53798420a781fe149462f2ec989907fca3a07f46132f09619181cbb231a460303582c208045d71e18aea66a92e115bd4ba14245171ed9761105c3aa62f41ff2dc88c225f89562059c462e38bca3808c363248a8210581fe24344ff5208dc653788ba36f89da20c44d30bd85ea53144bb0649bb50e8c7ea6bc42c30e3838a0fe40e72ec897e6138272543409b23080e5016c2f617a9615014c0524b6859e01680523ae8ec231889664508efa2b5913d016c59e016805243682d2026948203bcdc25459485026c0520cd405b167805245098024b64053016805267683460d6809a2f4898e259917e318859618e9b963058eca4398f6e5928b9e2e58aaa13b91ea03b8b0e47b409b014863a0268bd23578f263c884d5026c052318805a67688e228d83460d6863a6f78bd22598c162aa95ee2e7875e12e848e02683a2526827216d8b2e339892e14d8caa211821651d8b460248ae20b088ae491409b2aa90fe3bf8f0252684ee3398ae202644bb3908e4644f44af15483fe0ea89e227b937229e9161125c48e3d84467565830910ecb96687440b52683a317b8bea106858624d8eea12a9b2a6be92ee3a294963069ac65334053165840a014895620a843a22e89a637095160e8949a43943a317b92ee6be8eea1069b2a12a949a3a283a110ecf1a3c792024bb9afa3ba841a1348161102c052255919a22e89a637095160fdd49a43343e319394ea4794053255805a0fd88ba17d8c8e41c827a2698dc653783e254785963db91ee37d8782482848e0ea840a180942601493dd102c55250793da014c80e202869a53a86e6085805220c43e35c3805a323802217d827a2fa82120bd97a2163978a0f8912d0fdd19a60081490f8c88e095c242386405b0f882563ff822e17f855a6e4882a096805a318937d0f8c25609882560168e5a39784d5023c1522b8808d095c05a1508c25016c2560168fca16d80f9095c05a088882a46095f6095405b5c1805901bc26e150806d0cdc59e475433316790d90cbc59e3ff42f316590e5098c596406406f6358149016c5fe016836e0958dca57c826203e860201b426317f882a0969b9215687c608b934d095d48241181eb6fb911503ec82a46080fa088826e1509876635911503ed0462288fc901bc05a01b82f216580fa095882a07a8bb62ee8c4245e9b120988ada267406f17b806d07ac1ea14042f317f836e18141eb2c880222c6805a07a853616580fa6ca9ac66878256098d4966c442574338fe209a84fd07ac5fe1ce805b016806d05cc95659495663eb405b01685fe07a855a0bd85f22fa858e5858c3a22b802257181722758426116885a017840905cc2f617c961622b95c60a08bea05c41eb01685fe0bd85f22fa858e5858c3a27588ae0a0802210995c644b845a125991607a41af0888ffd016c05a4b685f601685fe0bd980258582666e484fd05cc2f617d858e2c880221618466116842612599160fe406f16580f9016c5fe016837601b838a0ec814f17d80de5a880221b0406f17f805a0dd80de01b40fb406826248040df17d8c5606488ae0cd406f17d85fe01683760378cbe20a85025a888ae2ed832e12e893a314806e2848bfe4e485160f882566af8e1101bc0de016802217f837614088ae0cb893a2468bba32f917a01b8c1a6b584225c340df2c885fe016837617d80de11989d64e48536165901a6379201037c02217f805a0dd85f668e8332246893a0bc80de4e483e20fd847a6a689ce2b6880a06b85963db40df01b8c1a0e49ac5023c0de571405b01684ae10e817203e84ae10e805a05c94f60238d1e2ee8c55023c4ae10e805a05c94f627c808e05344af20a91823c68e5a08895f6520443b05b805a12b8a12008843a2a3967214cc5f6140cbd231644ef53b8abe59c44af05b84ae008805a02380fb0f785f6122408f016882a2f484ee113812e03e85f62168c5a2b497a237788a62ed84ba6c5991602383e214244ef01685f62f48a2a0bd970d12bc16e10ec05a053c5f6121405b2c88059052c59648040df17c88ae5e8405b016838e0e485f605b8479016c05a28f85f62c48a164ac405b0088a3e2638c4630f805a3478bfe3008a8a207987e68795ca05b80de0ea83de0538479037ca8a61f84ae05b80de28f881e30f8c462638502116814e10e83fa052841e07b84ee1aa8039140c47a0f882025c3414b0a19a4501bc4465c3405b30f8c460088ae26b1816e2b4802217f8c1a24689725858332224826622a828601683aa0ec97aa5c3405b008805a14685360f8847a14080fa693814a078806e2959176) (q (packedGroup 6 0x412818640c40df17f80e604392da17f80e6043829e09f85fe01481aa039810e0dd80de165814e3db997e1eb848e4e7427f17f80e6052810f0dd827d039c5fe10080e60438c864b685fe01685ea51f855a099945616e904e38e91dd043c0e617f805206a810e4b640e710080e617f805206a8c86688840712f85960c1d01a040920d065d4965a640e72f4805206a8ba20658402165969a482901a4578aaa2b680e655d91ea0858306371879669480f1065c5fe043c5f20bd8bea163805a065810d100c14a3c68f1e01481aa17f810e06cc05206a85fe321859e68891d5043c05a0a08286224896e043999237e81b1043c96e0bd8c3a2068ba20439ad90f9d71e357402753e953a00943e30d6973d0e6c17612042975268cde33382d216d9a8223c830a18b8ce257c854270d8296021838201080a50e3c48e20b437f5cb8d260e5971d0dcc6421d3432b0918cd5069c57a06985850c0c26a38e425b16e8089053c21609380e6395814d06bc23a0918179055c5ba342410355d8dca57c8dc25638d222328bb216e854209b8102039410f570810e5a7413b0cf8329045c74e00840e7150956902bc38e0e4847902ac7fe272406f3cf93463f2405301492da167806e02b805225583720398eb63af863a31c91da1239c2e4718bde3ae8ec216f82d20668bb218b97a652682722cb8ae22b98ca63328d623628cee15f811638d89022f181ae0c1813a34b91c237c8ab20728aae1bd8156326864e02a413b2f789662b697de1ed976253e840604e857506bc956096892e47040e701492da01481ae6008331026c48e18e980231c911d014c0e601b80ae0dc863a0c085be0b4830e026805217f8bb218b827261185fa15f8bc235785524829392123943226d94261e78b3247a8ada50a43030f880e601b80ae0dc863a16f82d22ec97a609c8b2e332857e14d81162f28bc65e98cca18b841a0b484be255882a6c483aa66f8676044830a085830214293e650d849a0e6863628385220df8cf90f8c956039806e0dc863a10682d2026860a15483aa66f8e225e981121268cca11940e703982f2014806e02688e209e89862ef834602b819a18e89665c089be1658eca09e85520ea825610b82be6018ada08d80ba66d844d0a7c59648240e701b809a57680e602b83722ec81ae31c911e12395da31c911e10685526c483aa66f8aaa2b6811217590fe440879e30a8b4a29793a610390fa024931a32b81c906bc63a01b40e716e8371026c4be02681ae09884be02681ae255806e02b8372066863a31c904a17f830e0d99c2e40c92ba40a87aa22f85be0b488161069a8218b97a603989022b88d6219e85160ea96ea40b41af0dc85be0b480ae255822255e826a64a892e3378ce233394de57c81163eb962a28186523548e062e38b6e2eb9971026c1ae12f83720268261096c9661b38d262b687b62e28712192883906bc4be0dc806e02684023f240af02b81ae077c59e3da41af02b837201b895606b88e264c835a077859e18e92da4708c7225991da5b389be46f875e1f4864e47199ee2ba8d622bd92c1077c06e0d699320dc859e18e92da47090da31c89064e58cfe47691c605485a607741af02b837201b895620a85fe09681ae167863a4b68ffe2f7829e43682d216f995e64a93621828cde2e28cce5378d260f99bca3eb86ee470429f51f829d06bc22e06b40af02b83e23cf806e18e85963db837225585fe576841a3d685ba0b48bb25e9827215f8cca35889021549b1266f8aaa2b681123e3830a1bf82161d7830227143e312f809a0dc40af01b863a16580ae238835a0f88eca5c084ad0f8c06e3c1841a084855218040af165806e18e80ae0f89bee40643e301b8c72106837216f82d212f806e255809a18b97a64129a820f88ae235881c6240903240b8176530902a0ea878e5ba40af0dc806e159835a6cd835a64c8f0615b95da05b89062708eca48291ea02b91ee16987f6115456f3a184ad159c4be01b856e1c9856515bc09a40645670268fc913fc022647445734291e50f8c37218190490dcc05201b863a165920e31c92ae0dc912216791de6fb904e0f88fa6123841a52682723378ce635988466c499be2aa8ada044927a1e78d864c68b4a4a2926629793a50f8cf2a12b437301b8052165863a600920d0a7c34e156934d01bc06e4b6806e0a7859e475914222e98020d7d77e43641eb16791dd03ec91a24e9545033d0ce6f58fe101bc1ea0a794823718cce370958e16580ce01b915e406958224280fa2b28ed23b289560ea8552111990e10881120c282166a79ad6299856503ec0ce165829e07a806e40688ba5df90e609e9482370958e5608bc62f28bc224085ba2ec8c324578ec63b38dc635984be014895617f8c86482964a2b991ea13f879608583060f886f5033c0fa15480fa08480ce600841a6d2829e07a805217f8c860d783724ed435f22e977e3a2860103ec0ce600829e16e80f9033c29e07a8bde5208dc254584be17f83f63ab8eb2) (packedGroup 6 0x2e89b32031811a1e7848e1509a0a085860e19297b634f40d302680b606c801a2349642318819a17f884a0d982461658ec9022c09a06c80b602680d200688d271380c6165863a4b6920a406920e2b6848e0228bc25a640d300681b22348c625b5802252c9c4e17f81060918eca3968f223bc85aa0e3409b04f80d202d819a006859e18e806e600809a58e91c234b91de436895a04685ba0b482725e99a8224b8d6224082164b486f5026c01a18e980201b859e04f80d22f780b6066895e17f836663e814a2e89b325a69a0a085824e2aa985a68b814e16e809a24b927649a848e175409b026911e1759101053d12249e92ae41398ca4a2414b02d85fe476833251f9bf904fc01a2349c4e0348bde257881a167863a2b698023a8969a43681ea3ae814e1b387b600986661c440d32f7801a2348c625299a224bb85ee55794b62ed8b1204f40cf027877a07240b703380b6006859618e98023db40cf00688d202d834e590895e6ec8ef61c587e61c9829e031859647a91ee4798d0a48340c716a85ba483406305b80ae01840b700685fe02d80c658e81de0d69c4102dc01a234814a02d963a03380d207783e20d6964207a814f167996a18b40d358e801a25788d23d6911e0f8835a5b3910259090fa05581e902dc14a00688d217f884a165859e02d8f6e3da8f8e06b8e423d683662f784d62e8895a52682d2325969a3e99a0a337875e2aa9a821928d666b840b7006814a18e8596234884a25785fe0538ba26cc80d26828216093823e05982d216d949a3378ce233395f206a830a044870264780b6406920e6a9829502dc7021068d721fd98be13d80fe07b80b654e41ab0b488f22569a8249e4167192801a43f8e864479122439895a64785ba2ec8bde10694ae35c8aaa059910253d8d762c78936525858a2df8721059c76a1b28ba635b86f1053c01a18e859e234884a17f947e0cc92da3ae91da10685b65268cee38d8ade07a8bb270d862e2e983c22b8839a471414b006814a64c963a077414b00688d217f81060528f5a3e883663e9862e67e8aea3e4414b006814a2b687ea07181361c689325a692d9052c63a006402f0b2802d043c1922c287ce65e41075908c6213a8365034cba26829b3209389663188c0a11f9859031cc765b7406f0068c7618e8c722b292da2e88c0d016c59a475401b0068052034801a06c8059006c106031806e0068336077859e25385ba436835e18b9b8a1ab88c62b8879a47191be1ec80cd031c01a60096a901bc10e00683362538106031805a01b814a0b99b8a16788c63ae91be60680da4718766033414b0068331043c106308805a03188da006899209e82f60cf959a0898bbe05982ba08e803a1678eb9041c01a07a96ba01b40cf16791c1031c01a0148219006c05a58e80ce01b80524a4910e031894e526951637086e600689aa23b88c61d98f96496981a49f40cf033963a01640cf0148105016c06e043805a03390463f2904e2539562406832e014839e25b8ba252b8aca3f840cf033805a053814a6f582f1052c14a033c05a05380ce06a9bd60cc41ab0cd80cf053805a014839e01b81aa0338aca2f7969906ac0520e7806e25b81a9053c05a04391226c892a9016c05a098805a6008fe1040c59a477405b043805a0538149016c27e014839e25e8bde0bd896e17f805a17a889209982860a0858e38e81022e887e209395bd09fc0520e7896e01b859e47581ab2e894ae2b29199053c5961678305040c55e0438102477410f05380520e7806e06a859e3178bd2595810e3ff41af16d8f5906ad70601b41735748c59053c0520e78f1a3c7806e037cc5e0b8406f01481aa01b80de58e814d039c77e1e590fa440961e43f40df01b805206a81b205c85fe0398c86037833607a894e16790da4509b8a6f78796470417303792da01b80e617f80de0cd805206a88da09e89922ef8c860bd95e26ed84ba60085ea2f78152125858e06b997e253827e1eb81724e1427f3e98f9216e877e518424717d9a35089c27a0cf88e9039c0e601481aa01b81b358e92d9061cbe608940e7037814e01481aa03980de01b896e236818645295be1678b924bb85ee2fa948a10a81a5061c23a09185ee25b898e20683361679b2a37a90da3b0914200e949a3ba951668c8dc21a38d9246f414f16791d9039c5f22fa82f6163806e09e97a2263805206a88da20684ba4bb802206b896e452893e56f8e4a2e497b1037c06e014963a06a406f03782620399b22037806e0bc40e705280df17f80de321814e0cb806e03785fe32180e605383326f58302477414f0149a2206a40e706c80df039832e01b80de039810f55d8dc2545826e38e949a43640e7037806e4bb85ee2fa805206a843a5a69b2a0398e5e5258fe1039d576370951610283f5037d2ee01481aa0cd8f1a3c78bea10e969a525919901bc06e4b680de01b8406052406f17f80de32180e60dd830e01481aa01685ea6348266054819206c806e38e9802398406f01b904e))) (q (packedGroup 6 0x12921e23181ea085824a63981f7490922a5d18bd20a541eb025801a48781720328f86493831237194de37082aa459855e012899258e8bd215483aa6b7850a68f8b8a2e788260bb842e25c968e24f923a1b186d21d193262b8853105cc09600680ca3e1924e1eb894e385925104ec59a46e40f31e09235037c3965b240cb0129072025804a25389960068c8649392522f3813a1668bb217191ba307921e098960902bc5de1004097177804a0d08bf5012c0ae032821e012809651f9569032c04a02580c902bc096006804a46e40971798096232957637295f236680ae600804a45040af02588ca55d8dca57c8d9a253804a02588ca477849646c4097575901a16685e6037800602b804a3cd8fe64008bce0b7894e25d96fa1258e1638c885623187ae1e68dae0258ffa3fc8fce1b18ee5037c04a17988ba3f9894e125900102bc0f202b804a51f958a03740f301280ae00691b9037c0ae01280cb0068fea166900602fd80245940af0d2804a177991222480ae212806102bdb9e18840973fb859a402404b02f9802012801a47880be01282de03c80ca0258bd255d8dc635988ca0068ede3b88f8602b839e2e8969a0378d262aa924e48a87ae639811a08581ea1be40af55d8dc633389fa0888b8a5a58d2602b409703c8bd20329576373884623282de02f804a265801a3b78ee20258ba225b80de5a68d26493922a1e581720ea81f5025c01a09b8ee23b78bd255d8dce2118dca57c8dc65378cce232839e27e822204f9bca6358b8a0a6811214d8d260249a9202b83aa2b286ee0fe8442493845202541f711085f61078282645809505cc1126d08a7d025c4222f48aaa2b5967231680962b881f503cc04a032801a673925103ad52e09140cb012801a40940bf006804a45940af0069229012c43201240630d285de644806259b404b1798049025c3ce1168171012c04a02b9576370958e025980248296fa4ab409702b9576370958e05e80ca01288ca177899225d854a025920a0bd80be2ec92ad02fcbde16084aa129828609b8dca57c8dc65378dc23c980be49884ae58a929a08590be5a680f21c197c1025d6fa469404b02b957605e8dc633380ca03a980201287ae232920e12e854a6a7820a5cb404b03a980203280ae1eb957637295f23718dc2563817a23284be006854a0ea9a9e660821627789ea27f837e5be8ece3b191ea09b98e65f8829a0b682d601285a20258d3103ad1aa03280ae55d8dca57c8dc256382aa177801a152862203a82f606e896e2068bde16084aa12982863ac826e02f917258a832208591865a397c103ad576370958e5be915d032c0ae05e82423e980ae032817a090980255d8dc256396fa3db404301080e9099d63a4c7411f1c3811d08ac22a0944243177966e6448d2a2468892099853637898d608595be001417b2e28ba209040bf6ca8bde61f80be04140cb17780ca3d84023064802205e43bb0ee851a01984410a1cbf261840af41284d602b904e60084dd02bd04e135831237085de00683e2152862202b84ea0bd8bde5e8858622482861098e5206e8ba225b9bc113ac4d6137c7ae2538e1640644d717780ca3cf43e305481920f88fd512ec3aa152855e0b79a3e0858dd65a5811249e8ada6a4424327e800506ac27a53a8236090817a06a42272b8822512bc816088813e367869e0a644975de96f90cfcace04d87ee0cf44930db93bd11fcb2255c40632468892018446b20d8005119c5ee66b4457286866a2da444f0e790a910ec01a124442f48a921e1d0924110ac8c20888299103d0ea0069051102d0ba42385ca41844071cd984d100d6a21b043f76ec804e487402f00b97d90f8c7865d243d73e1921e1e492290e6c7963dd438f09a88ca5e1411707881150ddd24e00690b50d9d24a00690b1045c64219181150d7cad613b434f2f496490cfc91a60a433718f90a1067c85a0ce407b01a807a1c7411f288946d03ac0ea067811d0ccc91a24585f65f28c4d0cbda6a05d8b0a36d891222296e10cad056414864e417431719392410c1c6ca2ba876a0c1430b67c90f50c1c97e3698d7a38999fe1cb430309496666a242f31558c810b8c9fe06942cb1739a810b0c22200142bb1778d29013c7762338bb22ba867e01342830a082ee585429f10681a506dc3aa06d41d307481e212083de2d7418710e92ee25c8aba52b9ac60619ad50a5cb8a349427f0f59ad5098d12a1419715091d85a11342272ea8501086c7ee2b18b5d07dd8ee2d041eb19280f1077c956256926d073cc761f389c506dd1526a741b316f8ba611a8e3221d8cea0c541af519945a26d93b9065d71e06541ab6059851031c936031410b04286dd061cbf26b9416731e8629055c13606d414f1db9541052c54e07d413f2558fad043c8da0ca41070b09b65034db2a5ea40c724a8e4902dc8c641e406f1f281cd014c5ea043401b014801a01b84dd026cbb6569408b17d818501bc09a06c80d201b808a02680b600685964b691ea482901a) (q (packedGroup 6 0x80ba18886321778c7e3d540bb02e81a20009a1218885de3d08f52007859a6738f4e58e8f3102ec0ba068829a0a18f9d02ecc6602e429b3d780963d242976119201068c1a20a1cc7e02e41a3178800259f9a12068824b4ab984648241a300086221699a1209285e259f827601282d25d4984654581a24aa427700a908d092c5e20009a1201942476d384e5087c26e448920e49997f6528962902ec00218c40634808062445400f003944a4df40a302e80a1082c51a082850d07ac00262941a33708311063c00211c41430009a11039cbea54e8585019cfa66118f6d018d8464aa403713c8c59000c142005814206880361558002152806614d80e605081a21558002019818e179806207a41670928fb9018c166393806107ace6a018418f068814200d90b206882460508036155821e3ee81ea0639062427988e0e14247068814200d8556000854a01985360a2827609180e7166901a48084ce039427705081362b681a225a9b7e0184247152806614d8246087426b48390e65849019094d20e43999ba4794247541906242e840a09c8bb258c421f019908d059c68239d8061050c142059806614d81a21528002155861623492ca31f82b26f1859a2f584b2091826e087920e3db90e6173892e56d91ea23387da47942473ce901e3f085ce09c82d251382ca24b8bc2592900d050c16606888d21858556000854a01985360ac9bc64238142418840a42e82b65fd41430508fbd059c06609181660a18001059c166091c2460948066068800225b9ab6423824b1a090b9091c066091816600085560924167094806614d801e025896e6ad8002155836a05985a609d42530008252019853609a958a0a1c59a480426b42c825207a8002019908e3d190b61a083ee42e85e641842632f49655094c06609180021559961092c59a40542471558fb908bc2166cc800507ac8ca42c41431718fb23ea8bb21279189012d20e4828f6e48087ae012894e6e290e500ad84642e401300a80120e283921c081422b38445047c12e0948a7d03acbde349896e700884e52b811e01dc07603a41bb231956e1e59255063d0b61e5909d019c5d2068896e2f78556152818e57a94ae349806610d8179019cbde06e830201998bd06ec96e52b8a7e62f418f2f78b920a7417b66383ae6d396662e0410732c98bd03dc3aa0f2969e146406f235865601b40e702f8fc221f90d1034cbde636401f0078c7a15a80d1032c9a637097a612590e5007c00622e894e00789a637085e202c80ca0b480e64ab91da67c822e4828dbe63991a22e29a7e49d40e700188ba007894e26980ca0b48dc217880b203980f608b8dbe6398b8a06e8bde1788d2607c40f700180b217880ca22e8179039c7ae0b488ba039822e1668dbe53598e65dc91ea07a915d039d1de5bd91b1032c0b200180be43680ca08b8105032c0be65990d902cc0ca03485d200188ba007894e26980b22f785da066818e15381f22dd841a636987218980e60588bfe0ee80f507cc2e646a40e717480e506ed7a649e40cb032810603440f703d8415041c01e0018dbe2e288ba2f780be4339a7e63690fe0b398e5032c99602f801e06680d217480ca15382160c990cd039da7e2b699e1034c5e2041920e03480e5041c0e6253800622e98ad039c0be43985e209240cb0da99d102ccdca57c8dc63338dc254582d2088826a5e39aee6f2401f00180e600780b217688ba032401f04180e600188ba253801e08b8dbe1368b8a5ce85da2f7818e0b991aa349818a49e8246499418f0b9904d007c006041801e03988ba176817b5df91dd041c00600781060bc80e5041c8ba02f894e04189a637295f23668fc9041c0be43640cb5df8fa5007c0e600780ca1768fa5032c01e00188ba5df80b302f8f5900cc18e032401f03981f215280e602c8006041948237095160b4975216985da6748032001948237194de22e894e3cb904e2f7817a007410702f85da44840b302c80d3627800502cc0e607c854a03980062f788ba02f894e00c89a637194de1748622034817a3a2801f00780b1034c0be3f2401f00c8bde00780d212d85820ec9539034c01a1299b1610581b902cc5d214483b614684aa12983b2034991e02c83ca041848a11e8a3e61940e709880e60058f6d098c26203980be0058f59039c5e203942830d58631039c282039800622e977e483428303980be43940e7001989222e80be3d680e6448427f02f93e9098d89200140e72f380be253911e2ec85c65dd8c1e039424b02f912200188ba2538495091c22e607413b006923902fc09600680be01240cb1a5906d012c04a025801a478404b025801a04e80ca58e8049032c0ca025894e006924222e84965c1925107dc01a04e41eb2e281121ac41731eb8399032c096006813a05c809600680ca3e1924e0c48dc633391661eb82de01281ea085824a5a581f507ac04a07a827a53a42432ee8bb65258bd25928d26310827d07ac17200680960328f8649391661eb82de) (packedGroup 6 0x459859a45785da46a85ce38884c600a85d24e3861e4fe402b4fb938a18693f5005d07e006916600588c645c801e003914202f90ce0048fe20998536038802a46a84c214883c20fe402b450801a45985da166915d005c0be43382d2253801a45981f26e998ce0ac401314f84cd003d07e006916618e919a02f80b225390ce58e80763f888ca07c400b478801a423400704986d61c640030048016016802a0038006000904648085e24aa96fa1718e3233a992a445818e0044003004818a012814a0d580020ea800a03589e661e916208d89f2132405b012805a25b8ba269f8002355823e09380de6888012050861a36e81a213d9b3e62f811603a405b040804a0008065012c02a0038006016804a00a800e00185da0a891d64aa9046445988618b98fa173853e6108ae20f085d2697404b00a800e0018102016402b003800642c400f00480020d88805001c04a003800600780be253802a58e807602e80ca09a95622328fc902ec01e01d963a02f912241399d64834077319826100ac0be00a823246c96f6436402b02f8012000828218985a63ff96c64364007001801200082ba418400708280760018c22012830e00a8269001c04a00480020d5963a1888006169908e06290b62518bce683909501dc00e421404b012801e25b8bde176801200080762e8969a0379a7e3558ad62af824e08f80d268485d2106847636e81a20bf847a12a84f612183d262f8b2606581e20dc4077012801e25b81022f7801207180d2174841a0be96d252b811e05e98bd012c04a0a881023ee9612418406707a85d21068dba61c81622ff83ba06d404b17690b9003c4be05980be019800e09f90e5003c166019804a0038c2202f96f609a4067059801e0128bde12f801200081c603485d2030404b0038c2205980be004818a040804a5bd8251012c0be659400f12f81660078076043810602f804a0008bd625b84be2638bd20a29a9641a80ba2b5800e6d48d7e08180660d790be2c58a95043c10605984be3198049041c00262981422f78166007807612f8012000861a07180d2030c41a0be96d22f7896e12f94ae091811e041830101dc166007896e12f801200083560a08622319818a043812203080767008bfe112845e3f440c3236801200080c25d94123236812e5d9823a048410f004835625b81362b6810e6df870200280d6080412308580be044812207e94d606e99a507ece8e3a48229059c20a30881fa0598fba584908e6009061063c34a063420b17890b907ed0b60408012000835618881fa06285a600280d6279908e39c90962ec8bce307894a251909e0018136043820308e9b0907ec012000828231990b9068c17613f4103004800232040f73c183fd03ac3aa03d820a107820102edbae58d84b1025c6722349c4d01fc96e4b3405b0169201019d71e666404b040920d004c04a00480ba00085e203a80662598c7e0d490624398fca448859a5be90da38994de0ea81fa58d9981019c0ba00480ea178804a000806601f846e018809648090b24aa96fa0168e2633394de06881fb2e28ba211a41a30ea92020b78f1e6a7998208589de27a96960df9271025c09642390ba26090b501fd0e63d6911644896fa1a088ca38c90da0328dd2252894651c90fe4438f6644740674118fca0258fb9018cf4602f8f99012c04a0c3801202e800217880ea018896631f862616981a201981fa61197a64238d620b482ca2f0964a4d78c1647a807e48241fb09c830e48390ba0ba97f61668cde4778cce07e927a046892e6f2822d07ed0ba31f8ada52c8c0e0878ba20b041a34139846406407f2aa807d03ac0d207a8c7e665407f046879e2ac404b0c3801202e89960da401302e968a0d0801244585e2004968a01281ea0a592a9012c272178804a004968a02e861a4aa988661185ce18b8bb24808ae236e81fa697404b004968a42c401303a807e068801e2f5896e253800218985a607a85e202e83425a2804a2b280124d78c0e2f08b9a3a98b621d789aa370958e685912103ac07e068801e000862616982d2092988a16986ae2f5894e6e989aa1d780ea2b280123038b622e68ea503ac31203a956e3829285092c07e07a85e201941a302e8342418807e07a85e209d40eb0c488ee49d407f02e83425a28c7a319861a03a81a2007807e012d11e2538f5a1eb91223858049068c0ea02e834241840eb02e861a3198c7a03a90b6007807e09240eb06880ba1868c6631e87ae0a6801e0c48dc254580e901fd63a2f79b2a10682e258e896e01f40eb25382726e297f637f8152483963a2f7841a36e81a65b4848627a89f62df80ea2138b260ab9a650a6c1a2319827603482ce1eb90ba6e2828723c82c9068cc7a0688fa101fcbde034841a36e892606996d22df80ea1a3807e54e41a33198f462538fa655882e618b9b8a3db88c62b88aea1d784763e2983a3e440bb06380ba068828644540bb02e81a2000967e1789a1218885de44787ae448906221a90e502ec1a2)))) (q (q (packedGroup 6 0x79942e4c5933a4ba8042020403b00e804a006801e42e90b200085ee0068e6e317817a0dd909e06d8dc254594860b3820100ec002006801e42e85ee42c84be02e8202317820e0b3837668c85026e38ae2428873e3d181c642780ee06d401f000801a42c8e6e30880ca3218bde03c80d608e81c2030806a09c827a5e9988600e875e370849a52080fe047826a03e8d422e4801e3a981d236040f300690b23088232012822603c423300696125e98fba370963a52090a9032c01a42c800200697a6370948209a827a25b823209080ca427422700690b242e801a089853a012422758e98ba42a421b00680d202596b631d909e017879251093aa26c8241064cd2214b851e21b856105bc1f206840c71c9800206140b70648299023c002006808e02c821a42c408f000801a01780b600282f630e800217c816e0dd8d9237082aa1e882f62fa898e428867e0318972089893e1b1872e0238731089c89e226833a5d78501031c002428816e0dd8bea263909e03186a642f90a905bcd4e097909e2b88b020cd40b7000805e26597060dd8d9237287a202c85f600685aa164824e00d80b60188812123942502dc002427805e0dd87a226585f6231897641c816e3ee829a09b90a2200867e02d92c60898da1086db962598c620868ea90aedb962598c623aa812e058429b3158c3a2c88c89017c002017417f0008dc205f83761fe801a42c80b252089a609a894a081909d05fc01a42c806f000817e42784a252089a61df826a250806e42841ff2568da507bc002025922a43d8f865ad81ce017814648e401f000801a16f81ee1ab90a2584827a3ee87a61eb805e07f801d04fcaea0c68e2638a94de57c826e20588c204f842a5cd97d5004c69200441d708f819224c81d5098c0020a6419f07a8261063d84641840372f4819e2e58b9e06380350adc59a42442b30658075026cbe202642a300082a10abc9663aa42a30348f85010cc9a3278ca2345843a010414b2fa896631895ae3aa8a1e052429f2fa896631895ae3aa8a1e17b9b2a052429b164824d02bda2a02b429727a89de043819d0a2cb922e680e90a1c2d267242832328fb909fc7de081427b6e288f60a1420723582061958a621a24277317924a42490f65bd925109ad0aa0069241099d22a006909d042cf8648e87860dd40230d188e200841070608109040c1022bb810631242632449acd095c2564b585c243d42574b591e1094d0ba02f92a9093c04a420405b000805908aca664d0421b2878089081c6564ec8d961978b921b480e906dc94a65d416b05a993503ec00203e40a71f38192029409f0068fba5ad80d217f809e01741731938171034c1b607b8c761ff8e0e02a801a17f809659196b66aa80d2103832a51a87620cb905907bc01a3d141b70068f4606d96b642541b7006809631d80aa1ff8e0e113830e17f81b60cb90a106dc01a427864e1a6876206d409f02788ce09b85420a98cb6184820506dc45651a40a72c280a5017c05e48740070018229029c7561d4888a631408702180a60e0411f0478589061d09202f924905cc76251a40f300685463ee40cb1e5837502bc0f202b80c903cc0f23df879e4a940f31e687963e040af06180ae1ec817248940af02b80f23e041874a992221ec80af02b92321e18f7d02bc7ae1df8f7901fcb06121405f0069095001c38a001834a17780ae01f9321001c00625c805e6ec8c85017c05e0018c860658251017c00654a87e63214007093838a05b87ee01781b6001818604c81ee0fc821a1188015017c06a01781ed007c0020dd400f007800d094c3a2003412b04a800d063c18e003424f0cf800d092c34e00340fb03e800d070c1c20034167059800d091c41600342436ff800d08fc4d20034163058800d03dc0f6003423b497800d071c1c60034157055800d08dd6ea00342336f7800d08bda5e003422b379800d087cdba003420b6c4800d081cd5e0034123048800d080d4ca00341fb10f800d07cc3ae00341eb108800d06ec3aa00341b72b3800d06acad600341a3110800d067cd2600341972b6800d04dd99e2e69a0904cc13600340a3600800d00ec5ba36c402309e855209582be028823600893f200e41172598c1901fc132045401f007807d060c01e060412b007812902bc01e02b418f0078241062c01e06a4187007819d05ec01e061408b0078089059c01e0f940270078025058c01e0d7415f0079ad5052c01e44f41430078a6d04bc01e6b141270079709048c01e693411f0079539045c01e057410f007971d041c01e59c410300795d103ac01e280403b0078039039cdc2038d58e00a40df00780e5035c41a00340d343b801a41540cb3dc92163df40c32b2800d02cc0b23b740bb3ba800d02cc01a39b4077111800d019c542388405b46e804b006908500ad08e5be90b9007c01e3b88003000800d007c01a39c4017112800d004cb1e145400f003863a466400f41f801a459800e45080be43380123f8801e0998016433801a) (q (packedGroup 6 0x492da061400f00080b200580c22d88b5a1d78a16003825229d805e00c801e5618a660434033000802623180120028bce061894a4b7400f00080c22d68a162d8875e02c80120058c0e2e28026002803e043800e305826a00c98a22e5803a370403f0308a662d6403b4b680020c2925100cc00203080b225b897209a801e3a7805e0678141009c0020d9401f0008265005c0c22c194ee049993a0268bba2448a1603a81ea0404013000801601080a243d800200e802600c8016010801e0dd90920b4803e49485ce5e9862e0b28d622b88b3e2ce8b3606b805248a80121ed87b2347945d014cab204480d608b83de068403f000806600ec002009803200580420078376424818649290f609c803a4948b226e388a600f875e02b403f2c88dfe0548071009c0020058042007837642485ee17a925243d8026492803b18b8b3e09e40270008016010909217a90f60b485ee494803226280b200e922a25886ce1ed94520b288962f0857200981f20ac403b0008016010909217a90f60b485ee49485a600c801e0dd895a5e9862e0b28d622cf8b3624086fe04680d63e181761f4806900cc002005804200e925202c80320208f8500ec002005804200c8f8603190f648e801e0dd860642440330008016010923a0078376424803200085ee17a925210190f500cc0020078376005804248e909202c821e00c8bee2de823e43d8272361829648a4033000801e0dd8016035804248e909202c80a243d82720a18d861cd922a4948bea05e81a5007c00200580420ef818643d924a5ae8002494909202c827a5df862e1d788ba2318ae209a805e03b820648a4017000801e00680de03c801600c8f861ff8c765104033000801e00680f2005809648a811a06680de00e803248e86ca00f90f617a972640980520aa807605497961cc805e19e88de1fc80564c3407717a80730358485014c11a3298d6203396ae51d94d20178152024864a23787f227497a100fc14e29a4033000801603c80520734017000801e006807e3e1803248a811a0dd80de005925200f923a2ba951a02890f500fc03a00f85ea075403f000801e006807e3e190f6035803248a801603c80de00e925202c807201d800202c801e0068016494803a03780f201f8f8600c922a43d80722598bde035811a1578aaa00f8c126fd8b8a017982609a9a220b191b900fc00206a922a02c8bfe06892e636a803e1f089b6017946e06f83164e6403f50e941204193e2104803e28284e20e94073046807207e80ca4bf40730008bde0b480d6046801a045807201e80f61698df2054875a0b1893646e84fa16240f7259820208789360be950a1d68182234852901ec00200686861a4805e057828a46e9856490403300080f200e801e00680b225880d600c923a14586ce22582b22f7819601e802500cc002007801a00583764948aea00c407f000801e00680c643d80160dd80f200e9252035807e2ba923a464817624c8936120858a0f099c503cc002007801a06190f649280de005827a49440df000803a007801a1d780de49280ee48a80f63e187821e980f248e40f7000801e006803a037924a03b922a06190f61ef923a03d90260db838e1ca93a103dc00200580de007801a00e924a03b922a1ef923a1dc805e06190f649480b2036989e49040ef000875e1d9879a1e280f5037c0021d7803a007801a03b922a03780fa0dd96b631d805e0f58762272832e48e40fb000875e1da879e1e380f748e8f8669c805d03bc00200e8016007801a025837603d80c603b90f503dc0020dd875e3e1810a1ea80f31b3983a01740ef000801a49487be1819239037c0021b9875e00e801e00687263e183d61db94be48e40cb70f931101fc002007801a03190f6005862e494403b0008ae2005801e006925200cc0a218b90f5005c002007801a02c8bea08f80d643d829e492803200e8ae22c18b220dd923a1cf877e2178f862d181322aa801500ecbea17b80d616182fa0878c5a05e9a3100cc002007801a0a7924a2fa85ee035858624d823e43d922a00c8f860a48152056807e11f923900cc00202c8081007c00202c90920289062007803a00090920289062007821a0dd9c323ee85b602c97a634e8ca637b860e14d853a01280f6082824606e82123d18aaa044831e428803204a909e1e78b4a29c81c902ed932427835a23896ce26f805e1f48d0a428406702c8149010c0020068e6e01083761238f46020806642e40830358bea17b821e05a858608380de048816d019c0020108376006848e3d180d602890620078e6e16f81c6427806642887d205d806a0b380fe1268e22150853a3ee80f6012406b5e98d622ec947a0b28cee23c890238d8c322b88b3e2cd84822ac82360f696bd019c01e25985be0068bb234281b201782ce5b380fe3ee849a019404300680a241883be007403b05290b9007c00200690b20c3801e42e85ee00e98aa6c6846655783762b890a216d873e1df84924ef8f46518828e07881da) (packedGroup 5 0x8012002818e42e400f0008006004800a0258c765ad801e017800e0668016009802a42490ba05190625b9809d00ac0020018096007800e06696b60178c76004800a02c801a49481ee5b9902623f826a03081362f5822a0594027000813a42840170008c7602981cd003c00200196b601780960078c760a896461ff80aa38384560cb826a05c80d248e400700080260048006003801a02f90f6005902609596c5005c002006801200280be43d8376623800200680b20c481b65208d923e1801e09a80da017400f00080060dd8026004800a02c90920038016321802a41885f600c81b6007803609840330008dda35280060058c86009800e00a906217d90920dd801200280b200c806212385aa18392da150818a3ee40330009092004800a16a800200980060038016321802a41890720a08fba17d819a37295f23708d2202d90a21a6909225d801200280b2098826e5d5854200d82160a9801e331804625286ca09a819220580861588872149402b00090920dd801200282ea16b988a0009092004800a16b81b6520801e09a9b5e19590a205586ae3d14017000800e42480060dd8026004800a005906200a90ba0de95620fa99f22668f46370806d00ac002004800a092801e62381b5005c002003800602c801609280b656c808a06a8a166679a6e1ae8331005c002003801642480060dd802600490ba00c803a58e802a09a8e3256388ba374817e3f7806100ec00200980120028282125403300092da42440170008026251894a09a801e00c93b1003c00242480060dd8026004800a01787a20038c8642e837a4188016251894a09a801e0658c0e00ccba200c40170008012002837601787a24248bce23192dd003c00201788c61e89092004800a02390620ba85ae62284a1001c0020098012002800e317801606182522f3803a09a894622e8006007804200f805d010c0420094007000802600e826a251800e00580120028c5e09480be1ee800642880621e08e1500ec05200e805d014c0020038c5e005802602c827e007804325280be5c490a21d99b8600480e100ec002004800a0038c5e00582522f3818600988c600e801e252803f1e292dd00ec01200980be00180620398e99005c0023178026004800a02c8016006803a42e906209a95620de894a007827e01787721e990a221e8f45005c00209d400f00080c2009801200280b230380160038af22bf815e0a2805a09a80320ad803b00690ba0f1906100cc002))) (q (packedGroup 3 0xa897e2f38022409802e009890643d85ca5c8943e3378cee21b8e366f88ae21ef919200786c607f402f0008bce00b83f643d4033013805d008c00225999320d6963a00781de6ba826a1f488160c18025005c002004800a005801a494802261190f5008c002004800a001800e0dd801600a801a4948bce3e182de5be8e2638a8cce57c8022409826e00c969658a801e01788de1f68e3e009813e6c9826900cc00208582226cc8269008c002004800a005800600a80b2008402b00081f5005c0163d18002004800a42e8bce0038376424848e00180b209685923ee80220124017) (q (packedGroup 2 0x2c82ba4b6400f0008006004800a259800e0dd8016007801a42e85b200880ba3ee40230008012002801e00690ba2f380160038376001896600880263518e3233a8d8e4189bb200c4023000801e004800a00690ba0058006241818d007c002005800e0dd80062598012002909249482de) (packedGroup 1 0x8016424800e001801200280b21669b960ab8c62058812e46e4017000800e0018012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21769 : (runProg 6 (evenMask 217) (s21769,get4 s21769 0) p21769).2 = 0 := by rfl
set_option maxRecDepth 524288 in
private def s24623 : Store4 := (N (N (N (N (N (L 3589 41436702 3589 3589) (L 47532677 8952251355283534 47532677 47532677) (L 31864494733 8596276678510612 31864494733 31864494733) (lf 65918635)) (N (L 52761221 14039194286104 52761221 52761221) (L 91699 67223200 91699 91699) (L 32401363601 14315683864612 32401363601 32401363601) (lf 65922739)) (N (L 10876099081 15420031537180 10876099081 10876099081) (L 33738815155 9776431897608 33738815155 33738815155) (L 47643 16248963387440 47643 47643) (lf 17695059853504)) (N (L 9857679021583368 28501387316 9857679021583368 9857679021583368) (L 30789702341 6485625580573708 30789702341 30789702341) (lf 117443) (lf 221517))) (N (N (L 6836920372497540 14183106911304 6836920372497540 6836920372497540) (L 61174409 29972568076 61174409 61174409) (L 32132404935 11704364717092 32132404935 32132404935) (lf 12885191691914318)) (N (L 7118946179815563 7894101596861464 7118946179815563 7118946179815563) (L 13919765 29975142442 13919765 13919765) (L 29181184661 17620146364452 29181184661 29181184661) (lf 34156176614)) (N (L 11014615144584 7190002638284830 11014615144584 11014615144584) (L 33333 34395414536 33333 33333) (L 128723 8389849006002238 128723 128723) (lf 213265)) (N (L 15481371 7895892866672698 15481371 15481371) (L 60661447 16374054805516 60661447 60661447) (lf 26511909) (lf 207763))) (N (N (L 51718789 13763241588752 51718789 51718789) (L 28595749 16795909023756 28595749 28595749) (L 13040393745 15965777612842 13040393745 13040393745) (lf 15195757137)) (N (L 27418237572 30104666136 27418237572 27418237572) (L 32930883221 29978816560 32930883221 32930883221) (L 111315 8316179042037802 111315 111315) (lf 67496669)) (N (L 11422413333 26885001246 11422413333 11422413333) (L 66945727 5991532539160588 66945727 66945727) (lf 58043085) (lf 217375)) (N (L 10069198377856014 7895343916161088 10069198377856014 10069198377856014) (L 8177645701663940 8599299261767692 8177645701663940 8177645701663940) (lf 29150759) (lf 218023))) (N (N (L 3359904263 7190825392963600 3359904263 3359904263) (L 50157199 29973626916 50157199 50157199) (L 32401366733 16248977021032 32401366733 32401366733) (lf 32409244369)) (N (L 41754251 14592710305820 41754251 41754251) (L 94777 15349992946744 94777 94777) (L 25473621 16242520911920 25473621 25473621) (lf 34560929519)) (N (L 77335 25011713076 77335 77335) (L 25953923232 5992632050796556 25953923232 25953923232) (lf 24202299617360) (lf 209815)) (N (L 30249665177 34141699136 30249665177 30249665177) (L 14651005453 13488094208014 14651005453 14651005453) (lf 63296231) (lf 221567)))) (N (N (N (L 71301 47212579 71301 71301) (L 20217226609670 8952252160589908 20217226609670 20217226609670) (L 8318658068976836 12251944214548 8318658068976836 8318658068976836) (lf 29678157)) (N (L 52769417 7469964983286808 52769417 52769417) (L 32664021683 28362956836 32664021683 32664021683) (L 8459670569717904 16789594464292 8459670569717904 8459670569717904) (lf 13096641922902068)) (N (L 9575653213215756 15420836846620 9575653213215756 9575653213215756) (L 33737762475 21510512648 33737762475 33737762475) (L 38427 16799258171440 38427 38427) (lf 207763)) (N (L 29167530645 32259498036 29167530645 29167530645) (L 30791801541 8174475453420556 30791801541 30791801541) (lf 118467) (lf 201041))) (N (N (L 18092549 53577292 18092549 18092549) (L 15967658264712 14522663326732 15967658264712 15967658264712) (L 8389164252632206 14315704852516 8389164252632206 8389164252632206) (lf 32409243343)) (N (L 10342375949 7261195211407384 10342375949 10342375949) (L 14969365 15349989276714 14969365 14969365) (L 8600134121530516 11704603792422 8600134121530516 8600134121530516) (lf 128755)) (N (L 14315164080264 6768202486936606 14315164080264 14315164080264) (L 17071675 7331836686534664 17071675 17071675) (L 128667 17620154753092 128667 128667) (lf 206101)) (N (L 41760403 8459667458015290 41760403 41760403) (L 14112034373 8597237677450252 14112034373 14112034373) (lf 61196965) (lf 217441))) (N (N (L 10228231 37763088 10228231 10228231) (L 12864013 14522663851022 12864013 12864013) (L 10891858449 23932724272 10891858449 10891858449) (lf 15195742769)) (N (L 9505144613903882 13215362726940 9505144613903882 9505144613903882) (L 32930876053 29981968432 32930876053 32930876053) (L 111255 17620147937322 111255 111255) (lf 34425399532)) (N (L 24333593235 27690310686 24333593235 24333593235) (L 34275686047 7328538688497676 34275686047 34275686047) (lf 48719) (lf 197927)) (N (L 7824008820896918 7473268886903872 7824008820896918 7824008820896918) (L 8177645701663880 8601223407130636 8177645701663880 8177645701663880) (lf 61197991) (lf 205173))) (N (N (L 4758336132710927364 25807585296 4758336132710927364 4758336132710927364) (L 62750375 55394352 62750375 62750375) (L 28105872017 17614509198372 28105872017 28105872017) (lf 34557252305)) (N (L 27824823943 17478939338780 27824823943 27824823943) (L 8739121689 34418290744 8739121689 8739121689) (L 25473561 15968447265840 25473561 25473561) (lf 9024756338244798)) (N (L 40185491 7261198969503796 40185491 40185491) (L 34410426528 6696319497816076 34410426528 34410426528) (lf 34553049761) (lf 220481)) (N (L 15418974878872 7895482428857416 15418974878872 15418974878872) (L 5984586550283113484 34396987406 5984586550283113484 5984586550283113484) (lf 61197001) (lf 42807320)))) (N (N (N (L 71303 48793146 71303 71303) (L 60640903 32271032416 60640903 60640903) (L 8318658068973708 34398560276 8318658068973708 8318658068973708) (lf 62248653)) (N (L 37558923 7049264343574552 37558923 37558923) (L 16654319568018 16246159497252 16654319568018 16654319568018) (L 108227 17616119817252 108227 108227) (lf 64342741)) (N (L 21647138445 55617564 21647138445 21647138445) (L 17205419660442 7329637663262728 17205419660442 17205419660442) (L 113363 8597655094587442 113363 113363) (lf 198921)) (N (L 7612490269928596 8950049647657018 7612490269928596 7612490269928596) (L 8036632260609156 17615039779852 8036632260609156 8036632260609156) (lf 120483) (lf 214357))) (N (N (L 37032581 15421668114516 37032581 37032581) (L 61699755 14523737072652 61699755 61699755) (L 10892384841 11704633152550 10892384841 10892384841) (lf 66969323)) (N (L 4830534739116168196 7895063669542936 4830534739116168196 4830534739116168196) (L 30698021 15971283161130 30698021 30698021) (L 45639 12667215437866 45639 45639) (lf 66975467)) (N (L 40708755 8949633572697118 40708755 40708755) (L 16545311 8599298724896776 16545311 16545311) (L 25475661 17623379136592 25475661 25475661) (lf 218393)) (N (L 49100427 34140126266 49100427 49100427) (L 14112033289 8597649994313740 14112033289 14112033289) (lf 64342725) (lf 201065))) (N (N (L 37556871 21244165136 37556871 37556871) (L 28598797 28361959444 28598797 28598797) (L 15192072777 31180509232 15192072777 15192072777) (lf 15194169905)) (N (L 38084235 14589757504540 38084235 38084235) (L 16791892478100 31730751536 16791892478100 16791892478100) (L 114375 17624174484522 114375 114375) (lf 34423822556)) (N (L 28628560517 8951420279105566 28628560517 28628560517) (L 17071673 11703822603276 17071673 17071673) (lf 114383) (lf 208167)) (N (L 21650813585 8951012525644864 21650813585 21650813585) (L 54368971 10189554067470 54368971 54368971) (lf 64868007) (lf 199555))) (N (N (L 38081159 7895474912664592 38081159 38081159) (L 31988468878 29980442686 31988468878 31988468878) (L 30253882057 7330053738222628 30253882057 30253882057) (lf 17624595026128)) (N (L 74257 15418152481820 74257 74257) (L 48589465 5005819820644360 48589465 48589465) (L 56994457 14319978842160 56994457 56994457) (lf 67501793)) (N (L 41758343 25817022516 41758343 41758343) (L 102083 8385169370662924 102083 102083) (lf 9022690991124640) (lf 204101)) (N (L 18979 32264740936 18979 18979) (L 28105348749 12253580518420 28105348749 28105348749) (lf 32300651) (lf 26221245468)))) (N (N (N (L 83595 50415168 83595 83595) (L 61174439 28355616776 61174439 61174439) (L 6020121941324106766 8597651068055572 6020121941324106766 6020121941324106766) (lf 62245581)) (N (L 40705675 24199063576 40705675 40705675) (L 14969395 14522670142502 14969395 14969395) (L 15725791765 17617730436132 15725791765 15725791765) (lf 16868812368052)) (N (L 21647137417 62971932 21647137417 21647137417) (L 17069597 11700577260552 17069597 17069597) (L 114379 8319479455993912 114379 114379) (lf 200975)) (N (L 79387 8458018190561338 79387 79387) (L 5876288089845695494 13487825772556 5876288089845695494 5876288089845695494) (lf 30724709) (lf 214359))) (N (N (L 39131781 66684542 39131781 39131781) (L 25131 14526153000972 25131 25131) (L 13040393801 12254925841450 13040393801 13040393801) (lf 66969295)) (N (L 14038137640068 7895888303269912 14038137640068 14038137640068) (L 24877819541 34415137834 24877819541 24877819541) (L 60999 16240641859626 60999 60999) (lf 67499765)) (N (L 7400970914441363 7472302250819614 7400970914441363 7400970914441363) (L 50691771 8313288797461516 50691771 50691771) (L 24418845 8390129521055848 24418845 24418845) (lf 220445)) (N (L 81439 7895069038252096 81439 81439) (L 31327621829 8316999649232908 31327621829 31327621829) (lf 29151847) (lf 207215))) (N (N (L 43851399 24196966416 43851399 43851399) (L 55821 29969375252 55821 55821) (L 6056784125626454032 67190832 6056784125626454032 6056784125626454032) (lf 32409246441)) (N (L 27821153927 12805997094940 27821153927 27821153927) (L 16544295 32807643184 16544295 16544295) (L 102039 34406425648 102039 102039) (lf 13449173914926142)) (N (L 14588969297028 34132786206 14588969297028 14588969297028) (L 25954185889 15964430192652 25954185889 25954185889) (lf 12391577405141072) (lf 214327)) (N (L 30241275537 8459668263321664 30241275537 30241275537) (L 8247326714725514 16239308625934 8247326714725514 8247326714725514) (lf 24754071587940) (lf 211867))) (N (N (L 52761223 8952243033784336 52761223 52761223) (L 29655601 31730778220 29655601 29655601) (L 30253882001 17615046071332 30253882001 30253882001) (lf 64875251)) (N (L 6581132809 15418957791260 6581132809 6581132809) (L 16545331 7327988395808776 16545331 16545331) (L 15422343712920 16245742149680 15422343712920 15422343712920) (lf 67494625)) (N (L 9855475836790792 27427641396 9855475836790792 9855475836790792) (L 5840188786643076100 8314938064915468 5840188786643076100 5840188786643076100) (lf 54887) (lf 211277)) (N (L 85667 8459669873934412 85667 85667) (L 31864494789 11289871009812 31864494789 31864494789) (lf 62248619) (lf 99868))))) (N (N (N (N (L 5637 51199006 5637 5637) (L 60123813 34145369166 60123813 60123813) (L 31867640517 17614236567572 31867640517 31867640517) (lf 61707947)) (N (L 40182409 15413589063704 40182409 40182409) (L 15493683 14522669618212 15493683 15493683) (L 32405562001 15964957597732 32405562001 32405562001) (lf 8813030826419378)) (N (L 10884489741 52465692 10884489741 10884489741) (L 25684694683 17611280620552 25684694683 25684694683) (L 63059 16386402865200 63059 63059) (lf 199555)) (N (L 9857679021582344 8951423231895604 9857679021582344 9857679021582344) (L 27567426181 6696731814679564 27567426181 27567426181) (lf 117411) (lf 210255))) (N (N (L 68101 14595423774792 68101 68101) (L 24739661960 14521858017292 24739661960 24739661960) (L 27836386959 22053675044 27836386959 27836386959) (lf 12886153900119118)) (N (L 72205 25004373016 72205 72205) (L 30698035 14523744937002 30698035 30698035) (L 32939281045 17623904475172 32939281045 32939281045) (lf 128635)) (N (L 14313150027912 7471477617092638 14313150027912 14313150027912) (L 33309 7330599735944200 33309 33309) (L 108187 17623374417982 108187 108187) (lf 216337)) (N (L 8140307 8458842824288314 8140307 8140307) (L 54365831 16786373238796 54365831 54365831) (lf 62247653) (lf 211297))) (N (N (L 51726981 14038120544272 51726981 51726981) (L 22029 16797519636492 22029 22029) (L 15187877393 16240655521834 15187877393 15187877393) (lf 15195757105)) (N (L 73231 32252157976 73231 73231) (L 24877812373 28369779760 24877812373 24877812373) (L 114393 8316591358901290 114393 114393) (lf 67492573)) (N (L 11422415381 7473126884546590 11422415381 11422415381) (L 34276212383 10189285632012 34276212383 34276212383) (lf 113365) (lf 218399)) (N (L 21650814607 8458293873776704 21650814607 21650814607) (L 7614145052117128 17620140072972 7614145052117128 7614145052117128) (lf 62771943) (lf 219505))) (N (N (L 3359904261 7261194137665552 3359904261 3359904261) (L 62750379 29974151206 62750379 62750379) (L 28105874065 16386415975528 28105874065 28105874065) (lf 34557254377)) (N (L 27824823947 15417347172380 27824823947 27824823947) (L 17068597 15352408875064 17068597 17068597) (L 23374409 16379960389680 23374409 23374409) (lf 34560925375)) (N (L 8139287 8949636525487156 8139287 8139287) (L 34410429624 11288797267980 34410429624 34410429624) (lf 30257029793) (lf 211265)) (N (L 30249665169 7262026287585352 30249665169 30249665169) (L 5984586550283113540 14312731074574 5984586550283113540 5984586550283113540) (lf 61198025) (lf 13216054804496)))) (N (N (N (L 75397 47269428 75397 75397) (L 85639 32267886676 85639 85639) (L 7754883078391948 12664262647828 7754883078391948 7754883078391948) (lf 12814822679300172)) (N (L 7047339141565572 21246262296 7047339141565572 7047339141565572) (L 32662447763 29973569572 32662447763 32662447763) (L 8459670569193616 34402754596 8459670569193616 8459670569193616) (lf 25579375077428)) (N (L 9575653213215752 54041628 9575653213215752 9575653213215752) (L 13081846043802 16376746007560 13081846043802 13081846043802) (L 63003 34421659696 63003 63003) (lf 208131)) (N (L 24872563337 34138553396 24872563337 24872563337) (L 28642216581 8315212942824460 28642216581 28642216581) (lf 118435) (lf 206161))) (N (N (L 5511685 54101582 5511685 5511685) (L 31186832520 15347297047564 31186832520 31186832520) (L 8389164252630158 16239850215460 8389164252630158 8389164252630158) (lf 63299303)) (N (L 20193805 7472301445513240 20193805 20193805) (L 30700085 14526160865322 30700085 30700085) (L 8599858840176788 16240104988710 8599858840176788 8599858840176788) (lf 128747)) (N (L 75283 7471889933956126 75283 75283) (L 17071647 8177086256685064 17071647 17071647) (L 8811378329097370 8319482677219408 8811378329097370 8811378329097370) (lf 211225)) (N (L 41760395 30113579066 41760395 41760395) (L 9816541705 17616113525772 9816541705 9816541705) (lf 64346853) (lf 218465))) (N (N (L 6036999 17474107488272 6036999 6036999) (L 28598821 28357189646 28598821 28598821) (L 15192072781 24738033712 15192072781 15192072781) (lf 15195230801)) (N (L 9505144613903878 13765120637980 9505144613903878 9505144613903878) (L 12668723873940 28374507568 12668723873940 12668723873940) (L 108231 17623369175082 108231 108231) (lf 34425399516)) (N (L 28628560531 7895889108576286 28628560531 28628560531) (L 66944671 8313701114325004 66944671 66944671) (lf 65119) (lf 200999)) (N (L 7824008820896910 7895481355115584 7824008820896910 7824008820896910) (L 8177645701662856 17623898183692 8177645701662856 8177645701662856) (lf 64872167) (lf 207221))) (N (N (L 9293624183622660 7895062595801104 9293624183622660 9293624183622660) (L 62750351 58540080 62750351 62750351) (L 32405562063 11704335356964 32405562063 32405562063) (lf 17624595028200)) (N (L 54337159 13219120837660 54337159 54337159) (L 21449081645080 16247776925758 21449081645080 21449081645080) (L 23368217 16243326221360 23368217 23368217) (lf 9024755801373886)) (N (L 41759383 7472305203609652 41759383 41759383) (L 35395 7329638200133644 35395 35395) (lf 34553045665) (lf 222127)) (N (L 15418974878864 8458432386473032 15418974878864 15418974878864) (L 5984586550283110412 8388193296097294 5984586550283110412 5984586550283110412) (lf 63296201) (lf 51195928)))) (N (N (N (L 75399 51213370 75399 75399) (L 48582309 34154282096 48582309 48582309) (L 14919441935 6486176410133524 14919441935 14919441935) (lf 63298277)) (N (L 40704651 7190001832978456 40704651 40704651) (L 8527424074368146 16247770109988 8527424074368146 8527424074368146) (L 124627 8316178236731428 124627 124627) (lf 64342709)) (N (L 28089589389 17483234322460 28089589389 28089589389) (L 17205014647962 8314800089090056 17205014647962 17205014647962) (L 113355 17624981891122 113355 113355) (lf 206089)) (N (L 7612489329617032 7261749530628154 7612489329617032 7612489329617032) (L 8036632797480068 12250870472716 8036632797480068 8036632797480068) (lf 124611) (lf 217429))) (N (N (L 39129733 55674452 39129733 39129733) (L 61691531 14524542382092 61691531 61691531) (L 13040393805 22322110502 13040393805 13040393805) (lf 62772943)) (N (L 27552717451 7895338547451928 27552717451 27552717451) (L 30698005 16246161070122 30698005 30698005) (L 61017 13079533871146 61017 61017) (lf 66975419)) (N (L 47000211 7050089782607902 47000211 47000211) (L 33324603 11014211902476 33324603 33324603) (L 25475613 8390126299830352 25475613 25475613) (lf 220441)) (N (L 12803069781130 7191381591232576 12803069781130 12803069781130) (L 5912387943877872708 17616918835212 5912387943877872708 5912387943877872708) (lf 64342693) (lf 200045))) (N (N (L 39654023 6767788291024912 39654023 39654023) (L 18957 29972572180 18957 18957) (L 13040390673 31717382192 13040390673 13040390673) (lf 12955629021863984)) (N (L 27821153931 15414394371100 27821153931 27821153931) (L 16792295917716 31733897264 16792295917716 16792295917716) (L 126687 12668289180720 126687 126687) (lf 130687)) (N (L 28635902613 30106239006 28635902613 28635902613) (L 17071665 21511561228 17071665 17071665) (lf 130783) (lf 198961)) (N (L 25946308249 8458843629594688 25946308249 25946308249) (L 61709003 21512085518 61709003 61709003) (lf 60657319) (lf 201607))) (N (N (L 27015844487 27686640656 27015844487 27015844487) (L 31993713806 28371402820 31993713806 31993713806) (L 32401365705 8174478674646052 32401365705 32401365705) (lf 17624594501840)) (N (L 2285640201 48788508 2285640201 2285640201) (L 50688665 11013942417416 50688665 50688665) (L 59093705 16244131530800 59093705 59093705) (lf 67501761)) (N (L 10878118077574 7261748725321780 10878118077574 10878118077574) (L 104131 17614234470412 104131 104131) (lf 9022690991120544) (lf 209221)) (N (L 20003 7895482965728332 20003 20003) (L 31863445189 14315164835860 31863445189 31863445189) (lf 62773995) (lf 26222821404)))) (N (N (N (L 99979 51216448 99979 99979) (L 48581257 14519710525452 48581257 48581257) (L 6020685853485732878 17617726241812 6020685853485732878 6020685853485732878) (lf 16524545476812)) (N (L 44899979 7049676660438040 44899979 44899979) (L 7664330261 28363481126 7664330261 7664330261) (L 6128983214411523140 8317002870458404 6128983214411523140 6128983214411523140) (lf 65143)) (N (L 28089588361 66649116 28089588361 28089588361) (L 30261 7330049980126216 30261 30261) (L 128735 8177093504442430 128735 128735) (lf 206095)) (N (L 8141339 26892341306 8141339 8141339) (L 54366919 14312462639116 54366919 54366919) (lf 27576901) (lf 218455))) (N (N (L 43326085 20438855696 43326085 43326085) (L 12867085 15350786721804 12867085 12867085) (L 15187877449 12667242704938 15187877449 15187877449) (lf 8953355324476622)) (N (L 14038137640068 8458838260885528 14038137640068 14038137640068) (L 32931932851 34418283562 32931932851 32931932851) (L 36375 16378081337386 36375 36375) (lf 67499757)) (N (L 76309 7894514719031326 76309 76309) (L 25954186911 17611281669132 25954186911 25954186911) (L 59095765 17623922301032 59095765 59095765) (lf 210207)) (N (L 10069194215795726 8458018995867712 10069194215795726 10069194215795726) (L 28104297097 17618529454092 28104297097 28104297097) (lf 27577895) (lf 209263))) (N (N (L 52252295 7894100523119632 52252295 52252295) (L 50157223 16246155302932 50157223 50157223) (L 6056785156821784592 16791485081650 6056785156821784592 6056785156821784592) (lf 34557255405)) (N (L 41755279 13218315528220 41755279 41755279) (L 16541223 67216944 16541223 16541223) (L 126615 13081412923440 126615 126615) (lf 13449173378055230)) (N (L 14592728181394 6768205439726644 14592728181394 14592728181394) (L 34544647865 16239308101644 34544647865 34544647865) (lf 12391577405141072) (lf 219447)) (N (L 30249665183 30115151936 30249665183 30249665183) (L 105037 16376747580430 105037 105037) (lf 12674084653025352) (lf 215423))) (N (N (L 20573393541 32250060816 20573393541 20573393541) (L 29647377 31733923948 29647377 29647377) (L 32401365649 12666410131492 32401365649 32401365649) (lf 64349875)) (N (L 10876100105 50364444 10876100105 10876100105) (L 15492651 8313150821636104 15492651 15492651) (L 48733 16383181627440 48733 48733) (lf 67494593)) (N (L 9857674860046344 7895479744502836 9857674860046344 9857674860046344) (L 5840189336398889988 17614502906892 5840189336398889988 5840189336398889988) (lf 118501) (lf 212301)) (N (L 87715 34144844876 87715 87715) (L 28105345677 6274108103346196 28105345677 28105345677) (lf 65920747) (lf 34142485532))))) (N (N (N (N (L 4650039322884967428 12806024623156 4650039322884967428 4650039322884967428) (L 15692243223684 8459670947676244 15692243223684 15692243223684) (L 31863442061 11702187873300 31863442061 31863442061) (lf 8812479994762410)) (N (L 27017945737 39860248 27017945737 27017945737) (L 5516420955041973266 15347303339044 5516420955041973266 5516420955041973266) (L 8459670569720008 16239836553252 8459670569720008 8459670569720008) (lf 125557)) (N (L 10884489737 17481623703580 10884489737 10884489737) (L 33738815147 7328538151626760 33738815147 33738815147) (L 42523 34420609072 42523 42523) (lf 199939)) (N (L 21649238665 30112006196 21649238665 21649238665) (L 30791799493 6907838048785420 30791799493 30791799493) (lf 120551) (lf 216399))) (N (N (L 3412485 52528712 3412485 3412485) (L 31186832548 15346491738124 31186832548 31186832548) (L 8389164252632262 12254120535076 8389164252632262 8389164252632262) (lf 12886153900117070)) (N (L 10339228171 7050088977301528 10339228171 10339228171) (L 15717393941 14524550246442 15717393941 15717393941) (L 8600134121530564 17624172911652 8600134121530564 8600134121530564) (lf 33355323)) (N (L 14315164081292 7893690085304350 14315164081292 14315164081292) (L 27165 7331012052807688 27165 27165) (L 128715 8390123883911230 128715 128715) (lf 220433)) (N (L 8140299 28502960186 8140299 8140299) (L 8106588688450694 34396463116 8106588688450694 8106588688450694) (lf 64344805) (lf 213345))) (N (N (L 6907426824589445 14175560022032 6907426824589445 6907426824589445) (L 55851 34415122444 55851 55851) (L 13040392777 16378094476330 13040392777 13040392777) (lf 15195755089)) (N (L 10611335695 34131213336 10611335695 10611335695) (L 32931932837 29980392496 32931932837 32931932837) (L 111303 8317003675764778 111303 111303) (lf 64346845)) (N (L 4974933053048890372 27421874206 4974933053048890372 4974933053048890372) (L 50165407 6273007517968396 50165407 50165407) (lf 113357) (lf 220447)) (N (L 25677872795 27430787136 25677872795 25677872795) (L 8177095005538440 17623361310732 8177095005538440 8177095005538440) (lf 64869095) (lf 199029))) (N (N (L 9804456457 7894512839983120 9804456457 9804456457) (L 62740111 28364587050 62740111 62740111) (L 30253883081 16386952846444 30253883081 30253883081) (lf 32408720081)) (N (L 54337163 16516862994460 54337163 54337163) (L 14969369 16246164740152 14969369 14969369) (L 23374361 34408001584 23374361 23374361) (lf 9024756340350174)) (N (L 12823 7050092735397940 12823 12823) (L 34410429600 6274107029604364 34410429600 34410429600) (lf 34553051809) (lf 215361)) (N (L 13215790084240 7895344989902920 13215790084240 13215790084240) (L 5984022775292528652 16236883763214 5984022775292528652 5984022775292528652) (lf 32407669449) (lf 51191824)))) (N (N (N (L 83589 51210292 83589 83589) (L 118439 8953351672225876 118439 118439) (L 8318658068976780 14313536380948 8318658068976780 8318658068976780) (lf 63298283)) (N (L 3938827 6556683130660888 3938827 3938827) (L 12806028870802 15349987703844 12806028870802 12806028870802) (L 43603 6486178557617188 43603 43603) (lf 64349909)) (N (L 9575653213214728 17482429013020 9575653213214728 9575653213214728) (L 17205419664554 5992631513925640 17205419664554 17205419664554) (L 6237280849675981850 34422185008 6237280849675981850 6237280849675981850) (lf 209815)) (N (L 6484940155332744 7894518477127738 6484940155332744 6484940155332744) (L 8036632798268098 8385581687526412 8036632798268098 8036632798268098) (lf 124651) (lf 211285))) (N (N (L 18098693 17482447125582 18098693 18098693) (L 31186831496 28356665356 31186831496 31186831496) (L 8389164117101710 16789606033444 8389164117101710 8389164117101710) (lf 66970351)) (N (L 20191749 8457463871340568 20191749 20191749) (L 15718443541 14527771484202 15718443541 15718443541) (L 8600133718083732 34403278886 8600133718083732 8600133718083732) (lf 128699)) (N (L 13380115 7894102402167838 13380115 13380115) (L 33325631 8317823746088968 33325631 33325631) (L 113245 8389851421921360 113245 113245) (lf 213273)) (N (L 49102491 8952248670928954 49102491 49102491) (L 14114132549 6697693887361036 14114132549 14114132549) (lf 62245573) (lf 220075))) (N (N (L 10231303 6766276462525456 10231303 10231303) (L 25101 29967802382 25101 25101) (L 13040392721 26348652592 13040392721 13040392721) (lf 15195230769)) (N (L 9505144613639174 14039999593500 9505144613639174 9505144613639174) (L 16792295924900 29985120304 16792295924900 16792295924900) (L 126675 8601227433662506 126675 126675) (lf 34425395420)) (N (L 28635900563 8458839066191902 28635900563 28635900563) (L 17480567059614 8595176093132812 17480567059614 17480567059614) (lf 48671) (lf 204071)) (N (L 7824008820894862 8458431312731200 7824008820894862 7824008820894862) (L 104011 17624166620172 104011 104011) (lf 62770887) (lf 209269))) (N (N (L 9293625257364484 26881331216 9293625257364484 9293625257364484) (L 25546017934 29977296946 25546017934 25546017934) (L 30253883025 6274522567693348 30253883025 30253883025) (lf 16593399697616)) (N (L 54345359 14181197181980 54345359 54345359) (L 50688693 16383609986128 50688693 50688693) (L 59093717 16380765699120 59093717 59093717) (lf 8989227831901374)) (N (L 40185479 7894517671821364 40185479 40185479) (L 36419 8174063136557068 36419 36419) (lf 9022690991124688) (lf 198981)) (N (L 7894515137982608 28506630216 7894515137982608 7894515137982608) (L 28105348805 11291507836948 28105348805 28105348805) (lf 16524007557320) (lf 24201947164)))) (N (N (N (L 99975 14594751899712 99975 99975) (L 43862665 14522662278152 43862665 43862665) (L 14918913551 8597238751192084 14918913551 14918913551) (lf 32408718029)) (N (L 44898955 7471476811786264 44898955 44898955) (L 16655124874386 34415134756 16655124874386 16655124874386) (L 108179 8597653215539236 108179 108179) (lf 64334517)) (N (L 21647138441 58769436 21647138441 21647138441) (L 8809174868251802 17614233421832 8809174868251802 8809174868251802) (L 128733 8177092699136056 128733 128733) (lf 208137)) (N (L 7612490269928584 7472855764734010 7612490269928584 7612490269928584) (L 101959 12663188905996 101959 101959) (lf 100003) (lf 221525))) (N (N (L 43324037 58820192 43324037 43324037) (L 16105366963338 14525347691532 16105366963338 16105366963338) (L 15187877453 16240118650918 15187877453 15187877453) (lf 66969319)) (N (L 27552717445 7473263518194712 27552717445 27552717445) (L 15717386773 16385210637354 15717386773 15717386773) (L 45591 13491852304426 45591 45591) (lf 65922747)) (N (L 40709779 7190827272011806 40709779 40709779) (L 17062196767 9776968768524 17062196767 17062196767) (L 24422989 17623916009552 24422989 24422989) (lf 212253)) (N (L 7612941 7261750335934528 7612941 7612941) (L 31327621831 7331424906542092 31327621831 31327621831) (lf 60132005) (lf 201071))) (N (N (L 43848327 7190000759236624 43848327 43848327) (L 55845 14522665423892 55845 55845) (L 15187874321 31985818672 15187874321 15187874321) (lf 12955629020815408)) (N (L 21378702983 16513910193180 21378702983 21378702983) (L 16544307 32002333744 16544307 16544307) (L 114327 16241715602480 114327 114327) (lf 13449173917031518)) (N (L 28635900549 8952244912832542 28635900549 28635900549) (L 17068593 13490529011724 17068593 17068593) (lf 114335) (lf 197939)) (N (L 30241275545 28504533056 30241275545 30241275545) (L 53843595 13078212672526 53843595 53843595) (lf 8671741968485542) (lf 213919))) (N (N (L 40178311 28491950096 40178311 40178311) (L 31993711758 29982015556 31993711758 31993711758) (L 28105347729 8315216164049956 28105347729 28105347729) (lf 124531)) (N (L 6581132813 17479744648220 6581132813 6581132813) (L 25818392728 5990982246471688 25818392728 25818392728) (L 59093657 34411153456 59093657 59093657) (lf 34560926401)) (N (L 78361 7895067427639348 78361 78361) (L 100933 5992769489751052 100933 100933) (lf 9022690990071968) (lf 209223)) (N (L 26147 8458432923343948 26147 26147) (L 27567950477 16376749153300 27567950477 27567950477) (lf 65919723) (lf 27669317148)))) (N (N (N (L 83603 17480969944128 83603 83603) (L 61174437 15344344246284 61174437 61174437) (L 6020685853485730830 7331838297147412 6020685853485730830 6020685853485730830) (lf 122479)) (N (L 44906123 7190414149841944 44906123 44906123) (L 15718443571 16246160021542 15718443571 15718443571) (L 6128138514200037396 8317827504185380 6128138514200037396 6128138514200037396) (lf 66973427)) (N (L 28093784717 6556683935967262 28093784717 28093784717) (L 15493661 14311925768200 15493661 15493661) (L 114331 8317830993846334 114331 114331) (lf 208143)) (N (L 7616019 7895480549809210 7616019 7616019) (L 60658375 15961736372236 60658375 60658375) (lf 28625477) (lf 221527))) (N (N (L 51714693 10877012555792 51714693 51714693) (L 28598827 15352397340684 28598827 28598827) (L 10892382737 13491876431914 10892382737 10892382737) (lf 123505)) (N (L 27418237578 28494047256 27418237578 27418237578) (L 24340417173 28366627888 24340417173 24340417173) (L 60951 16790399770666 60951 60951) (lf 65923821)) (N (L 7121154581 25811255326 7121154581 7121154581) (L 34276212411 11015017211916 34276212411 34276212411) (L 59095757 17624190737512 59095757 59095757) (lf 213279)) (N (L 10069198377858070 26893914176 10069198377858070 10069198377858070) (L 31329723081 8317824282959884 31329723081 31329723081) (lf 31252071) (lf 211313))) (N (N (L 6977933276680327 25002275856 6977933276680327 6977933276680327) (L 44912271 16795911120916 44912271 44912271) (L 28105874121 15968461967422 28105874121 28105874121) (lf 32409246417)) (N (L 27824824975 13768073439260 27824824975 27824824975) (L 10915272581997590 67223088 10915272581997590 10915272581997590) (L 8670640303869078 14318368223280 8670640303869078 8670640303869078) (lf 6885977045520137278)) (N (L 14592727393412 7471892886746164 14592727393412 14592727393412) (L 34544647841 16789063919628 34544647841 34544647841) (lf 24202299619416) (lf 205113)) (N (L 25946305169 8952249476235328 25946305169 25946305169) (L 14651005509 34401754126 14651005509 14651005509) (lf 24753131276360) (lf 217471))) (N (N (L 38081157 34129116176 38081157 38081157) (L 15183667729 32804520052 15183667729 15183667729) (L 32405562057 13078728564772 32405562057 32405562057) (lf 65924851)) (N (L 10884489743 17480549957660 10884489743 10884489743) (L 25684698795 17611012184072 25684698795 25684698795) (L 47691 16795500060720 47691 47691) (lf 67486401)) (N (L 9857679021583380 27696077876 9857679021583380 9857679021583380) (L 5840189336935760900 11701114131468 5840189336935760900 5840189336935760900) (lf 120549) (lf 216397)) (N (L 91811 28508203086 91811 91811) (L 31867642573 6485214337452052 31867642573 31867642573) (lf 62772939) (lf 13426109218846))))) (N (N (N (N (L 69253 13425309676596 69253 69253) (L 85543 30120394836 85543 85543) (L 31867640461 8315214016566292 31867640461 31867640461) (lf 121453)) (N (L 52765321 6766277536267288 52765321 52765321) (L 25146254995 22033489956 25146254995 25146254995) (L 8459670569719952 16377276031012 8459670569719952 8459670569719952) (lf 25579378755636)) (N (L 9575649051678728 53516316 9575649051678728 9575649051678728) (L 25145726619 11703821554696 25145726619 25145726619) (L 63051 16386939738160 63051 63051) (lf 201607)) (N (L 24872563349 8952247865622580 24872563349 24872563349) (L 28641168005 7330050516997132 28641168005 28641168005) (lf 124647) (lf 221519))) (N (N (L 5509637 14183643782220 5509637 5509637) (L 31182112904 14522126453772 31182112904 31182112904) (L 7825252091006094 13491071125540 7825252091006094 7825252091006094) (lf 63299307)) (N (L 7610893 7190826466705432 7610893 7610893) (L 14969381 14525355555882 14969381 14969381) (L 7755433910044820 17624978221092 7755433910044820 7755433910044820) (lf 130811)) (N (L 14315164081288 24200636446 14315164081288 14315164081288) (L 97855 7331424369671176 97855 97855) (L 104091 17624985036862 104091 104091) (lf 205077)) (N (L 15482395 8951424037201978 15482395 15482395) (L 102985 6486175336391692 102985 102985) (lf 61196997) (lf 215393))) (N (N (L 3936775 15412515321872 3936775 3936775) (L 25125 34418268172 25125 25125) (L 15187876425 34404384810 15187876425 15187876425) (lf 15195755057)) (N (L 9505142734590982 12390725860380 9505142734590982 9505142734590982) (L 32931932821 28371355696 32931932821 32931932821) (L 126681 17618537318442 126681 126681) (lf 17625804560604)) (N (L 4974933053049678340 7895476791712798 4974933053049678340 4974933053049678340) (L 66944699 6484113752074252 66944699 66944699) (lf 49759) (lf 207141)) (N (L 7821947101064334 8950875086690368 7821947101064334 7821947101064334) (L 8177644761352328 8390117173024780 8177644761352328 8177644761352328) (lf 61198023) (lf 200053))) (N (N (L 9290325648739332 8457462797598736 9290325648739332 9290325648739332) (L 50155151 29975199786 50155151 50155151) (L 32401366729 34421686380 32401366729 32401366729) (lf 34557254353)) (N (L 41754247 47212572 41754247 41754247) (L 17068569 16385214307384 17068569 17068569) (L 25473609 14319173532720 25473609 25473609) (lf 9024756340341950)) (N (L 15895 7190830224801844 15895 15895) (L 17618139967648 6485213263710220 17618139967648 17618139967648) (lf 30255981217) (lf 219457)) (N (L 15414813339792 8458294947518536 15414813339792 15414813339792) (L 5984585725245949964 16786641674254 5984585725245949964 5984585725245949964) (lf 63296229) (lf 17480957361168)))) (N (N (N (L 99973 48788515 99973 99973) (L 60640903 34146942036 60640903 60640903) (L 8318657665534092 16237689069588 8318657665534092 8318657665534092) (lf 32408721101)) (N (L 7085579 6767789364766744 7085579 7085579) (L 16655125145250 15352403632164 16655125145250 16655125145250) (L 109267 8597240898675748 109267 109267) (lf 64349877)) (N (L 19499129481 16521157978140 19499129481 19499129481) (L 17205419664538 11288260397064 17205419664538 17205419664538) (L 114397 34423760944 114397 114397) (lf 222127)) (N (L 7610840062175368 25818595386 7610840062175368 7610840062175368) (L 8036082504795268 8596687921632268 8036082504795268 8036082504795268) (lf 120515) (lf 212309))) (N (N (L 18106885 15421659725908 18106885 18106885) (L 49108619 29967278092 49108619 49108619) (L 107089 34402811940 107089 107089) (lf 63299279)) (N (L 20199949 25809682456 20199949 20199949) (L 13912597 15352405205034 13912597 13912597) (L 48729 12254897004586 48729 48729) (lf 66975475)) (N (L 39660179 25005945886 39660179 39660179) (L 17062723103 8388192490790920 17062723103 17062723103) (L 25475669 8600957656027216 25475669 25475669) (lf 214297)) (N (L 49100435 32261070906 49100435 49100435) (L 10890807817 8316175015505932 10890807817 10890807817) (lf 62245541) (lf 221537))) (N (N (L 18619911 7892176377756688 18619911 18619911) (L 55857 15349176627214 55857 55857) (L 15187876369 27959271472 15187876369 15187876369) (lf 15195218481)) (N (L 21378702987 14177439071260 21378702987 21378702987) (L 16792295924884 31193878576 16792295924884 16792295924884) (L 108183 17623906048042 108183 108183) (lf 33618516188)) (N (L 24333593221 28495620126 24333593221 24333593221) (L 98881 11291505739788 98881 98881) (lf 115423) (lf 207143)) (N (L 7824008685366414 27699223616 7824008685366414 7824008685366414) (L 20748875 17624971929612 20748875 20748875) (lf 62770855) (lf 215971))) (N (N (L 20573393543 27418204176 20573393543 20573393543) (L 31993713830 29978869816 31993713830 31993713830) (L 32401366673 6485628801799204 32401366673 32401366673) (lf 17624595028176)) (N (L 7258857692533894 14593515615260 7258857692533894 7258857692533894) (L 25952610969 16799283079276 25952610969 25952610969) (L 56994505 34409577520 56994505 56994505) (lf 67501809)) (N (L 41758355 8457467629436980 41758355 41758355) (L 101059 8314800625960972 101059 101059) (lf 7931769028452512) (lf 200005)) (N (L 15418974875792 8459669337063496 15418974875792 15418974875792) (L 31864494795 21513658388 31864494795 31864494795) (lf 29153899) (lf 25007256604)))) (N (N (N (L 75403 15419385626688 75403 75403) (L 61165221 18275393544 61165221 61165221) (L 6020685853485732934 17616115622932 6020685853485732934 6020685853485732934) (lf 63298253)) (N (L 53287563 7893689279997976 53287563 53287563) (L 92725 34418280484 92725 92725) (L 109141 8316590553594916 109141 109141) (lf 32943483573)) (N (L 28093784719 17484844941340 28093784719 28093784719) (L 33339 7329775102217224 33339 33339) (L 113307 8317830188539960 113307 113307) (lf 199949)) (N (L 7612490269927560 7895068232945722 7612490269927560 7612490269927560) (L 20746823 13075507339276 20746823 20746823) (lf 8530729332999330) (lf 210263))) (N (N (L 51712645 63014512 51712645 51712645) (L 12867109 15349981412364 12867109 12867109) (L 10892384785 22858981418 10892384785 10892384785) (lf 62770895)) (N (L 19364385924 7895475986406424 19364385924 19364385924) (L 24877819557 16795916888106 24877819557 24877819557) (L 42567 14316489170986 42567 42567) (lf 65918651)) (N (L 47003283 7261196016713758 47003283 47003283) (L 33324575 7328126371634188 33324575 33324575) (L 24422941 17624184446032 24422941 24422941) (lf 215325)) (N (L 9998687764228108 7472856570040384 9998687764228108 9998687764228108) (L 31325523593 8316587332369420 31325523593 31325523593) (lf 118375) (lf 205711))) (N (N (L 52236935 7893688206256144 52236935 52236935) (L 28592653 28358762516 28592653 28592653) (L 15192072721 32791128112 15192072721 15192072721) (lf 12955628752379952)) (N (L 38084231 41434140 38084231 38084231) (L 14968359 32804497456 14968359 14968359) (L 126663 16379155080240 126663 126663) (lf 13449173917023294)) (N (L 12389946041476 32253730846 12389946041476 12389946041476) (L 21998972989488 14315162738700 21998972989488 21998972989488) (lf 115297) (lf 210231)) (N (L 25946308241 8951424842508352 25946308241 25946308241) (L 54367883 14315163262990 54367883 54367883) (lf 119401) (lf 210303))) (N (N (L 27017941639 30102568976 27017941639 27017941639) (L 17064465 31197053032 17064465 17064465) (L 32405562061 8385584908751908 32405562061 32405562061) (lf 30729779)) (N (L 10876100109 14594320924700 10876100109 10876100109) (L 95803 9638992943112 95803 95803) (L 56988313 15970863194160 56988313 56988313) (lf 34560918209)) (N (L 7656974857 26890768436 7656974857 7656974857) (L 11428729413 11426236222476 11428729413 11428729413) (lf 52837) (lf 213321)) (N (L 84643 28507678796 84643 84643) (L 31863445133 34401757204 31863445133 31863445133) (lf 62248651) (lf 83484)))) (N (N (N (L 99987 14045667956808 99987 99987) (L 61164169 28361955340 61164169 61164169) (L 6020685853350202382 8388194101403668 6020685853350202382 6020685853350202382) (lf 17075330639)) (N (L 53302923 7471889128649752 53302923 53302923) (L 13919781 28364529706 13919781 13919781) (L 6128983214411523092 8599302482993188 6128983214411523092 6128983214411523092) (lf 66973415)) (N (L 28093784713 6767790170073118 28093784713 28093784713) (L 30237 16236078456840 30237 30237) (L 108235 8319480261300286 108235 108235) (lf 211217)) (N (L 7616011 8458430507424826 7616011 7616011) (L 52792967 16236615327756 52792967 52792967) (lf 30722629) (lf 212315))) (N (N (L 43330181 12388846811152 43330181 43330181) (L 22053 16246153205772 22053 22053) (L 15192072783 14316510158890 15192072783 15192072783) (lf 15195757161)) (N (L 27417449604 8951419473799192 27417449604 27417449604) (L 32930883237 28368203824 32930883237 32930883237) (L 6165082517612825622 34404327466 6165082517612825622 6165082517612825622) (lf 67496685)) (N (L 11416121877 8950045889560606 11416121877 11416121877) (L 50691743 5780426305054732 50691743 50691743) (L 115421 17624191786092 115421 115421) (lf 215327)) (N (L 10069198377858062 7262025213843520 10069198377858062 10069198377858062) (L 31329718921 8388193027661836 31329718921 31329718921) (lf 29150791) (lf 216433))) (N (N (L 70153 7050087903559696 70153 70153) (L 62740135 28363014180 62740135 62740135) (L 30253883085 16381584137284 30253883085 30253883085) (lf 34557255401)) (N (L 54338191 14042952394780 54338191 54338191) (L 10915272580418582 16246163167282 10915272580418582 10915272580418582) (L 111193 15967641956400 111193 111193) (lf 34560931575)) (N (L 14592728181380 7894105354957876 14592728181380 14592728181380) (L 34544644769 34401753100 34544644769 34544644769) (lf 24202299619408) (lf 208185)) (N (L 30241272465 32262643776 30241272465 30241272465) (L 10891856397 11289065703438 10891856397 10891856397) (lf 32407670473) (lf 219519))) (N (N (L 40178309 12389920552984 40178309 40178309) (L 20905770115600 32807665780 20905770115600 20905770115600) (L 30253879953 13491046998052 30253879953 30253879953) (lf 64874163)) (N (L 6581131785 14183076237340 6581131785 6581131785) (L 25684698779 11014210853896 25684698779 25684698779) (L 63069 34414305328 63069 63069) (lf 34557248193)) (N (L 5047131659050690568 7895892061366324 5047131659050690568 5047131659050690568) (L 28642218693 6274519346467852 28642218693 28642218693) (lf 124645) (lf 218445)) (N (L 10280715586651140 8459670142369870 10280715586651140 10280715586651140) (L 29717011085 8314801699702804 29717011085 29717011085) (lf 62772907) (lf 14182426123294))))))
set_option maxRecDepth 524288 in
private def branch1part0 : Prog := (q (q (q (q (packedGroup 6 0x3744f7f3e08f7d72ac70a2524e1f2478a8634a8e1d716dc5a3d14eaf3ab8fb2729cec61ab5c3b2729c390a9c91e2a182a5728c06a1695c9f2a28d99726c91e0a95c9719a861b2a58619724c2aa0a68041723ca863675c8b37d86c5721c7a22955c833038d9d71fcd223468b2d71eca6e09f9c770b19b6d186c61a0de5c432a98de67105c7328a8a2e1875c6f06b824d6d1c37a6d186ad71aca9e37f9c2d037c0f60378041719cdf61b45c6324686ee24d5c5f0188175716cfb23ab5c573189c513cbcfb23cb897d714cd3a34f8b2d6ddca166dd49532788951713ca9e23e89e62b64ed33b58ed1712cfba3c2cf823c25c4730b88f62065c433538dcd70fcd2a2a18d9570ec27e0be5c3717786d170cc67a1b25c2f2418ae56b2daca6ef5c2737e9c256aacaaa1a49aa970acde2709ca7e2b842a70a98951708c9262955c1f6a28041706c8de2155c1729e88ee2b65c1303282f5703cc1a3558d8d702caaa19d9aa9701c1be6b85b732999b71700c1b60f75bff28b8a523675bfb0a4804158bc91e58b5bf76dc82c63d7837a3a2ced63a25bf329e88f22b75bef15899213accf9e3ac5beb29989d26dc82fa6f9cf4e397cf9e3975be329f9bdf3568d956f6c5463ec8eae16e5bd72aa868a6aa5bd32aa9bcf1a29b316f2caa61a183922948dcd6e4c2ca1989bc939ddb9239d5bcb2748a8e0d39ac20de5bc701c82ae6f0c02e05f4d5f2498d5e3415bbf2a98d661a48dd96eec1ba2135bb72478a822545bb324789516ebc6fe2525bab24789493d5cf5a3d556532f98cb25945ba709985196e8ce6a3965ac36b082f96e7ca7e3655b9b30e8ca96e5cc6231a8b2d6d7ca966d75b933ec8f456d7caba3d18fb239d8fae6d75b8f0d5819e0e35b6f272891a6db5b8b3d19b873ec8fad6e0c1e60db5b7f2a28c2e3665b7b2a58d361968dad6ddca9634d866e36b5b732748ab93c7c7361e44eef3c78faa3bb5b6f24f82fa6dacf1e3ea8e596d7c37a25e8dad6d5c68e3734e873d68e8539acfaa39a421702f82156d1ce763ec8ec56ccc2d66aa563b2a79b312e9ca821bf894d2e8cba62e889b9588c5b2588848e58e565f01c817d398cf5a398565b04a816d595c9b21e156532d18c35593cbf204a8469060c13a295417b05e8012060564b0ac82ea17556370fe9635591cd4e365563709985826d0562f29d8951582c3fa15d8cf61484fa305f8f9b1fb880e2954f8f0998eab01c82ad399c73e01046f71b589321bd4e2f2d1844d386ce1a3e64e0f0d8835e0104e0b19c8615381cfa638b4d130d7861d2ecce0a00245b358e9b5e58e83ee126847257c963601d840a16c9662162857e5928f8e59145b358e849e596847258d8bf20fb849a57c8076102812a11a85ee3e596526d58b3e16c964a109843a15b858658b878a591960a0f99b4633b825a1428eaa3818f8a34445b304a8bf23e596522cf83ee11a80761029b563e3964615e85fa582964e39985b258b8bb23838f612ecd63a10b84be595965e2dc8c8e2ec4f9701d880a05f4f8f16a85ae59384b658b4ea73e38fa63d844ff3a984fd399c92e24c96521c9c6de20287251bec6d62cf89321be4e1f2778951201c8061f98a55384cfa23aa4da33878e650a2cd120a28e123e54d933648a2a3685b671b787256d8c6d61be8d123e4cee23db8f916cec3ee6ce5b370fb9b353a4cfa23a45b5714b963a0fb9b561029b5f2d7849e5965b5b2fa8bee2954ea73a48fa23a95b5701d95f212696396d4c3ee2d98cf610280161485b4f1b780862da871d6d2cdc63805b4724b89325948e531b780862da8721383ce0e3e38d15384ce1239448232a288216d0ccf61495b3f301813e11a5b3b2d98cf614980161025b37146851e0058afe1025b3329d89da2b75b2f38f9b2b3ec8e756c9cb866ae5b232e18bd96c7cb5a3635b1b42c913203292ed6c5c0922dd84116c4c4561118b522f65b0f2cb8c5230d5b0b2a789e623f8add6c1ca9e22f87a22135a332a89ad951ad46a51b89b966fccfe0fe852a17e85fe0504d633588ca23279a31358d9be32599c12fdcbf631d4cfb26e8a5633e8b2e3588d4135acd6e35a8b2d2fedabe0e787970d580411e2c79626287892fdcbfa2fd8a556c0c9ee0c95aff27b83296becf4a6bdcfaa3c74f2329b893a0db8f223e78e6d6bcca660db8ab66bbce6a3ea8f496bac79e1f25ae71eb88596b8caa21cd87a222e884d6b7ca9e2329adb1cd88556b5cd663745ad32a788e229e8ad96b3cd5a3675acb13286216b1c3026b0ce763ec8e55186cdae0cbce863d68fbd0c6c32e2648319185c61a29486156afc2de0d4839d6aecb4a2f65ab73088c322cb5ab3191862e4785aaf2a683366a75aab0d683916a9c2ca0a082fd6a8d01a4058b2d6a7c6566a549f71788325257c91a25789f624f5a9b2a389c22978ab9171c5c617385ca4b845c745785c644c5a970b383796a4ca6222687c96a3ca8e22b89d22b04ab32748ab16a2c12604b8a556a1cb222be807e1025a830998521) (packedGroup 6 0x798c18a0dd5ddb0d39dd9797d9ea24c9821796cb5a1c75e570cd9a95794c3360de5c970b39c95793c18a75f4f773dd87d1781de060dd5e4b72c8c861f45aef6bb8ab9791c12205b5e433598dd978fc7362125e3b3d58abd753ca5e270888a1bb9d4d78dc1b20105d53754893d78cc7222d6881978bc39e78ac1c207380413dbc72e3db5e273178db9788c41602e5e1f39d8ab5786c1060c65e1726289b20c95b9b06181f26e68859784cb6a6d95e0f26d8329782cf0a3d45e0725d8831780c6ea1e35dff12f845e11184020105dfb198834e7475df7284837577ccbe630d5def02a844977ace6a0db5de76f99b61778c9ae2164f9f1bf8f9d777cf0a3ee8db5776c66a73f5dd701e871d774cc5e2125dcf26d8391233c8ce7615b6b6da893d3dbc18a3db5dcb3598dcd771cf0a3a05dc373e8a5576fc80205d5cbf3429cbd76eca4a206881201e8721728c0667285db701c816d76cc7a62cb5daf6ad8d9d76aca0e36a5da70de8a1636b5da31178621767db2a6e19b776dd9a953e0c9da3e05d9b0d6839d765c0660455d9300b82ad3bbceee24d5d8f0188176762c0220455d871cd884d760c7aa2055d7f1cb883175ec9920e75d77048817d75cc1be2145d6f06f824d75ac2c60cd8375759cc5e2145d632998aba0cd9d5f3d19d5b6ca8375755db8a2ae5d536bd8f4a2ae4f271bb893a1f18ef63c95d4f24e9af63d28ab5741ca6a1bb9d0624e5d4b0b78041751cb621c7583b1bb9839750c7a22125d3f1cb879e20c5d3b28488316becab66be893d74dc2de09c5d332569b4e1695d2f3038d9174adb2a6a54b4f2d3871d749cc7e20b5d230b29c396dadb6a0bd5d1704a817d70ccbfe11a5c1b0218b6a1024dcb3538dc96facbae1165b632999d196c3c7a22135af31f78a556a9cc3e20b59bf2d387193eac4061009b653e9cf663384f9f1cd878101bc06601b894d02bc0ae26e4f8329d8ad93ddcf063bc4f6f2a49d15252c91e2524f672f99b0d3d6ca8e6fa4f432cf9b612fecaaa2fe4f232468f213cfca8e6bc4f3b00b99bd3cdc9ca6a94dbb2a89c192b0cde670c437f2a6837d142ca8e2b043eb0fa8509104c3e610446f31b586f120cca9220c493f246893d24dc91a24d4abf2a38abd36bca9636b43772a683750e0ca9a0e04db32a58db136aca9636a483f2a58db920eca9220f48372a4883920bca9220b43ff2a488350f8c3e20ff4e173d68e152eccfa62ec4edf3e98edd3becfa63d94ef73e08ef9391cf823914eeb3e78ee9286cfaa2864ec33ea8ef51cccec21cc4f333b08f753b9cec23b94f173d08f1538dcf4238d4e273d08e253aecf6e3ae4e4f3db8e4d286cf3e286497f3ce897d3bacf3225f4e173cd897d1ccceea1cc400b3858009725cd4a0d39c95747c2ce0deca9a0de5d1b2748ab72a38ab56ebc9de2a09bad36dca9636d5a9f2a69a9d72aca8672a5bf32a79bf170bcdf270b5caf27b9cad6d7c8ce6d75c6b0f19c696e9c3fa6e95c2b2a99c29709ca9e70946fb01686f96d0c3fa6d05b3b15f9b396d4c57e6d45ad72a99ad56b9caa26b9440b0fb84091c6c6de1c647231b78721341c926341427324a82712b9ca9e2b94ae32a78ae12b7ca9e2b74adb2a78ad9256c91e256494f247894d255c91e25547b31b987b11c7c6de1c7484f2a8884d2baca9e2ba474b1b8874911ac3f611a48532a88851212caa221248572a88855216caa22164ddb2a98dd9372caa63724dd32a98dd1149c3fa149452b0fe8529148c3fa148451b0fe8519147c3fa1475a830fe9a810e6caaa0e6438f2aa838d0e4caaa0e443972aa8395373caa63734dd72a98dd5742c9e67424d5f34e8d5d593c3f65935b3f0fd9b3d6b4c9e66b45abf2aa9abd0e7caaa0e75d170dd8a1220c4ab32748a8e0c09be62ac5d1323a878572ac91e3489ca96e3caaa6e35d0f24c95ad742ca9e29e88e22b74eff3d68efd705ca9e7055b572a98d666d55d073bb87656dcca8e6dc419f06781aa0105d030b59aa92aeca8e2ae5b332a783aa6cc5cff2a682c60de5cfb3558d522cb5cf723188113b5cc2673d4e733b58e7172eca7e72e5c2f29f9c2d73dcc1a2cb5caf0b583a2042831d6d7cc5e6b64fb3353869672b4faf3ec8a963eb8dad25acd4a2a5866634d8dad0d0ca66352834219a9b5e25a89661865c2f2a783b270b5cf308e88116eecaaa1cd88d26ee42a727882a56b6caaa6b65cef05a80416b6c1da6b6493b246893973ac89a5e1494b2529bae1c28c35739ca9e2b88ada24183c9738c27e6db5b472a69b45737cbe67145cdb0ef9b09735c3ee1665cd301f82b1730cd5a7305ccf29983366fdca9a6fd42a734a82a5732cb462cb5cc70b182f9254c91e2a18951730c68e72b5a972a6866e6a55cbf246827624f4e4b3b58e493c1cfb23c14307018816d0bcc30625a82f172ecdf27135bcf2a783aa6f35caf2a99cad72dc8822998a8e1e79cb238f8e463ec8f823c18f5220c89622ad5baf2479bad72cc15221b82112e9c91e2e95caf3778c5a)) (q (packedGroup 6 0xf18f822179132473924e0b290b20cd8e566b488ca1f292f24be86ea062894e0dd827677a4e5742c924e44c92ee6c689d60c09ac639592c26ca8f066a58f6e4c59fae4be47cb0cd885e6b488ca4bc92fa0548a721e787ca0629d5a3bc5fb30fe83f618590097ebcc726b55deb39e815229c9de97eaca0e20b5fa70be9fa32769c257e7c9da29d80836ea80826ec5f9b0d683cd020c0820ab5f9728a8a2e1885f670eb9f657e4ca867108d4e2638dd26ec8c623489c510cbc66e0cb9e557e3c9022f5879171fca8671f9bdd7d9df660675f8b17693097e1c9127de890d7e0dabe7e0839e2fe8a4e1d1884d7e0c9b20b8884e1eb80417dfc85621489b2293839d7dec9de2e95f7722781525cd5f732c28bd97d9c67e06d9dce0e59f662648a2e7dbc07201e894d067dbe60675f6b10584d9067c19e1e5dbe60e683960b887957d9dbe677381b60b88396090835603e80417cfc1a206b80417cec0fa0388041779c0767be5c577799c39373cdce7158dd17cddc1a113477b2748ab90bec77a17985da0be91317cac3ae7735f270f39f2337d9f517a4c2ce0cd866e7a483797c7c3ae7cd5ef33528fad79dca4a2045d3719d835a18742fb0be877a1769d364c25d530d68395752c99226c878d74dc77a17682ca4c085c27b691cd06cc74606c884d74bc10e1e15d272c68d31748c10e7c7584b25a92255f8d7e21509f255f8d7e215798496f2cdf66df5b6f25a92a11dec64a4889b6e19285e61de9bc96f9c3520b783916f2c5e64428a5e27085c26f25bdb2979d516f2c2ca6f945bb34d85b96dbc64a0be92295fbc35274d564719d83953f4c9c229b889a0548ab63cf8f4a2848ec26bd87d274b893d3cdc3522954eb709e82ff0b28f590bedf2217985da17082fe1ac86be0be4e63356861d396ca4a3744da330f8db534ec35e14842fb0f183b60be91324c091ce748924e42c82ca29b827e3958e5a0cd9b2a39a83760db818a07b815207a92fa4bc88be60642fb0ed877a29f895e1929222442923646b82ca2728d3619b82fa3ac9bda395495f7108d4e34e8d9679d8d991dec77a4888282442477b09e828645e42ff37e82fd141c2e275242ff17685e63f485c25fb9222473891a27282ca0bf8d0a29f9bde2b99ef24799206591850648d8a9634d866616e8eb63988e163cd872e032921623690910bfd222473828227282fe4249f2e7cf920e4818a6a1de8f1a3c1895e7ca885e24188da74192323c99215257df3e481872e7ce92150bfc2ca48891ce0a089ca2469b6e48180ca0bf8e563968da23c19af6257893e1de8a5a27e920e2b9885e22f92161cb897e20c8d360629bc96dbd22247382826db5bcb48d9bca46b5aa7223879e1cb9aa53c9c88e1e79d263c95f3b2369f295fbc5da1799f223f49f3a5fb93017d8c1b60e55f3b17685e67c89f3a3f45f2f29e9f2d7d5c63a4975ed70cd9ac13f4d10a7d78dfa7d5910a37e913245e828629b8fd23f58a7e7099b8226489be4629c0a24f91167b58f197d7d13218e91457d6c8da2b95f573429be17d4c6721b25f4f37b9bc97d2dc0a2649c256dbdef22969b6d773c67e06d83996f2ddce2b8898e2649bc97d1c5c20be5dcf28b8a2a1a19dce1a18dcd5fbc27a5fb5f4319f83997cfc9e623f8ae97cec27e5fb5ce329b82ca7385f3719d86c97ccc33673f5f2f23c8ae57caca7e2b95f072c68c356b1d24e44c9f066c69ac677e5f2714f97d97c8c5e617682b57c7cbd624087897c6df1a123847e12996f97c6df1a5b184866355f1b11c849a5b0425f09782e57c5d74612199797c4c07e7c3cb661025c772979c756b0c2c66b09cfd7c2c9fe2ae5f070b382ca445477b29a893d1dac77a1da89b97c0cb8e2e289b97bfd17a274940d7bdcc6e2145ec73b087d16fbcb4a7b15a2711f848e65f594f65385466fb594f689994d62ddef662d4faf3eb8ab57bdc5467bd5efb2d7840962ddefa62d5be70be9be62ae5efb14f98597bdc5626125a2714f9a257bcc9e62b85d2374891317bbd66657f81fe5e95eeb22b8abd7b9cd263645eaf09e9ead76edcba29f88ee30b9dba6df5ee327988fa2f587813ebcfae3d15edf39d9e950afca8a30b88110adc2be00582b57b6c27e3d65ed76ca9e557b4c64e7b45e7b23d82456e0cd4e19e9e7a6f74f2b004811539cc2c60cd89ca09f8a6e6da893e3c68f2a6ca8e726e0837574bcd0a74b5ed317086c57b3c07605b5ecb04d80417b1cb463645ec307688597afddc620d5ebb2898ad97adc5da1b15eb339782f57abc5ca0be5eab7678f457a9c6e62955ea374a8ab97a7cc5a6b55e9b19c86c57a5ca5e2ad5e9339d9a990cbc32e36d4cab2eb8ca97a3c9b60e75e8b6a69d2b198834e3d19b2a7474eb30b1828217282fa6db8e562809d293a1ceb63ac8e863edcfb66dd5e8701d84097a0c10201047332f18bd22cb400b1cc800979fc4161115e7b3668b567109cde3745e772d58d3179ccbe62cb5e6f359861d79acbfe2cb5df70629df60ff5e671188621) (packedGroup 6 0x1876023336823e0c9601f02380d5782c1367825c9734d9c95806ca1e261857a15f9bb1782caa22aa84ba111822a782601707883cd7fccd7e16655831129ff213a46a31a986a256060132a78aaa803c5e20f452631968aa62aa86521959261574d5d21aa95b9802d4d61aa94dd573d5aa1aa95cd801caa62aa8699494c66e1999251800c0927fb532319893217ffcaa62a78e017fecaa22aa81220879e097fdc09a7fb5ff32e18aa22a98be632c8c757fbcb821045feb04881dd7f9c09a2dd84117f8c336299836d7f0c3260f45e972709e957d8ca9e2aa83d5782c0a20774e8727a8ae116fc2ce19b8e8616f5deb6af86ba0e340b702d80b2213477737d96c91bec7766d3404f013875e1be80d63b98e29609ddea609855e6465deb150853e5fe5c4319f9c41777c9ea0ef9bf1770c72e21c8831710c3ae7d85b830ee86c14faccf614853d7018821e77a53cf4f593ce21c93e94f1c8964f153cb21a88764f253c721f88a24f153d7219888a4f54c5331487422125b672a29dc168bc26204c804168ac9ce142496721f8c3e68a8daa25989722ad9e0a20b5a2b3ee8fbe3c28f5620b89622ad59bb30f9aa634d9ddd3ebc9ce2288fad632da2e66e8c9a68a56cb2fc8b5e30d4c6363298aa32698c5257c07605f45b708c823e205430f3799fc216d9b8271086de2c7898e3798c620c3895d318cc6237985de1b14c6316d9b82007803e00d802a710898e3538de65b29c3e31856cb3799eb62574fe32a18a8a6d945b77f883f60fe86160fb803a00685b6710899a3798d4e2a996ca7f98fe23665fe700680322a2817d7f8c3f60fe83ee16d96ca7f7c01a00c816d6e0cde61b19b820be5fdb2d68b6236456e75b9991612997495b9c48e12696e5641cb661628d315ced9065ce848e5b65907129849a6415b833538de62a19c3e6e058db2a28c3236656cb5b2847e12996fd5b2d8da12196c97f5dfd663c84a65c85fd7121847e5b95fd3121847e5b5570f5c384a66385fcf169826614a5fc70e783cd7eec2b21685fa7004802e0ac5edf00380260ac5b1f0d98a556bed96611f98f916dc5b614b8de607186c564bdafa123849e64b5afb63e84aa67552fb2709af9403ce4a3d74f5b0e98391363c9c27b74ac305482190c3c94e7108de61b286c60c38d8d16dc502710899a2638de63538dd22a98ac27f1895e3669b1e2f99fa63d692fa40385b63f8c6ca7c683ae6a283663e845b77108de63538dd216d9fc63669fa67ee8fe1403cde63538dd23668be60fd846a00d9b813f8c5f23f8848e129972d3f8d6d212698f916ddfc63538de63749c421408ac23669fa64038fe26e083f214f85b57ecc8be2b64fe37f185022b0900e1928fe1403dfb24039b817f2c3c27095fc73799fc32a19cdd7efd6a211f969d737c2fa1b15b83710898e3798d4e374895e3669b1e7374ac3710898e3798d4e374861671c83f62ff895e6e08d8e1b7894e2b0830e1b15fbb710899a2638d4e3798aa605e8a8a71f895d7edc12a70c5faf479814e42e5fa72f98b5e3d68409363c98e3538a866c78d8d7e2da8a76d5b1f2a18d226c79ba9363cd8e00d9f895eed9165b984a265145b764c85b66344d8f2a18d4e7148d225ee8d8d7e4c02e0ae5f8b2638f5a4be9c5200a8c6171fda8a7db816d5eec98e0209baa2d692fb00e803e714501701c82b93d6c01a0079c51395ca762768ae12e2cb8a3504c630ab80421b7894d071c5da179913207185da4734ba72988ab52acc68606747cb29888962ad41c71769c7e07190b1074ca8625641c71f29f8a6dc8f4e3978f4a3b09c7e2998ab22748c620be85e617685c20b28f5a0c0827640690164938e566c689de2e992f20549f921ba870e5ee9aea1ad92fa6f9879607481c60105f932a1894d7d9d60a1875ec701e9de95eed6be01e817262c812207c97b977ac12205c4ab331887ca7e282fa24785e617685c20b2924e2aa83ae42c9dea4738e560d68a666dc8f5a2ac8f4a09d9b1a3b089de2e992f20549eaa25386ea6a4879a3568a557aaca860be5deb17692c2176863e4735c7f31885da71f83ae4935dcf01f895971fcc62176924e71f868677389b67105d5b01f80862535c7f31887ca7e282fa176901a405924e47393166dc8f466e1896a4b086767d95b937aa8ab96b1d9fe08e97496a3c64e73352ef7b18f49318c5da31892ee37d93114bbcc621f29f8a17685e644c92ee42c9ac66a352ef31887ca7e285da179913227482fa4bb850a6b1cf466ca9b866dd8de64c552ef217887e22888964be92ee4bc8736277810e1bf8785318cc6217691ce19c8f6f18f92c1318c5da17991323db8c6273f9b2a3d191ce17685e644c87ca6dc9f893e7cbc23158ce1318c5c217682fa1f29f8a17991323db8c6209d9016406866e7e49315318c9d2405901a6e49ac24b0864e19b93166b58c6231a9c7d3dbc5da0cd91cd395c85e22688ae22988824bc93124bb92fa2f589de3e747cb0be85e617685c229d89da7e986b21af83b6))) (q (q (packedGroup 6 0x1b986e223681be21348ff1b786e227988fe74b549f23a9251526da5667b8c86696546f2948d994eec90249453af7529afd4e8dfd25c3538f007803605b817e4bbc8f60af504f1818a55410cd5a36648c323082bd40fd03e219888a410503f413887240f42bf1b786e60af526f29888661e792ee7a54ef73bd8f51494c6de1b8810a363c9ee1e1437b3638379443c1a61eb884d3c9c72e29c89d61bb827e24e9d063c68f063c9503b29d894d3f9c9ea70a4f9717686c13aedb726e28969175ceba175472727f8a166fd432b3e5832a51286a240b902a1b18d7e1c986de00786a2512902e5938a3628e832a40a861e1438f9604a8a1e26185a66ea82b26e0816d1c9d02e512812a1a88f960ca902a1b09e0a56084be105964e28d8a3a18785121438bf20fd87263f9502f40b8472123950940bd51611f954140ac6725934f971768329315c572187472728e8a360189ffa139812a010846a143861d1a8c6a212384aa56946a3545849e549432b315832a51243db01e8b5a1c9432b31594c24438c563e586a20f6a04e26a89867d883290f6ca9e2aa83da5304fe711684462e484162cb80422d280721694f972a98aaa1a6925240e46a31a88c56443938e49b902e0fe850e3e590360104f9731593a204186a231593a2059902e140910e26a8986111840e0ca823a3e58fe616f90294e8ca9e818538f2a789aa2aa898601c80fa0c9a05d49dc41a111526f4438c56498c0e279f502f4438c5640b949a12d8446498823253052633159f62530510f315a012530503b546848e562502b2a88a9e2aa926e49d886649a4fe72a88aa62a793ba4e888664e34f977ff951d315ca9e2aa8f968038fe5313cc563138b2d3f9cf963f9a04e7f04fe73e5840210183ee2a78aaa7d8857a164902e3f986de40a8232088812a8119bfa0f4502b0fb902a28d8a3a187a04a1b789a6341a0362fc8b2e2fc86de0fb89a226984b61308baa10f873209187f26d3502f28e8a36189949e801925249895513f9c5923f9902b40a846a2fca03540acaa62aa812a1a6a0553fee05251b4fe7117857a28d8a3a1878f9613089861648a1e6ea84020fb86a22a98a9e2aaa04e0f4a0460a4804240e902e3fe8fe67a490293e5d4d6510847212794ce53d812a3e59502537910e15e93ad443d4d612794f65108472533812a3e5950253794ea2878986253910e15f93af536949a12d85ae531510f1a8898626a832244394a65358472533944212794f65938aa616794fe17e8932538866e4eb550353a86a22878986161858a529894e53f89324ea549b28e8a361879499527ca3a28d8aa62aa86261a6949b4948e8f3a3958949fc49e53d527311f9575498c48651b4a3315e861d1a8d49e802949e81095d21a8869e80f823208e95c228c95ce498905b13484553ffc3fa0fd862528cd49e810869e28c8ffe12da04e1154fff5408c3a2178a3233692721a88a3a28d86260fe85123ff803604884e21068ed53ffd27228d8a3a189850e14083fa52786a23ffa03e08c8222116a0465714fff2a88aaa00a8ffe08881dd3ffcc3a2a88aa62aa949a1388826103905a3ff85bf34d85bd28cc85e540949e57492721a88aa228e8a3628c8a1e3318bce2f08d9e347a066189927e0fe8b2e00d801e1b7881205d822280c606752795d228d8a1e5408cc63678d1e2f08bce81092722a883f611884c22cba03352688264155503527a032574549f1a78a9e1788aaa0f492721a88a3a28d8aa62879502380949e3678c2e819807615b817e04a8625819ca9e1a785e2818caaa817c3d2530d4d612394c1527ca9e1a785e22aa83d2540858a35f949d6c5c3e66c5604726889aa7885fff1239599527dffe527602b56e848e54b5fff127848e54955d7006817d49cc69e2aa8aa61a69271571c07601055c356686aa571549f28d8a1e5698d9e12aa02949cd2721a7925253852731a78a9e2aaa00e8104e8f127847249c43e33a383e149cd5d659395511a8e04680286a28119ffe1a7949a49c9fc25708a3a28d949e15ea05d527d2721338445526d49e1aa94991a8e0461a843eb38483e9817caa62aa869a1308625816ccee0fa544b816945e1239449816c4a61269515815c9a226989aa261925251ad46a814c49a5625fff7ffa047510869e8045fff7ff95d180fc69e7d860230d39cfd7ffd44281081861a79ffe7d88a9e2aaa03e7d88aa62a7a0217f0ca9e26a8aaa2619fc1808c2463338e017ffc69e8119ffe7d8a022334843e09160237ff9f622a98a9e26a8aaa261a03615f85921a683d2812a021811c69e7ff9f62811a04f7d88a9e2aaa03d812ca3628e84c618960470918cd211660431a895c356286aa570603f04183d13a3ce263a3603b2c28c3580dca362878d9d80cc69e7ff5443510a02f12694d54c8c4da2e78c7549fca3628c8c4e302527308a9f61498ccbe7ff44232c4842201040ab02a80a2138510f2aa919249c910e09f94a5494caa62aa9262494932249f602b1629515809c56e) (packedGroup 6 0x25c9da90dfc3820df897625e8a12285883a712883d391c79e21b818a29c81520cd83763c38e7a3a08ec23919e49052c6d63a58e9e3b78bb238986f205280d560cc1e2839937222a93b15fed83215897f984aca662ae5dbb0b089b276e5df73c19b2a77d49633c2896220d61270be85e9695c0f26955a5b0439a5924dc9c224d55270d495256e6c1f66e65c7f2479c7d3acc9ca3ac5b6b2729b693c9c86a3c94dd77788dd5848c97220f611f0b3a1013c3c18a3c383fd846cc727906113767a111172c73a1e042831728281845cd366a58a0a3cb5e431a39e415c3c7425c361133d18abd843ce762af610b2d4a10701f8409830d50a7f28d9d1c4df0e1c484095f1c6e61b7881d59bd66e07f97c56f2cd5a6f24db724a89261484db336d897236c5fe3117814172adcaa7f8937572ac8a283047271769ca9186c9d20b1866e34d9b921c98a02186610334d861983fdf3e0915e3b78e8fbd2d8cb622045d3b3c19b2a06283820df897674e60fb1239941831c5e28314bcb2f2a0f978dc07678d5d4b27b9d4a0c960fb2ef8b2d7a9c9227a960f713b821183cc8ae14250bf42fa0ef2209369839e0e642f88ae4dd60eb229887243160e722988a243360e330b88e620460df2498d31741c3fa74160db03b9b01835c1be231a0d31e8885124dca5e24d60cf24a892614a606b1e8a06a21660cb1059afd831c1126c05c872a89c8582cc7162535deb20087ee2124f630729de92edcbb61bc8ede3d85df70629df5789c4f66e25df777d897620d48bb1e888ba78f4dcf1a38dcd708cb2e35a9c21781c79e0629e0571dc23a33942830a09c751cdc7367895c472a29c457f8c8a282c5aef2999aee7f860c321f9369707c99e0b69c1d783c98e7835da33839da124fc27e24f60bf3038e0236660bb6a2817d82ddbb225689de6d360b321c939982bc26682ac07e0ae44133a48411828ca8a82860a73cc8ea1751c94e7519bb1828cc2e6b34f430148f4109cc29209c4dc36778dc2676609f27b82a21c3609b29f8df22418ae558bcd2a58b609719091c5824d1d20a09225823c3fa0fd8615723cd2a7235d2f2a19d2d822cf466ca9aad789c1be789608706c8e0d820c68e6b55b0f01c82b13c3cf0e3a283754cfdf7a1639bad4ccc8c66c353274c988a221c933d4c9d32621f933181fdf3e09040fb03e82413eac10e2f58faa748607b028804109cc35e09c5e3378c88156d1c6560b39b4581dc8f258e5da37688041286ca1a0df607323d882134bcd2e1c4c712256606f29e88ee2b7470f1c3806e7db9d5a022606b2658a55571ca7a22f95c6750606727a8add818c71229d605f1e9846230260571e687d1780c72a780604f1e7a04d77fcd661a39e4277f86215f4d74a59081e65f4471b2d68719349cd263478b2d814c6221eccc061ec4f1f21b9ae9085dade3c78186085604f21b8831793c8921e79e4d7a7c68e7a7562f276962d232c9e61cd88ca1e14e671b88e65812c892086604738f82113b2ceca1ab6043227815670acc121f44a1b6cb821125bca9a1e7818a21b9c2a0dd896e2868e7957cd5f257e8ad6579603f2f58cd92f6cb462f660373498d1e6e560330438245804c10e1e4600f1579929802cb9e1155bf72c48b263509bf52c1cb062c58bd9801cb022c48bd97ffdf022f65ffb0be86d1784c0867845fdb7f687197f4c4021695fcf04384557f2c07e7be5fc37f385992c8cb062c88c357ecddc603c84597eaccfe3505f074fa9bdd761cafe7c149fb2fc84691f5c45a1cc9d851f3c7ce27e87d54d6c66219b935974bcd2a74b59a715099a5761c45a1118b926ae4ae337b867a7618ae12d3c7722d35f63099861d7d3c2fa1b05f132618a557abcb562d689591cfc73e1e44ba72198ba568cc1be68c5e3704a8175069c1a678d4fb70719e9939fce7e3ed5e2365f848e63c5e0b3538d9975cc8de3179d7177bc13613a5deb0758041772c67a6b55dc71169dee0455dbb0dd81862165d872639dc974cc85221687362455d2f6ec89de74c5d272be9d25741c3ee165494b36789de2525cab10185a53c7c9e62328f1d70ac79e062837677188313bfcefe3e15c0b642847e65c5bfb11a8afa1025bf71b8892226e5b8b3048ca53eacfaa116427314382715d1d74624c968509cc2d209c58ff63f84aa6795aff0b680b9696c1ae695c73e7884eef2468a6a28647673bb8765632c5a61658cf614a570f0729ae5574c1121788319573c68a75448d306f88d276155c72628add570c1be31c8855569cc3e21a8ca5562ca666e44d6335898c9560c2ca7ab557737c9db9108c3f210853cf4f193cd4f2c87e4f252fb29792f9549c2de77a551f29e9fb13d6c2d63d6495f04a895d53dc2d653d503b2769039546c9ea7f255170ed9f4d542c5927c455032779ca953fcd5a70f4d5f1448d5d36ccc3e7ea8db153dc3a670254eb21c872e20b4ef722687d63bd9e95538c35a2aa8d5a2a28a55537c6820c354db06f8909531cd363eb4a772768a766ea54a7)) (q (packedGroup 6 0x3f590660ac86f241c827e30f9dda5fa88360f18fc90afe1ca415901a0d38fd63fc866241c8d4a7768e826ca8f0a3d182be41aa1fe29f9cba51b9c6a25b90510afc9d26d88ba621782be41446630d38fd60dc85ee60f9516414a20641a434f546906a4ee951a41a834e2c78b262c48b0219882ce0de90660a98ff218e9aa1406d0068728ff237d863a406a20b19f9eb557fc18a57f4e7b05c8e79881c9d274a8ba587dc3c639553bb22088723f293ba412591b2a9a1f5545ca7e2a7951664661f71a19919851ca861b7801e00fa1f6253504737da14525bc96e43a9e4e41158e365b848e63861cb872903587de1f66ea62032449e3187fc6de007803e40e8a7687dcd2a0ab61cb18c8ff1646cd4e64661230ec9f2d7b8c6ee3c748ef1b7801e1b9803623b5e3b0eca075787d03a5428a7523bca7a23b816e205585b1b786e27b8583f3538aa62a299193f3c67e1b148370628d4a22188353f0c27e60f4563616856215598593d6de3a25a4eef7879e5139ec18a8724a9319f8f5925bc79e0d38a9229a8eee25b8e7a7768fcd25bc2c625b48373a28fc23a08f0a30f866a84888357a9cd5a494546f23b82bd494caaa0d69ea540fc85e494903d312ca2e51b4c47356a1f52bccc462bc8c4987ec18a38f9cb187ddc7236661f32a19ba92b6ca7a2b661ef08e817986dca7e2b656b386d96b1579c1ea57961eb2a29c85613c87e30f984d879c3b273f61e337e86d13b2cdfa3959ff90c0c2ca03289d61738eca0c05e0b3789e09399c7921e287063995c1737c9c15877cad65cd61db0b583a26f55ca71969d9e1739ca536cdb863c18c3e2218db1135c4d662a61d70b5a1af06d838d0dfcc3e86b818a0df4c570d69aaa1a489b63158395874c1da57361cf05496a56f0c0726f082b17afc72e30f818a7af9e61704c9d67045e0729e9e05872c1525995d5b7569f0d1d9c9c61bb88621cb87653cdc92a3cd458333d8581871c3ba7195ba36e89c3982dc8ea2065ac30d39ac17d6c8de759591b00d803e0d99ea5387cd2a2a18e1e256a0b6796991a1684b3b0f19f592bac3be2ba46f32958d4e2fd40d302380522ce875e1bc81f603461c32789ba9816c48a81646f701686f53a4ce923e261bf2a09dcd816c49e61b425b096a05986ec4861299841437d0de053815648361b7121988186cc17a86da1b1437d0de057909186dc49a11c96a186cc17a61b84865a9428b24c805a0968cee15282892fede2a2fe61af3a28fc23a08f0a0628c3e0ff5dcf0219dcd86ac3de0f582d676661a714189b9868c1060905dab1cb887a20d584f6139e9554dd57e55e85ae54d54eb76a94e9867ca6605384ee403619b09f8939865c3ae73f5f6f06d819e7db806e09061930d68a5524fca6e24f4e5b34a8a75375ce5a3755f4b0ed9f491c3ca861c3618f29b827e0db618b37e8ae5861c87a75f5c270ed9c253c7ca720548f1d860ca86295617f6ca9e5185ec2d61a29d9981aca8a81a5ed301a8319403d00e2af5cff06d95cd3b2ce5e3b25cc70cd9cfe7b49cc585dc57a6e961730d68d661a4862185bca821bf881185ac6960768dda2928a5221689b20e7616736d8a55858de2a1309be5713db3e2fc818211a471f34a8a8637e962e3e08a763648d960aa8b5a1fc8d561c79c4e30d615f11684561008416768615b07982f518ac3fa0fd8629855c0b21375c1f5a981e658459d367499da31f99d5034cee638a80d10b4c2d2707600f05e8a8a6a2591b00585295fed7fa159a00d158c562646454715198597b9cc267b95d030e89d01591c3b6591467b19e830d854c6727ad5aff03a84166bf84ea2e69b11853c8962af614b84f8625851c67e1b2614322fa0d1613d84e3d14dcb7148dc97a3de8e3765577267892a28f839e204881a01e9e292d8c8ee30b8df229f8d9a36495762928b6127dc99e26089f5700c392700839d84fc67211a4f937ab895a6ec880a2779dd51eecb3e3e446f31ee875e1bc4aeb27a8ae93e4c9321bd8f92345591f4dc887a4e5582b647855e158853e60a591f84f8542159991d84fd7f6151980184ec1ee5a95ec733c8cfe16853d77b193d61e161370ef8e8503bc9ee399804203b8785811c3520e35df70629df68115e070f08e85648cf066ca8336781582f04289ee2a086fe7de88ea82787860a58e660599d81601d82e6018542648582f157853e60b45831609a8184ccc8e3269a7d84bc2620d95f4330f984d792c3367578abd77bc3ee0fc85e61115c9b0ec9b09712c89a0558976403d00e08446871a1830d1b3c67e1b35a636989a0a32299fd698cc923239a616c5c2d60e99f415f6c2d67ca4edf2cd9b163a5c6f23b78e953c3d7da3c35acb77b8469315c35a3599ac928cca323158449688c9e2726470f277870d64acc0211a585b616991e1539a21616c53214f9929613cf066e183fd5f6c48e12a84a65cf4f0f3c3849e12c96c53c3d90a12696dd25ed85a5f689326134977298889a2af497309882ad20ec1c617a43ff20d83fe) (packedGroup 6 0x57da0023a78ea23898e363cc81960638af231080060478be203382c684044937fd8e9e38d818d11bccbe331847a138842e11b447b130847711d847a12784725c5447b126847711d84b212296f911dd73e121997111bc46e12484a211d98e911bc47a5b7846e5c5447b11e84965b049c71588849211c9c671845632a889962118a55151c546158504f5fe85521538556600460b182904d529c2660ac549f5d1973151bc35a79b4dd313d8dd11eec05a1ee4dcf3598dcd2acc3ae2ac4edf0148edd4eeca6679248ff27088fd29ac67a646428b2cf82891d9ca6a1d952ef03aa0c9440c3ba8685067272a199096c54a096493f272893d1bdcb3e1bd505752980291ecc13e1ec48c32308029252ca86252504b0039fb13bdca623bd47132a0871140fc89e78950272a2a0e1406c10e7e34fe70389c6d3f5c44a0c5844d3bbca663bb4fd30189e453c9ca8282c4f237979a1d3c2caaa295899e0e4453b5a3969a14e96893a1d10218e9139318cc623a18c8632398c13a1d8a631f98a13a0d7365b584965de4dd76aa89b66ef4dbf1a58c720768dd685a8dbe7a34e7b19c9b8139bc27e5a1848e59f4e4729f8ae686d89ea0f24def30f832d374c14e0844dc717986c136adbaa164894d2c4c57a15f89592b8c6767d348ff09f9bd923bca867a9477b26d9c011bcc4ca85c46631779e990dfc8860df44fb81698a50ddc9d209e9cc50d3cf5e392820d0afe1aa573417334d8171077cc3e34d8da905ccc3e53a403f1939e5100ac2be1b98922409817200a94e2401402b3fc84fa0778fd60b1817200a86de00786e600f83360d3906a23c9bf229ea07674289be20590660ac904a051827e3c8a18e5f98e6e1d79eb10d3c2be409834e19e837513ec1de0dc802a0af90263fc866213e867a0f4466300a834e41a84fb0f1837719190350d3c1de3f58a660d39b2a3d187790d3c3366a59071077c17200a9056777949e41a904a273887207783ba40d8ff2299a08a2ad41df0af902600a8172777906a415949e412887227381de3fc8a662ad8f466ca9aae19e9035077c02a05c949e04192ee41c904a41586de2c78b1241ba00631d8c3e62f98c61d8961505cc02a0af90264148172077906a40f8a6287690062af8f463d78e8a7679072876900653790366ab8ff1077c172414802a0af902641583be6f490060d381de41c434f0ef8fe5077c8fe41283be19b99ba826906d05cd05600a82be4098fd605c906a07790522198ff26d88f466ca9cfe4019aae0d39035077cfd641582be409802a05c906a3fc81de0eb90060d3d0522199b623d19b2a795867a41c41df41490560af902600a817241a88660f4835a40d8fd641a8ff206d868a0e782ca1738992715a14641941733fc905205c906e07788620d341df87f8906077834f72e9049077cfd61b7801e00f90660ac827e60e41733f5905223f904a3c9a1fe419402b415801e00d8fca0d386f23fc837640d866241b84fa23b802a4148172873402b23b90560af90260d386f23f28fd6007803600a9d0a41281160328ae240181de57f4ae31b9892253848ef0dd82be409834e1b989220f294e20d383760f28fca40d90560af90261bc866241b84fa2218ff20078036414817205497362b19ea5198cfca3f58ff2007803600a88ee616905205c904a045815221b80ca57c43771bc802a00d837607782be7d290250ddd0560af90263f286f2371834e3f58ff22b890060b183360dd8e823c28dd241b866239190724148dee6b49dca4128c3a76a4dd33f288ee61690527939049198cda63fc83360d38fd60b18fca1bc90562c78b1241b8c762218e4630f9ebe5f586624144dc7061818a4018ae30d696451bcc2be40986f2401835a2b881864158fca1a2839e26495ce41a88820d38fd600786e6248803e00d94e28518ff20f7905205c90660ac815209f8fd25a48df62434ae31bc90063f2906a41582be40986e624894e27a98ff24148a860549cb6419849e49b46f33f2834e3f5906a415888206282c63fc83367579b610d3d0560d386f2401906a3fc8a663f2888206282ce79246f34158fca0d39006062802a00d81de0af90262c78b1227a8dd239e86f229ea06e5ed8e8631d8dc62b897aa19590351bcc9ea39ea06e1bc906d39ecff23f2801e00d8e7a4144dd30f0896f40d88371918ff11bccc3a30f9072359868e3788dd1198c8e2412434f0af90260d39bce41a434f0af902653d90360b5835a3f29056220834e41c86920e78ff2061a19d0d3d0563f288820af90260b58aaa1b989223699bf626f89ee278850a41290663d28ec25388ff27b890510afd05687282be41b834e401868641c866241a887e3fc8a663d6466341582be41ba1ca0d390061a1907230f8b1e2c48c765468dfa70983b6279a0064128e5641986de007802a62f98c61bb876241496167cb81150d3cff20af906e415834e41a8a6621f9d2a2af434f00d803e0dc85ee0d9a1ca0af906e415801e1b989222c48a9e546a1fe29f9516)))) (q (q (q (packedGroup 6 0x341550f2cb8c4e13a8b9233852fb37d9a8e7374e935b9858a15b8c4371c8d951b3d72e12396d10ddc3f637d86ce4be83764108d922898c423378bfe1328f6a5439e99310cd922178c421938c461b29b5208e8f0d0dddb3e4be86ce0fd8df636495460dd885e3378bfe1328f6a131950e1b143770dc8a662748ab63108f463d3864e6ca8e5e0c383763a4554737d8d924be86ce7b98d1e5418cde2178c421939cdd550c6c66418f0d1b3c6ce4becdf64be553f004813a12b800675152fb2a190423648d9a34a8d2264a801204a840a3c346cf37d8d9229989d237d8d0a4be8bfe337885e2ad8f4a6bd893e0be929e0eb86cd4bed2fa37d8c4a710929d4becdf6342827e4be885e33784ca299951554cc4c61b1551709f82ca7389b6a17080be1b182463c6c12a84f403f0b19c7a24f85c23c686c66ca803d543d4ca349a125541c3f631354eb2f08b2d532ccde2e18ce552ac23a71d8b8633754932a18d523468d953d9cf6a2378f662144f6b1b88f6a00a408312b802e0048a8602081d22779e59022c23a08f89020224c4f317802a313422f338822e13a422b3068df632c84ea08a822206f81ae00a80422f2808b7f6808951bc01a00e82b2741545f0cd82c66e8a18d00cc032575545748a945318f93553e9c8de3e9542f7c5849a11c971d50acbc273e532b50a932a605542b669932b154853260452c709184ca337523b1219749124d96258c980a5be856612451bf46f8486658995e58c980a150849146fd72a5c9973657b96865cc85360bb875e4485183455945e1219541455c47212694553e8c02e005817d3dcc91e8604f6b237884d1e5de2a1e54be30fb9b16076802a2f89e2903ec1b603e4f332788edd3c5c88e1bb87cd3c4c06205f4efb81698853bbcdfa7cb4e933a4866619b92393b7ca863afdc1a7569ba93a8c15646f4e9f30b81793a4c63e4b14e8b005826e3e84e3b00b801605b4e370049f9138cc0660ab4e2f128957d389ca8a05e4e2304383cd386c3ae84b4e172d99e85381c51e1468b1a00b846934fc1c61164d1708281f259b4c6b31a8d3e7904c430b189d23bb4c170d686212f8c07e7b440f70ee80f60c64bdf0b6a0d92eccd5a7684b831448d052dec7a273d419b0668bb238c434f0d39e952ddc2b652985992bcda8a5974aef1a4946d2a6caf680e49cb2a2881922dc51634148b32a288151eedefe27089ca46047630fc83f613744af0049d9111ecb5e38b441304184590a2cd7e16841632f08161065c4b611541630fd89262488161063c3f624989222fc8b5e2cb41632fc9cc9035c16254180d6063857a5518586552841254f816254180d6063858655286aa164956e15e954633b847a01d852e247892a5588b323438e1a3af9649063d53e12b94aa11e80d605895062918a4224783da555818e15b858a10d843a551862655b942a55884960a289321d8863e4ca418f065953e55286aa11e891e0f6955606394aa267898255b87ba24c8b3e4558a9a0c9418f52a816254180d6247899e26088b2063857e55b87ba22d955624c8b3e2a6832645e4a9b11e80d614b816254183ee047843e10a949255895327f98e92345497f2908a2236748b711e953e24783da12b47bb552847a290891e28887ba55583da36747bb55b8a422888d9e54f816254183ee11e82ee50a811e52494ca08c891e24c90ea07e955a0ba80d614b8802763874e1ee418f22c818e551954a16a954d22cc91e0be447b54f849a51440d724a89262908a4611e80d51f0c91e24a899e26082ba0c940d703587c2514441310b8411063c18e53247c354f81625419de612bc49e55944972478996260878e1e487f6784441316b9531035c92624a8526551816254180d650a842a10d953216b9549035c92624a8526551816254180d654c841210980be05895062678982552848252a8326124c36a0bb90fd120c91e24aa0a9104c16254185321099549035c04a54f81fe249892a149954616b954a05895061209c1a5588b7602495561d880d61048e21120c16210e950511ec52218941932e1819111bc7623b7419735f9571064c9262488b4679c418f1ae9571058c48e54f411b247892a0198119047c062248892a048a079046c30a0ac40cf247892a6c3409752b82ee50c40072609f11000ccd23318cbe11e8006000973e68399f25f2811a07b88263c3843e58f842e023849265540030018cd200084b25cd40030018cc611e800212c9669000c00632f8c7a00084b25d0400303380025bb84b65be848210b96c5000c82619384ae1f0811e07b811a1f088260638192000808e0278096065846e3da8f723818f1605888b6125a12a85f8f4511bc7c22f78c422bc8aee2de846e1258f123be8c15125c8b627388b111bca9a25f8e163a28fbe7694197543843e50b411f2f78e3238e8efa3cc8c422bb8c15033c8262f780cd001ccbe3318cd211e8c7a11b84b6126849e00140cf2e09ff68298c41001c64e5de978e5bc967207e88260268b823c3843e) (packedGroup 6 0x8a8d92347834608e867255043477c8800b2ab808a2a1822a1ee8df63648d1e7b98d0a0d1800a0569506337885e2408a662ad8f4a6bd863e44e913e211913508ac08a2a18a262888a1e0d1800a2ab815a37d8c260208d8a0eb822a59389fa008801200b81360b982b20de9eb60be8faa16789f214a8f3a26e8b0e7d687490dece06102982a18f911908ac08a2a18df6065c2fa7a6408b065815a37d8d9a08a812a593808a05f422b065837a110808b37d9e9a19c8d9a0208d960fd801e08b801e0058df67a686721178c1a309815a0fd8d1e53f858e1628c4e022950e33884ba08a444337d837a7a681963658d9a110838337d96e508bcc2637da1265248ed63138bc208b437b37d819636680820eb8d960fd9b3e27e8022004802e00d813a0b980060e089022378cca08f837a106844e11584431629ef90e0db3e37d8d9a27e813a00180820eb802200b82e604d80360048d960fda0fe759810e3e7837b3068c263b58d261d28926102944a33e41970fd8d5a354992a00d837a3b58bc20de80820fd8d5a64a8d52309950600d8ed63558df6338823e0e086b206543831069ac90decd5a64a812a00d8d563548df6364837a33584c65418d22550437b3108f0d0d2c442335434700291090a0df2211a416304a8f11056cdf66f288f630b9b3e3379fb6711409f04a8469002c16224d8c2e483816204f83ae24d828234294de30382ca27483f637d8a621d491ae0028ff6489809e2ad8f463d28f4e6ca8ec23979dfa47a8d5a6f78a26056921a23787363149dd24828ed626b9d4e2e0a091056ddfa47a879e1f189327d19e99027c88a219920a1cd9219002cc0e274866e34d9222002888a21992061cd9215002c91a2988a8e2ad837a3d18f4a2848a160d1834a6ca9b863cb8ec21f4838220f872a1b687c605681860278c3a2df882a1bb8dba3fa80091d4c16204f83ae24d828234294de3098c2e0fd8df62a194926f79b3e27e81363d991ae48d89d219b91e6485a02239d8ba50a0c9365378c2e303813e05883ae0b289d22a382822eb88ce46b92064839236298888a34d8ab63d18f4a6ca8ec26a58a0a2848f2e1d487c5233d4de0fd8df62408ce21328df62408ce230b920e3098c0e46b92363138d5252492223ac91ce3478d9628988ce3a4428324d8c1a3098c2e303813e0eb81620fd8df639b92464838ff20a092864888bca3548d1e3658a263e98cb278f8e93485926e2198e913e9cce269784ca21988ce4854bcb3fc8c0e2f28fa6485926e21992414a1c3f65248bca5418ce10a0d1ae3fc8c1a30983f6473828248894922f28c4e338524739b893630b8162483893604f81620eb82ca491888a48152472988c1a30989d22ad8f463d29b2a6bd94de0fd8df646b920648d8ff277e884619b91e64888382524818619c950d490c49a67b4e9312699f939bc93630b816248389d2058813e24d8c2e24088de48587b200a8cba3328c1a5378c260eb82ca2a38ba63d19b2a3a492061cb924239b91ae77e91e5490db2a468a116489493704f81622748df63648d0a0dd885e23d8902237823a00a8f0e1df8cd62eb893e3108d563668a5a2a18ab63d29af6488893648386ee47f8e931d99205310cdf63648b660fd94e924fcb1a5248d1e0be9f0e1b1801284f477f37d8d922d9877e24f8d1e2e2e12654c493f37d8d922d995051dfcdf652495050ddcdf63648cde33994ca13282f2091843e3c342f337d9bee2ff83f64e3812a2cb8d2611a9e9a524a12504fc08237d86ca1b4813e04aa13e3559eaa366413f37d86d23c3843a10d8cd61328241020cdf61b286d230b8c1a40aa13e04d813e09289020be85da2a1808235e953d058c3763068c260fd8df624f964e27e803604d81620bc824a1ac950e52482f90bcc1621708a66274885e2ad8f4e397877e02f82f209e81c51dfc37632e8902058893e27e81365938c1a3098c2e37d82421ac9aca1ac89fa00d9b3e0fd82fa7ad841a2a19cfa54f41630dd8df61b186d212d8162332876f08f8455058c37624f8df61b184c627e802e008813a71082e604d8036004964e6cf8c1a5378aae0919d66338843e0588b8a5248cf20ac85a63a4416310f8c1a0fd876e0588bc23b5874a52489f2310476f10f8bca1df876e2498c4351289b924fc37630b8c263068c422408cba33288de00a87b239b89d2299885e2ad8f4a6bd8f4637d9f1e3a482fa6ca86c6193a13e17e9f32004802e0ac859e342893e4a74e9384986c684f902a0049efa5b94e6f35683f637d8a8652494fe2cb953e84f9f5208bc41a08b4c433108df653f86721b1864a20e4c4337d9f1e0dd8c1a30b92fa5528e6e84f801200b82b23a49efa192924631092413a4e13e04d824a1ac813e17e9f1e299859e3428d8a4a1815e3a4827e4a7528754592853a4d43a50d860939bcd5a37d86c63a4a125310c15e39b458f356858e15c8c41552cdf60dd8c1a3098c2e0fd938e40a812a2579f527a6965e088950e849954735685123479ec6)) (q (packedGroup 6 0x36c8e1f37da209382c7ca2cf93ee37a800a1a190ea0f3815205e96bd1f2d40e1ee8b3e4fb8e0a48787ca2a4cf466ca9b8661286862a44e0b50387ba2cf93ee38291761f28f466e194de25a917d382d40e3829b723d19b2a1a18e6d2f8c67e7224b3f3878b3e2f88a7a3568dfa3bb893636690ea20096be05392212cfcbe26f28e1e0ed929e505922238783c22f88dfa6b483c643a917a05384f62cf93da03288aa7678e3e0864be32f89349387c7b6387940d2f8c63e4884a9377e91a10e6c5de0b58a9219f839a0d4829e2f898c93c4c67e1b04eb3725929d387c632488439b6f99e2a0e64ae32999ee918ccae218c94de2b88e1e3c48eb25f690ea5078e772998e765054f132b88e1e3ac83a64114ebb37d863a70d93013acd41e3a4c3424a74e7722b8f59387cae2387863318c93a9387ce1e2b84e6f77e929d387d4de45e8e0b3ae941d368cda218e930536cca662ae8f466ca9b8677e9b6d368ceba18e91292b8cae248849632208d361968db23688c3e3d18fba258a0f12b8cae24d24e070e98df670d864a4ae41a305987aa0d881a27f84db7178840203f4c533d78e4a3744b7f13d900d03fc0fe1114ae32df8ae24fb94f63148db619e92a136dc2ce6f28cc243a941650788ae4ee818606293fa344c7a231c9de27904cc319c82fa6e04c533148cc133ec8e680f4cc353d929d314dbca2998d366e4832e273941630e8c3e4f688ba4fe4c4306d9e7a306c16673b4c0b115a0261134bcb076885a2e9c9b27664ba30eb8f952b8cae22e2d2222dfc6464ea4ae34d28b7e2e2917a2b892226dc8f5e39283ae43a93ee2a29ea66f2941622b8676356835a1878512143862218a84620be814e13d821a02f80ca85787324f64b8b2cf917a2e0c61a4a74b7f2ab87ba45e92226dc8f4e39795824c04b3f19e941d287d17e19e913d27cc112116493f8139e026ba493729fa189240c3c67e848cf0fd83fa382484b40e88471fd8f8120fcaaa148851a36d8d02864482b0529f3a09347c71a287c51d2c1b21e887491f1cc5e7df47bf3e890151d9d7f21599911097d8e211f825d0d1c00a179a1c500fc3ba1799e19002cdf600f800a0d180761df85da1b4823a08c87651dfdefa7c38d911d9cce63389de6176905a7ad47531769de51d2c00e008817d1cdc47e58c46db13f9fe5163cfa2148455f11f848e1579809124d68657b82ee5ca43e73568625002cdf60028049052c6e63da404f3548529012c73648e997d00fc34610e8df600f834610f800a124804e542857a01f8d9230b8cb22f5842e6d3813e1b682b200b8256597942e163804a12197265bb85ae5ca404b65b9632654996a5be9976024875e01283e62cf814a800458f11c849a5bf96ea16b9701013c49237d834616383ee6fb800a0138076088938e2f0842e73e9b7e05f812e1d28d9232c84e11d2c3ee73e8d263478c1a3138c09013c49237d803e0d1800a078842e1cd847630b9d2e7848cb204f8c1a10f83ee013942e2f08d25013d74a121996e58c995265a980a02487be013449337d803e0d1858e0f183ae10f83ee6fb800a1029e867068bc22f5800e005801e01f84760b98ed652489f21d2942e1cd923a124474b24982464fa8cf246f915626e81be1d2473711c849a5c846db0fb9bee50a9c3d163c43a1b4434700282f337d8159097d8e211c990108ac22a08bc47e123986d08ad84611c9841056de226898472645413f1b886e62128029020c08204f847212798e904fd90a12298d5020c48e12a9c0900fc03e37d823a1b48226330800a10c84e100fccca11d800b37d8082364800a04f803e3c39b5219c8c4504fc13e37d8082056400b04f808237d800a056dc76335877e3c3400b002803f37d808204f8d92056a1ee52a82f2337400b37d813e2eb825e0208d9234283ae0f1800a0568f0e10f92c624088de00f9172459916e1d99161022c08a5ca849e5d7408b12c849a6704083020822e306834600283f637d83c61b1902a84f801200b858e09782b213184b602298ca08a8cca10fa0fd163cdf608b9e9900fd40e48a803e4a9422f176822d0d2c50e344422f0d183f637da126097867208b9f510d1c6e21b9802a2379dd1097ca8637d8346110825e1ac84c213180820d28241097c25e0d18df60fd86ca16389fa00d822d163d4922a183f63648d9a3488d5664a950600d9aca3358b922cb444304a964e0ddd92a366425f0d185c237d8a86537949287d891e002815a0fd9ee634a9c3e5418d927038a36294992a0208e1e710802200d86b209d825e73e9aca2e889be0dd837b4d6925a19992a90ddc37645091e27b592590ddc63e4419ac2469434737d83f66cfa1f600286c61b484c213184b63da808a7b99c3e73e8bc208ac76e338408b022863619291e1022d1c618f92bd002cdf60228a8608a8d9200283760d18cd66fb82fa1b4823a3c3893e34c43470228a860028df62e2400b37d822a364808a28983f60028cde5328bfe1328f6a349400b0028df60228a86) (packedGroup 6 0xb5a0c60a4829e78a9141246dcaa7468d2e2ad4757246827e29b8f2e1d582f54f2dd5625a53c760799e624c9a11411ca2e26490454e3c3de1e54d2f2739149052c9de0524ce72a08d2d1c6d9be1c68ce5055c18a74e8e3e055a0f542bd0ae57e5323032a049488ca1e48852670cd818a7989b2e37447bb1e78c3e1ee509b4c884e541ed09a1919079465d266191919519ad236479866a46b535b5e0966207f99f94d4cafa7dc47976f987954cdd3367de93494d3c8867d0533b06f88da4ce534707e8206578420308096694ced33a2155343434937a22493894cec8522628a262b750c322590c14ccc2c62749d614c1d3be191923148ed3ce4f793f221893fd1b9ce3a0d946e34f192390b7c2de81141a31b886e60684f2b0088f294c0c12a71752ff0489dbd4bedfde6ad81794b2c00e008816d4b1ca8641052bb04a823271744ff13fa0014a9c07638e82ae1c440af04a9ecd029c0a602b52a329289c9147dfc214740b71e880b54a7c932002529b2aaa1a54a5c5060e751e30be85da1c4404f184804d3a5d1e2116477301d8086207409378487723e0405f2d0805e024875e3a59fed4a1c23605e43170c583dd496de1270f9c19495cca21b64cbb32e9df1491cb5a77552432fc815947ac10e7488bd67cd4653490865219691e9490d1d619991f948ed3ca4f4888e4f94dbb75c81be3178dba289898a73951a346691961bb91a1489d67a5aa89325ae521f6b38d9e64a8081486c2ae25c9f61482c7a66cfa13e36851ef0189d8a05b51e30189dc546fc5e639e517f278800945ec8c61e8a0867214f77223879e3dd9aa545dc8aa4b249bb19ba11d210c84226e517301e88110d4c2de0d49c0140ec7a223181b240e513f84b8a5531acd5e31a8a8a6ad9ace80d913e349516f0a79fd145ac17a2a09c7d459dbb66d348df23d8c2e33647c723787c5391cdf22358e45458cde239151576919a362b598b9450da562fe513f35ba05d1f1c1da1f150670889e453f4c86e648433b1b8833903dc5de03d421f0878fd129bca6e419513b00291ed3eac9e23ea513739da15d44aca2255d47d739d87d5446e08e76842d326a82d1444c3f685851072a8a06943adeee70781f257950b70d78e0e7cf841613a500f1a2900d42bc1ea58150637069e1d417c5063da505b032887a086504706d83f27db4f270aa8f2540ecc1a09150171ec8621403c1da31788d67df4ff730b88e685b87aa7de86fe239829603b4fbb1e78fb92c9c2aa6ec433b2c08b260ce4feb21f88964a0929270192893eec86275f4fab0a88f2534ec61634e86213e9ce0a7904ba722f87a21a281da2e9884d3dac35a1a2862a78b4f670a582a278a4f3b21f99fd310c3a2875470b0218789068c84e00a414b1c2895501bca8206d81a21a2814a7669abe0b883f2010806e31043f30fc83f61364a172418ae9259c02a7cf463b3ce85990cfd0ae18e90b50cecc4e1b99ec200a432f34d832d066ca12285833e0ce89660664def34d8ded1c0c822206870276c4f3b72f85953bbc8be7504ebb2659b053acc1da85e4e9378aa17939dc3f20fb844539bc35a1a29c01372ca8a35398da3668d96308a0363724d5f3478d5d1ffcd0a23f47e31f887fe2954e0b31c802a6e54e074c993524c9932e4c988764ce46f31bc9d5136cc1ba4cc43031968301335ccda2b58cd5330c68e3789ad680d9be12f8c1aa02e46931a482bd2e0cc12057a0552cfd7de6088ad66064a1f19183411eed03e3bfa041040c10203c8bb10d0d3aa002d222002834253d929e2cf834228793ee1ee90ea19e89763d19b2a795941d198cdf61984a1f002951a50347bb0d08cc2002439b1778e790d0c7ba002839a38183411eec00a0e683420e98eb903dc29e03d43430e68b3e4fb8a72002951a0d190ea0d092564d0889a537934e546a1124d043434a7800a546839a0d190ea2cf93ee29c94de287834222687b9287dc96504439b4d2800a2878b8243a8be25468e76417906218e92fe0e983992f8c6860e9863a4c185de3c44b8328797da0024a1f287800a5468b824d1929a0d094092e0c00a5468a1e2cf93ee29c8b824959342225a1112e0c00a2878b825468e924a54b837258a1f5378b3e002934e54694de504941a4fb889629c87bb84387b9002ca1e0028dfa0654a1f287800a37e83b67fe4a1f4d28eb2537941d1eeddfa4a8400b4888a1e2f88a1e0029f261ee4a1f1ee85ee2e08a1e45c8b3e4fb8a7245d889636ca19643a8ae23d28f5e3d48ec23928f7e13d8c1240fa04237495a630e879a0619d3245a4db32e091722cf93ee22587ba17b8a1e29ca1124444b832e08db22f8c2fa2f84db350387ba2e0835a2cf9c4205e94164fb90ea2269b723d48f7e3d78e4a3d28ec229c84f640fa0423749f7630e879a0619d322434b8350387ba19e8b825074da32928a4e1874a932898a4a36547bb1ee93491f2c15e70a47bb50387ba48894de36847bb2cf93ee50387ca1ee800a43a8a9225d47bb1f2940e1ee8e0a))) (q (q (packedGroup 6 0x19183fe85e868a061862a053864a160889a0d380be1d592d21f6cbd624f47570d6868a18a802a34b458300a8d2e4b343ff1719a9a3d1833a078868636980ca0038aae191890e380a17a05e81860539cea4df934e4e1433b1a1800e3ac87b618c85c66a68f466e186862a29ea63568f5e3928f06084835a00382d60328aaa191833a85e868a06181c218a814e374834e02f93062398c2e24894e21e9858219292d20ff8c3a33e458323989ee09ca0a23999f02349433b0328646220939d084c6860038eb217181e21a1835a032800e2aa8a66191802a0ce8abe3d18f4a3c18ec2356875608489e20a98a863dc879a85e868a3b7916a061862a0538f6625386ea6a485821ffa1864d9458330b87da3a0421317180ca07886460ce8a662af8f5e3928f463c18686003a17a061814e160821224689f623f8fba4e248ff03288fd27dc14e191936a4df86ee1278ef5246c5c619180ca1a181e20ce8a662af8f5e392814e003a17a06182123d18f06073868a1d58d5a00a8c2e1ff88fe770879a538849e123892a51f911a01d952123fc6464de47ff19180ca4e7475717180ca07886460ce8aae24487561e5c00e278868635681e236980ca2aa8aae45a814e38097851d5c5c603281e2191833a2998abe3d78e4a3d28e6a3d18f061a1800e85e81860538dd2160834e4e6937602f9dc23ee8a121e69386192836e53892de09d89f51bce1da3f146df1d192ed171c68617180ca19190d11a1c63e03286464c745c7876800d160c6464e4863274f936d0d4c2a6003433b83a90bd0bfc8ae43042f722093990b0c3fa735427b19f8795032c67e00383a637140c331f99f5003c2c2032827a00380c217182fd0b0c0c2191800e4b840c31a180ca2749b723d38e5e56080c1031c6be11640c30b080c237d8fb5030c33a03282c219d835a3568622187806e0038aaa0dc80c20028f721e68c060319b722998f5e392814e4c482f613d8582086894a6c642f73d78e4a3d28ec24c484f6810821a4bc9f7a6c640c722b9311030c2ca6dc8f5e3928f4e3978f4a6bd89d209f8a6e0bd86d64c4931640480c603088ae0538dd20668f3d0cec06e00390b10b0c0ca2749b723d38e5e5608a6600380ca27482c24c542e305684425b942c34f292c1032c00e192913101bc2c201b800e1718eb603242c3003806e19192e1032c06e191800e192911d01bc3ae003867e7ca899201ba1461b7406f84986c1003cba20d680ca0038aae0ce868a39b8ae20d4a08e26482c20b88dd63568bb2187851201b87561bc8a1d1d5db723d38e5e191827e70e88fe75385c2040937901bc00e2ab806e82887fe28746f334a8a862c9406f39b89921a2a08e0ce8f2601b938d032c6460038a662ab8ba20d6868a39b8ae20d4a08e0b089b60b886f27908d662bba1720328dbe12f851211783de00a8fa67ce9dfe101847a30285c215d921e723873231a8a26287891a7b68f4a4568ec21d546f32ab800e2e886462998e023759b723d28e6a3b08d5a1bc94fe3658d922878a8a30393be23f88962a34dd700386464574ba3191800e18f931d2a3c15e1f48a1286348ff19193891d5c6464538896304815e1f3926e1bb91526ee91491bccd0a34a88fe287400f387800d1b7c3ae19f9f2a4119c41003c68600343f312e8445032c6f2375400f0fc9b723cb80ca00389d219f8aaa2a385da18f935e0d686de34d94251b7cd5a18785121438ae20b28f4e3978f4a6bd8f4641b81024f88756704941609d8f7272381d21f99d2d032c00e19f8ba243d400f3d688ae0fc9b723d78e4a032800e18f9361032cf5a22b83f26dc8f5e39285da032800f19f835a3568622117861e143a08e7ad81e205384f649486de00382e23da40cb0dc88ae0789b723d78e4a3d28e6a3d19b86299896a408901e7eb84f6374821a032808e031819a0dba18e09d934a4cd9d2d066ca660664f5b3d683f1055c86e05546e704986e53f2c7aa48248c32308fc944ac64682550e70689f811b8c6e248e50db08992fd42dc8024a140930249b4d1d2c74a4b24f330a98f312cac80a491433b2ca83393fde01a0ca493f21b893d1d8c76242d47035f187013a2c02e3a2492324891293f2cfaa3fd4f5b19f8f5a2e890f93d6cf5a3cbcd0a34a8f2d3d6cf5a6dc8f4e3978f4a6bd8fca3d141038238d5a1cc810244d4fcb176835a19f8d5a187851214386221178ae2710a08e6e18f062748a8e3f282ca34d9142002891e2a19c8e25290da05c90e60769c864a58a9a4f351433f2a08e09f87560bd90da02f873244d4f5b19f8ba218f90b935bc1da00a9e292b8cd6e79943f3461918a4f48ae23d78e4a22b867e4509abe0fc8f5a76682e2494c35a19f8d5a1878512188846211785da7ad81e213d814e08680be1b78bb24f3840249d46df356801e1b7925223b816e5cc8d8200294a65d14f5b4f488ae2998f5a45153db6c385a54f4c67e2e890754f3c40214b8b2e34987260199db634f8b463c351430618dd13cbc8fe0024d2f) (packedGroup 4 0x144850e529857a6c38066111845a1068f0e7c68bf20408bd90d3c6721678726169851214384024469f3e038841644d84ea1368b8679a42130d382120d190b90d3c34e084800e0d190a1084d4de0d4821200289c256293610d4c212003925d084c00a7a289c200390a208492b10d3de8a0024213352800e29992ae34d86667bc8fae3fa40cb00392b200289c229993c9003c00e3ec820d003c21200385c6032820e2ab868674086920618646299814e0ce864a4b7433b22b8b7d084c3520329306032820e2ab800e1a19d021a4818617188ae28789c22998c522ad420f03286464f08686084820e0ce800e0d6834e2aa8d5a3dc9b5e1a290150d3cd5a3ff88c10cec20e1a1835a3698aaa0ce8d5a3dc879a0d38a860328a662ab897622681523d28ec282f87d10d3c00e084820e2a1a09e1a188ee356833a07882d60328aae1918eb23da82967de9f864e182fe1e5433b083800e084868603286462a1a09e23b833a0a59cae434433b1bc8e91083c00e1a18eb2171800e08489ee1a180ca29986460ce939218c88821e78976054a17a3d18f4a3d781863c18ec2392a04208393a602f87d90cec5c66a68f4a3b08f463c18686356833a003821227b835a0328a66)) (packedGroup 0 0x1030039115019d46e3569ede019863a18784023834067))))
set_option maxRecDepth 524288 in
private def branch1tab0 : List (Nat × Nat) := [(0,17693313171084),(1,17209454072986),(2,55673428),(3,41730589),(10,105667),(12,53560973),(15,25944205457),(18,67196044),(19,33735661202),(23,2002453400643193353),(25,110488689229142998868891336690413653),(27,10946835956253),(32,61953188),(34,31723690040),(36,9023241145387685),(37,7434091261878297),(39,31455794829),(41,8670640303837831),(42,31988454023),(43,22994559117),(45,14321488055943),(48,4294752974609358896),(49,9058352492528264),(50,4583129584184867869),(51,28359862925),(52,3840672102620681),(53,55399466),(55,3500503712831706249),(59,984109663875323186975876),(61,13287192601221),(62,11016494979205),(63,12666706932357),(64,10458387462680),(70,28362222217),(71,14521590422153),(79,62496963),(82,16798344123028),(85,2784865535147537),(86,67196068),(88,27425315465),(92,6893260553465405001),(94,53551245),(96,4511425704497862283),(99,16317441463973),(100,16455825729186),(101,34415411899),(102,157492060903381140970650995716),(103,3501489495608205956),(104,54625934),(105,3735817411837107844),(108,14321487258247),(113,50688564),(116,32805062804),(119,26267917804111),(128,2562975973163408393),(131,34133033501),(132,7472374731782672),(133,1286683033156504785018897),(135,37558921),(138,44648608),(139,44646437),(150,21043878585877),(151,27961935952),(156,25146241683),(158,6839052829539972),(160,8495539979894922),(162,9058694482970772),(169,55929497),(173,28501422229),(175,4041993747406069902),(176,32797452963),(180,2309813013807095421572),(183,21516592782),(184,34417505444),(188,32397153444),(189,2217327018047162318865),(190,55673529),(191,3681702606172103232),(192,4473440513831441),(193,19364385929),(195,66945726),(197,7894518359990409),(198,12665898739848),(202,58550948),(203,17074503197),(206,3982512187776012),(207,4041781948190833168),(208,55617600),(209,63275665),(210,17205419666067),(211,605616960046680989242042513),(221,9023446627997322),(222,8952248679317567),(223,4476191175622161),(224,32397150348),(227,11016497343630),(228,13078217176214),(229,13078217176206),(230,13288005251729),(231,13078081645710),(246,31865277069),(248,18224096758276),(249,25145463962),(250,13694562561189394),(252,12667378015880),(258,30648912516),(260,15967657734801),(264,15896651830404),(272,17621762791053),(282,31455794826),(283,7225763712521),(285,61953164),(286,31869717640),(288,28367211157),(292,3319866251806781964),(293,8177301155289736),(299,24199113355),(309,13146932436016),(318,31720030256),(319,2021522502997254153),(321,6836922120737924),(322,47270113360),(326,25011775122),(327,8601641915868836),(328,32527967890),(329,16655125145234),(330,32529540754),(334,2253823699325828737036),(337,16792295131189),(343,22855838245),(344,8811239142405263),(355,16657541064333),(364,14315832778760),(365,3970394376047501961),(366,10915891057288214),(367,17058778143),(370,8178677569393348),(373,27427676121112),(386,4006951489216804523),(389,25550480554),(390,17071095321),(404,17480565685788),(408,16587347028633),(410,17479753039388),(414,66945723),(424,61980324),(435,13078749019148),(438,2021311396764721167),(439,27823250567),(440,8459670166540369),(441,12803069780109),(445,22280832846357),(446,14389802781321),(448,1144993555721692127773836),(450,8177094996856965),(451,28641142917),(452,7508382950172804),(454,4620180048600731845),(455,30254924469),(456,15696547383940),(460,8530729728574626),(461,11700577257992),(463,8177645701632135),(466,27971623559),(468,16312468589197),(472,4294265695281947268),(473,8596276662001700),(474,4439755275993715350),(475,8177161434907281),(476,8318657665518213),(477,9058697573914277),(478,4457450950872609944),(479,34407008900),(482,15970888681608),(492,27702433451),(494,4476192924932625),(495,14595956746893),(496,7436571093831812),(497,16589226065553),(498,5984762472143557661),(499,11688643994617868),(501,2264094093824460146824),(504,4511425017169654925),(513,4511953607518947994),(520,16245767637132),(522,2226585366655001762954),(523,11759150178276422),(524,11757088458443790),(525,99905),(526,24877543476),(527,7754467400040082),(528,2273262788112291829398),(529,9022689779223181),(530,9022689779198093),(531,14321487285390),(532,16383207117966),(533,16383207115918),(534,16383071587470),(556,14321218848908),(557,8813030826404499),(558,31998188233),(562,15489718126728),(563,50689699),(564,27836125841),(567,16593398635153),(576,30254924433),(589,30253613728),(590,11969020535539732),(594,8812892848237257),(595,15147331848340),(596,32805040788),(597,16796599290004),(598,16797136160916),(599,27425327757),(600,2291811121159741966),(601,7259132839403140),(602,100204091),(603,100032),(604,12390349482628),(606,4402420664750877220),(607,64084179),(622,17077648922),(625,2310138190942297470095),(626,16245767640204),(636,15969944684697),(638,31858448010),(645,17624591577745),(646,738988346639628114956),(647,55617565),(652,2310029047573469803669),(666,34283292353),(669,32808217284),(676,67233995),(678,32274501324),(684,4600510672747176580),(686,47270115416),(687,47270115408),(688,4902736442195976712),(694,17622441763021),(695,15491466895520),(696,31591069338),(697,17622442811552),(698,17622439637649),(700,4511425704498375309),(705,32273436835),(708,7755225462302373),(712,32274487459),(714,31862131341),(718,9022690719269521),(719,15481767485460),(723,16039743163012),(728,32405563597),(733,4402984989631785604),(734,8318657934755985),(736,5987930510351964701),(738,55672916),(745,15489719170719),(749,1034912775659350690308),(754,8388132650710687),(758,16524545215688),(759,13837351069831),(760,3572702457211719815),(765,1201699009486669683989658),(766,1792762621681474276484),(773,17205419660447),(774,3699788614818142854),(784,21381067409),(785,17623911331506),(786,67229851),(787,16662522611874),(789,34274623647),(792,16386971746417),(794,8986128462736034),(810,12963875762249776),(814,16455824417484),(816,8987502852270754),(821,8495820645188257),(825,15765402380948),(833,17212950832818),(836,17551303472782),(837,7328126363509257),(841,8636282440346274),(843,3627732949627649689),(846,8812748686059690),(847,15968865685556),(855,34289317557),(856,8319482697146936),(858,8847113526539938),(859,11153934196356),(867,7332188635869832),(868,67234028),(872,27296102066),(874,7755433906367141),(875,26267917806654),(876,14252498304657),(877,24337003141),(878,2365532642210070737041),(880,8989014123641904),(882,9024750286891682),(883,9024753373902498),(886,17557085609150),(891,8742560874013),(897,4331351124728128058),(898,17556010027170),(899,6838640511356036),(900,199475),(901,32930613901),(902,3483334290217181834),(904,7895133613273225),(905,58007693),(907,14524534255629),(908,12389946041481),(909,28501420683),(910,38609037),(913,8494923389156496),(914,221969),(915,204565),(916,28506688165),(917,34418829984),(918,30254926005),(919,215833),(920,25550480538),(922,213789),(923,7894518627905686),(924,4087232486191633),(925,48318088),(926,13288006038161),(927,110165535),(929,7190414149839384),(930,4511953607512106637),(931,15349993511486),(933,4186389995052933261),(935,32408674445),(936,7189988398604813),(937,191337),(938,12389946041485),(939,21380497698864),(942,15490256575118),(943,15147331840165),(944,213837),(946,59081376),(948,222017),(949,8531211309384866),(953,208709),(954,7588219999861902358),(955,16385488820934),(958,31720030250),(959,189261),(961,211791),(962,4511354096107732634),(963,61950092),(964,25952338079),(965,5984763572326273548),(966,16106311734925),(967,11686650724760081),(968,9023993152580144),(970,13764334261897),(971,8633458339625497),(972,55921305),(973,8811378326978195),(974,9021508097973808),(976,2111701426682226697),(981,220001),(984,7296518382493316),(987,25011709981),(988,17209721459866),(989,1173407681957128868364),(991,217969),(992,34418830032),(995,12393570708109),(996,8601302889474189),(997,25953921696),(998,4511953607518925965),(999,34423033552),(1000,53552781),(1001,8988952414484130),(1002,28642194053),(1008,2198914754519049976345),(1010,14114789614763),(1011,34410426527),(1012,14536584854256145),(1013,15965241819801),(1016,30659676804),(1017,27959304839),(1021,29986482867),(1022,29980432446),(1027,16591647241887),(1030,16590437715089),(1033,16588961583812),(1034,16312470165133),(1035,58545316),(1038,1912937800243756735624),(1039,25303962917393),(1040,34421717179),(1042,8175440759955591),(1043,16792291452981),(1045,59082385),(1046,4902700982944932364),(1047,2309344393156048262276),(1048,30254917797),(1049,21646613124),(1054,13215383698448),(1062,4584117578766046350),(1067,4616691838257209864),(1069,31864461961),(1078,16314605050500),(1079,53551117),(1081,3754291133480246404),(1082,11014211964945),(1088,13283432406156),(1089,8812476094559374),(1091,14321486209675),(1092,6837540732345988),(1094,4510438477393366148),(1098,30112006209),(1101,1182734944521178433528968),(1102,28476211228),(1103,1182643179879889628637834),(1109,8178261735546942),(1112,8987504732617872),(1113,4403127724828609172),(1115,16792295912069),(1116,4259152931316112005),(1117,1848139512847941003281),(1118,605503771077880293263745668),(1119,29175919188),(1120,58545292),(1125,13769706606622),(1128,3826243861036153884),(1135,25953120913),(1144,7226084010829956),(1146,16588418927761),(1147,13764334262921),(1158,4510297532808637060),(1159,16799285463178),(1160,108628),(1161,4402420388260260364),(1168,34421986980),(1173,1894366182268215311),(1174,17625794054821),(1176,24739127943),(1177,2038447214345595921),(1180,34418283557),(1181,31052613768),(1183,31733923889),(1185,28105054857),(1189,1792762621682010100868),(1190,1163698193149439382459524),(1191,14594463795733),(1192,17280318675596),(1193,3844292070489530509),(1198,14041766763145),(1201,34421713595),(1202,37821063),(1214,8530935482491021),(1216,14041762306697),(1217,63012976),(1224,4902630614200754700),(1225,4330717391811289658),(1226,12668313299504),(1228,6669957607950),(1230,16385488797841),(1231,14664815964853),(1232,7191381609062976),(1233,2562979757172204040),(1236,32273978056),(1238,4402841224718884881),(1256,14316511238224),(1259,4186426006745199240),(1262,3418385819118606),(1265,4403830237036587568),(1266,8740416827451),(1269,1996002546301737705101),(1270,2254328315861316740237),(1274,32930621074),(1291,32793761908),(1296,58540172),(1298,58542220),(1300,30113579037),(1301,58815584),(1303,2994524086612492),(1306,2272974345390257674302),(1307,14593272661656),(1318,4295746327935242320),(1319,4402419562538360844),(1321,14592593963652),(1328,58542240),(1329,2292128882443194942),(1334,4331351331427132047),(1335,130753),(1336,14458657797791),(1341,25953123993),(1343,34415670965),(1344,60140233),(1346,64309909),(1350,59081369),(1351,17622441762509),(1353,17686851298958),(1357,14524552399920),(1361,16723979094164),(1376,19253278554649),(1378,8740415749661),(1385,6633774846561786416),(1392,17551438220433),(1393,16385488820896),(1395,25140739726),(1396,13836950254228),(1410,32931931794),(1416,27952979976),(1419,30254918292),(1421,32932193941),(1422,30254932128),(1427,31858448013),(1428,32140284620),(1429,7614145051569800),(1430,22989052548),(1431,27419548298),(1435,3752000702277491721),(1452,15965777631336),(1458,16524537583269),(1465,67192972),(1475,32004480651),(1486,31181576296),(1518,17623904491556),(1524,9016976246595601),(1528,12254120585269),(1531,23932512403),(1537,17616119867445),(1545,6486178581737525),(1546,16791486146613),(1547,7508385767961233),(1548,4331350711309991953),(1555,4476193597595150),(1581,16791486152757),(1586,6556961928718482),(1590,34425391821),(1599,16244146210864),(1601,16868808159909),(1607,2069753352429886537745),(1610,33737496202),(1611,31725275198),(1619,17624981915701),(1646,4476191179575870),(1652,4295746325519301680),(1672,16797136153241),(1674,47270109257),(1675,3500503850672786564),(1676,16383207117457),(1685,27017157767),(1686,27017159303),(1688,17623379141231),(1696,32527967893),(1697,31588436629),(1698,8811378329066123),(1702,92324437),(1703,38403325466),(1708,30113579073),(1709,8530935485400226),(1710,16868545252552),(1711,25543124622),(1713,9018282573062156),(1715,32811104443),(1716,34418825929),(1718,16383207117471),(1719,16385488818830),(1720,27836912270),(1721,16383070510219),(1723,3418935574931468),(1724,2310120247737570400922),(1725,213845),(1726,13079560617008),(1727,4330505598130265223),(1728,7084723748284552),(1729,15489719176334),(1730,15491462938769),(1731,14588969297037),(1732,8460081672834184),(1735,1182643179879889628636298),(1736,16524813650120),(1737,16868546826952),(1738,211743),(1740,15487432736409),(1741,25011775141),(1742,32932193957),(1743,53310635),(1744,16861283575442),(1745,4474294779418),(1746,9058908438102207),(1748,64317093),(1749,34426711227),(1750,8354875116201114),(1753,1088251226483723187340442),(1757,51346210335),(1758,51304526913),(1759,34425397965),(1760,13288408691345),(1761,211839),(1762,12955629014522416),(1763,11016496292491),(1764,8740416827423),(1766,1739743749590442230160905),(1767,34425399521),(1769,25011775125),(1770,16797136956100),(1771,32805067465),(1773,16796599294612),(1774,14252096437905),(1776,14595949406861),(1777,14042972367501),(1779,30248091289),(1781,25140739734),(1783,34423814331),(1784,34423816891),(1785,25543392915),(1786,24739123305),(1790,6556685708891268),(1791,64084123),(1797,32405565645),(1798,51734693),(1800,566865534806481813436712090),(1803,32405536401),(1804,32126883466),(1807,34425383605),(1810,6676136600078),(1811,4511953608862430379),(1812,8989020060222626),(1814,181047),(1817,32397160608),(1820,29712021170),(1824,33618507885),(1825,8811239547181722),(1826,32397163704),(1827,33616407221),(1828,3843905110712587398),(1829,33322527),(1830,15491462938257),(1831,34425395405),(1832,16792295903877),(1833,8736110296601),(1834,4330717392616596032),(1836,4902701257823887886),(1838,63292105),(1840,66970299),(1843,6674118883865),(1844,14590714915474),(1846,15491462935185),(1847,34415411902),(1852,2180686195073774592653),(1854,17279518606498),(1855,25140739729),(1856,17548607042193),(1859,8599498025885717),(1860,3898336713567707784),(1861,27425315460),(1863,38402539034),(1865,32945055924),(1867,14664677288596),(1868,2217904611242115932302),(1869,17205822317727),(1874,4186426006743361672),(1876,13081841319566),(1882,19657938711054),(1883,14321476248200),(1884,32400839825),(1885,27417975428),(1886,14937669579918),(1888,7754883076790411),(1889,32677944012),(1893,7047339814490758),(1894,13081841052814),(1895,108330527),(1899,2310247052903114441890),(1901,20036262538),(1902,5160506106352254490),(1905,4186389995052933252),(1907,16797136145029),(1911,30252806801),(1913,31856872077),(1914,8390194910039181),(1915,25946829448),(1916,16524814698700),(1917,1984404021099373068),(1921,17622438871705),(1922,34287502044),(1923,16998448837256),(1924,28507736741),(1925,13699912116360),(1927,30254925989),(1931,1792762621682012202116),(1932,2032968233056112547972),(1933,14041767813261),(1934,15490524462737),(1935,16383207118025),(1936,34290130107),(1937,19364911748),(1941,38419578397),(1949,8847524773337796),(1951,24739123335),(1952,3627731020778377862),(1953,30648912525),(1956,8740414963229),(1957,47270111824),(1958,34410428088),(1959,34426708667),(1960,6678160373279),(1963,16317309627028),(1965,34410429621),(1966,17622441763019),(1970,3500820990655270020),(1971,22183746186),(1981,15902170780814),(1982,31856872068),(1984,8213862748890262),(1985,9022342685615762),(1986,47276933720),(1987,32930613892),(1990,44648588),(1993,4349364628132278416),(1998,6836920374334601),(2002,30249678495),(2003,28504849568),(2004,34410428064),(2005,12803042982941),(2007,12806021724696),(2009,4512232880380130450),(2010,25546005639),(2014,28642218644),(2018,4511425704483954829),(2021,29712021162),(2022,7894171539812496),(2023,8600477307580562),(2025,28494080651),(2026,34156170419),(2030,2254328210102042043524),(2031,11704364767244),(2033,2069463747259417567374),(2034,31856872085),(2035,15969944685713),(2037,34404386956),(2038,17620693782725),(2039,42803341),(2042,7258857692535430),(2043,39489129990),(2044,9058694886417572),(2047,2217814681019461767318),(2050,16455154102408),(2051,8811376969587339),(2052,8177645701663889),(2053,15414813339665),(2055,9293624185197060),(2058,67223204),(2059,58540045),(2060,14320667008140),(2064,11688989202617361),(2068,2309561166894157608074),(2072,16798347274957),(2073,15491464773785),(2076,8495679036007052),(2079,1792258147260438745220),(2080,34426707131),(2083,49903267),(2091,14592735267477),(2093,4259152724754768524),(2094,4511425704498371204),(2096,17209444354709),(2097,13836948417684),(2099,55407795),(2100,16383207119502),(2101,31998188177),(2103,16866929125044),(2105,4330505730185798208),(2107,1903624281370101055505),(2110,17620146364465),(2113,30648912533),(2114,31320001173),(2116,8740416823327),(2118,34290114235),(2120,17622438854289),(2121,28502747288),(2123,12803069782666),(2124,9023586195264049),(2125,17622442783377),(2126,5639131145183759),(2127,16106311734922),(2128,16385488820878),(2130,2310065182199291393162),(2131,24204447889485),(2132,34410428085),(2133,16380781469319),(2134,2584130318511991168525),(2137,4511425703418357402),(2140,34274628767),(2141,25011505813),(2145,11757019067589134),(2147,9998206727893516),(2149,25953123985),(2155,11016497343633),(2156,27425063056),(2157,34418831568),(2158,22860087309),(2159,16796194523781),(2160,16797136160921),(2164,27832172703),(2166,25140474513),(2167,4637627983304089612),(2168,30249676960),(2169,30248091281),(2170,17208109275802),(2171,28105065101),(2172,32805857988),(2174,7424717049151896081),(2176,297648249075377915778664831108)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem branch1check0 : fits4 (runProg 6 (evenMask 217) (s24623,get4 s24623 0) branch1part0).1 branch1tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def branch1after0 : Store4 := carry4 6 s24623 branch1tab0
set_option maxRecDepth 524288 in
private def branch1part1 : Prog := (q (q (q (q (packedGroup 6 0x1a19dee0ee951a0d186d21b08de619384b610684ce44087c2020a1067068f32542842e2bf93ae00287be18c8d463758a5e01992061b59235375c64a48a4c5331484aa12c96d5374c472586436f0db91d1371c4c20934dbf26c8992744454f153855664f4da749a86464664d6f72a93724e588764ec4d4b6af93e933ee0e660c90c933cd58e74394ad32ad97e6648c926684ca763b84a65c64c675ee84aa3194c97617847e6234c671299795314d93a1299779305d7ee35b48cf2338c0b40c86463fb4b9b0fd83ee7c648cf30288ce0fd83ee020815a0fb83fa1ad8b99302c3f60fe86162338c0a1928fdd302c6362334b9b35f8545233c8ce402863e3f64b1f0078be62e59cfa2cb8cf23654a2b28a9e7520dc01e0fd9ec905dc176179883505dc1761f0c01e0ee85e600f810639e86d27f29ba67838e761a18d8635d8d7e40b9f1a1068d0601c87c218c8af105dd4de2c783460ee85e600f810639e9b821a184b6133808211d824e3cc87be23a80ca47091d229781752cec4a66394b1f2c791c62c786464b6863e46f92bd2c7d51a29ad2e225bc646473483700f81061a184b66e04687115a10a11141a318f8dfa4af417746c91ba35286661a1413f479896a48d403737d804900ac8021c1401f00a801e41a402b00a8a863fc896e0038a6629a900641ca1120cb885e30e813d00ac01e3fc864641a80ca40d401f3fc802a00788be2c7864640d905237e8175007c836415813e06884ca40d801e00d8dfa05b80492c7c02a2358b992c0c676305417700a8a7e1ed801e2c780362c08b3a30d8176366904264a84752ecc4aa6454ab72ad997e1229a152e8c52a1674b9b317813d048c2220489db67b385a12dfc8022b64b6300b8022306866280c4b2731b8eed2bbc2a60324abb117905d259c96625d4ab711c849e6674a8f2a3994612298f12a3c47e12a999d29bd31e19191e521ec88621e9375289c64a18d864247549f705987aa27249e36989a1a69e8ca269b40c303099ee6808c8268140c30308c963229a0d030c0c267c49775268c923279a71259cc8e3289a6524fcf0e0208e26110493b0d18e9d248c4725a089325c2491b1268486243d80a24c996923fca862479f1a020902e0598d7e35d87ee44f8f9113ec4fa11c8ef923bc6be239c8e612384aa62948e7611849e61548c312c9a151ffc48665947db5a9848e5a7479719884e51d5d2a605e473f3c3965a020419715f81951c9cb526c8470786e9fbd1bcc3c687846df4c5924e18691311b5d4c648c46932a0a1c11a1d4c6472466306f896518ed826153855214c97f518ad09203290ed171cb622769c150cfc33e032907d150c732116904a7a043ff424800e43b439b27f89b90cfc33e42341ff42580ca43c41f35f490ae07c81fe59d436f19b918d0d4c0f21cf433b169826616642c72909cfa2e692990a1cdfe39542774d8925e1869145086c54266c42136139235066c87e22b9089065c57a4598955062c85a26b8dd9032c06637d819603241732ae8f4676793ca4974067192800a01994de05c89c218a4173019800a003924e05c92ae0a1819905cc00e7d5924d019c0ca19e800a2708a6605c80666e49425019c06600289c22998aba05c833608480ca19e8d5a0539aee09d88ce2ae8f5e39288ae13d821a02f833a06281863d48f7e3d28ec23d19b2a0788aae0ff85de78582c605e9736245890e6c0835276793f50d4d03e8108c3a1e69db90b1caba3d48f7e2a29b9241c94061e8885a30e8c6e3198ca63499c8105cc00e4ab8172032819b019800a29989c22ae8f4a6bd893a3d78e4a39a867a00390024ac88ae1b58a66066417300392ae003800a27080662998aba032867a3d281723d48f7e3b092b24a281524a281e22ab833a40fa0421ee818630e879a74c929105cc0ca00392ae19c8066078800e2ab82c617780662ab800e07886720b18276019814e00289c22998aba3d78e4a22b84f608680be785833a0618d5a19c834a3d48f7e3d19b863c1867a00390064ac83524a081724a487a244d8bae6e643534018bde6b8911a4a4870630f8caa75240cb537836e4d88352032436f0328a6600289c27a840cb003925e53780c9066c14e13d833a086836e02381990b1c3ce3e542133d38e5e3d28e6a3d19b2a0cd827e0b19d6a856a18d019c00a08480660e6867a27085c518cca8a76b406719280650ffdb92462406700283fe0198212270867a18ad58a4c543ff00280660ff91be08443ff270800e29983fe2ae8f4e397958244543ff003924d066c052066406708480660ff86622ab800e7c945c756290f90ffc346019c21201983fe19e90f9160c2da6959afd0ffc06600289c2562839b00390a1040c1d61b74067084839a1768212040800a0ff9a9a3d19b2a0cd9d1e193867a51b800a6a68f4a6bd89c229990724628d5a3cb80650ffc00e19e92b1040c1020d4de920024103084839a17682120028d5a270800e299946e2ae8f4a6bd86720408f2e4018067019834d) (packedGroup 6 0x82820115ad916608856a68743e71fe9af10e3d4da24542ff693993215a983507ad89e5ab81ea5eb42f70bf82f633e42ff0bf90ca22794210bfc89a22590cd0bdc38e0bd88ba0bf93850bdc3760bd90cd0e3d4224e088ba0dd42930a49e410ddc3764e58886432437722b887e43142df35b864620842970a580410b1c64648141e727e84b60049efa11241bb46c86464ad41b3345966e079973503ec0fa675847266140fb1278921036c5062f88041007c0fa84880fa036801e065c77e01d8049036c2de08380da13c81b2191801e2a280fa06e8ab62d7804a05a8196200862e3ce91d906cc0da0078a8a03e81b206e9ab106cd12a036c0da06c91f20b1864a4b642c706c80da03e8a8a00781ba4c6863e47c41bb356835a0f9857e36541b70d693ea0f941b3036800e47d419736c898a1e89bba23181b20fb816606d8c1a0658e5106dca8a0fb88c606ea0d21e88db206c8b7a2c7898a0b18e71007c1b62a280fa0fb87b623c89762948d523568d56310809e0dd802e01389f63648106106801e0e39fa6167843610e846e1268f22488438f25d8d56356809e292801e0fb8d5203e8a8a06d88f227d8d9204183761068a5200b804e14b87b624b81d23a78586264838e16d806f01b849a67299b216b995901bd79e5dd975657e8cee3d0401f0fb897635480fa2a281b623c8d56356809e27d8d920418376004841a2948c420b780da4c187f2007824610f81b609283b2078806e13c8bb501bda6268699fe31b945601b87e927dca4a2a28d7a34a881e82d8e5125dc0fa2a281b623c8aaa3668d96308857e23d809e7138967522849a56d48f70d6868a39848f31df80120dd8d5a0d6868a3658d4a18740db0fb80d906ace921b440fb0fb81aa036c3ae19f827a03680f9237c64247048231fa921221d92011fac8a221f91fd06ac2de2a281aa7268e0106ac7ea0b78e022a283b223c8ade2649b8e06a8d762088fe639c48232648a4e86b41ab0ec88f22a28ade26483ee208881228a8eb62938e16542857e0e397ee06a8c191fac2de3949e3a38040c3030896632689751efcb0a1e987bd0b7c1b623d8c2e0b7824681c92a27069c8e3cf42df0fb82de2da87ea35486862f08c4e23747eb0b79c1a23d8c2e06d8cda1fa83ee27d85062a28e727239a5639442df23d8c2e0b782322a2881228a87a636783ee385858a3498bc23cd88dd0b7c1b60fb88f609281660b74cdb01d806a091482b2d48cd90b7c2de20a4f3f0438e513cdcbc28024f2f706881139ccaaa3cd8b730fb80423068b712edc49a59d96f65e192565e24b730218815065c3ee0ee81965fb4b372cd875a2dc8bb5083d2324c1871e08392ae4c1864a4c4871e03282a64c1871e509861a4614d0b19884e11c7d232508864a5468dfa3cb8f3e4c4871e7d29be22878d0a4618e724ab4f3f01990f53cbc63e4d74f275cb86ce12796ca5db4efb15f857a1464ef72918a3a29481267e283060c64eaf3ab85bb19685b9255c9562464edf4b2816e1bc812a1884ed7035847211f95113afd21e04a80813adca7e3674eb338e88ea3e84e9f36a8ebd3a4c1c63a0c63619291e502dc0b631da15642640b702d8e761364d3f80a8f992d8c49a12c98a666a86ba16a99d52d0d6a612796b52c0cb025c984725bf4b03126848665742ef0bb8b02126847257a42ef0bb849a1218b410bbc49211c97020bb968111bd5fa5dd96f611b97890ddc9fa0dd4b4365882ee6024b0357b848658c49231229965246c00a1d7c75e126849e5dc979224c969520ecd5a8528e61146c51a50b475f4f184b2527451b246892252743e33568b01067c37a2bb8669036c16a06740d309b860e6328519023d24a19b930d011c0823c3812a00f8162597817e011807a239822208e808e036849e63f97be5fc961e64080d20bb883a63d40db3c3808204a817e01e81620518b6264d962664e875e07199260bb912e44991222258d3e2f59311023c8e612a848e63f981e5f299f258f8b42023875e03699c21af9a15036c2ee0f880d939ecbfe03d4b635b79bc65ff401f0078b612aec01e2ae4543007854139dc01e3d842c700782c518cc01e18c427b00782790d3c01e0d34d2f0078d2d39ac01e4be4e670079179397c01e4a54c6b0078c69395c01e40e476300787612fec01e2fe4dcb0078dc9330c01e3304c1b0078c19389c01e78b4e1f0078ed5383c01e7ce41a700781a5373c01e44d4d270078d25141c01e1414d6b00791110b4c01e0b44d470078dcd2cbc01e4464ab30078ab103bc01e03b49030079c211f5c01e81f47c300787d51efc01e6d947330079a2d1bcc01e383419f007819d1b5c01e1cc46870079cf9037c01e03743bb0079c910a4c01e71441770078d69041c01e6ad40f70078b2d010c01e010406724082fa1bc403f0d185e60ee868646f86d2041803e77b951a05d8de603d82a60a4800a198824e217806648a9e9604fcf466e1813d019c68605d82a646f951a01994511a1c01e179810600f852e)) (q (packedGroup 6 0x6f18a867ab8f9230d8d7e4904b731cd848e2dc4d8f54a848e56d4b73374961d2bdc42a138497b25e9b5a5668472557497b035847256548b77be8f2d1a6c0760fb885e0838b5e7798be677c8d8635d8d7e1fb869a2088aa231b884e1d280f626b899622d83c66a28b711a6c69a032945123fc85e47b8e0e44381661b8414b2c28af605286ba13e8c3623f986e627848620096a523fc49a11c96a242d987d052c6c20f3823e08c99ce126976903fc49a11c970502ec08235f8ed67c6902e02080ba37d88fe25e814a0f19f1a05e8802202806201c9e160318d8e2f68b9203f414b25e88fe0209f1a02e8ed640b814a0f1497b23f80827c68d8602e8ed640b8e1e25e8d767e24e1f02e8dfa0f34dcf3619b5a30d8b3b35d8f9925ec5a60bc48ff1768b3908bdf1a0029b0e08b4603169904e000422f08b897902ece1e02e85a637381c502ece1e02e86b61669f1a01c8ed640b808239f88fe18085fe3e648ff00f9f1a01c80ba1ad8b76020902e3b588fd02ece1e3e5803e7c680721af8b763b5902e02080ba23fc8fe39fcd8635da0b902ec0827c68d8600f80721af8b76387833a16682c208882323b5902e1448d762bc880a30686326ea841e02e4e1f373803e0198de61b79309373c03e7c6852e2b18b3b1af82f12b1c52e1518f8e4134a973568edd114dffe11448a343580ca420487f15490fd014cc8a014419b2a5819a22192111d1d4e6528893253e41d71d181d6213487721f887622892f521fd2ea21f92e52a5c19a4234a4b61f847e6144a2764a8a5524fc99e265892a28940bb262899202e491b6228c8a61f43c705e816e2038d766a241b306c84860f1482b20a806605e482b37e96e50f1c47e5b6428737f83c61b483c60a182f91ecd6e212397410f1c3c6171817a1ec8dfe5b982fa17690611ecc3c6171817a37f804a37f86c6246831a0f083c61718a4a1ec84c620a88fa3ca84b6332845520ac13a00b80123e09fa624f8d7a013859e000882a081493f29f800686d491b37f86c60f185c605e847624684c6335491b17183c605e84763c38dfe1b18b9a0f0869e0248b5278783421318cde2b1891a84f80127e9840a1d78bc2349491b2e68a95079c96e46d41b32ce9711000ca6a06c800237f8dcd06cc1e600085c629a8e1e07883c21ac817a06c8f0e7c68bf224641b338781e200085c629a817a07986b20f090620ad81b27be801201a831a19c82ee7d790fd0c6cbf284f41b30f090620ad800a70681e2171817a37f88ce11d875e2d99f0e130801201a81b284f8ac62a542f313e82f2126848e11c984277996a10bcd86e121847e5a99de661141970658159000c31a00082f229a431b0008e7e06541e729a81c6722400329a81c6000414b01880720c6400338781e205280ae29a814a706800237d9c8a3cc9e9a1df801201f89fa84f9d261d7917e255414b29a8e1e07881e60528f0d079ca6a2fc81e63c68381079dc8a29a40033a28e1e07880020798eb5246c4b684f84461128bd63ca41e70008a6a0718ece239902a1b0414b37d9e9a24f400338781e202b8a6a0718e8a38781e20f39c1a07886d21b08002130867243a81e601a9bfa7c3840a00b8f2a0ab814a2464ecf3a2a016387493f04a89fa24f4eb70f387d9230c8c25d24e8b29a81c63f38e7f37d8a6939ecd5a8598e6139cccca3c34e1f3878a6938bd18e6e491d1387c34642c4dcf07186d1110d0421108f0d2a5cb0a2a54da70569e860124d5719686ae3b18ece6e18f567c29b7912ad8ce12a985d2a5cb1a2a54d4b1bf9bae409950234687a603d4d17298a14d281c2ce28147bf2be87bd2aec3f62ae41af06b9f6923cc3f623c4cfb178916d327c07643642c30b088cd313c3fa33d80f5285c34a373471b24a8e890dcc3721c68df22418f8228586461a785c670b9cba7f68da646591a2694886236e919d1c6c646424437319190920dc9cba481437319185c637c8a162418f8248883721a7871a36e92151c6c64648386ee1d388621c64a973878a0b1a18d99281ca962828a0626e4a972a58d363ba8e7d1c6c71a69447371cd961d310c0d611c848a56847030fd8b0a2c68bf21c04be311d9ece02042c70b193792edc45e0104b7b11d9fca7c64a2702e804116cc57a7f2420741385460ad82667e741fb07e98de12a998107ec47e122992507bc1ee544849e54841ef12384aa56841eb07a81ee59982065e941ef07ea13906cc1b216c8a2607b9601292c8d63178b7a37c8a49248c1b258881ee2489601080cbb667c41b306c82012edc4aa64047db2ed849a1f64b7b06f81da1308b792edc7da12998452decdf22358f827378e452cdc26e1674b1f5de849e5cd482b1029efa20a4a4b21588522629eb9014c0522cd4a272488d1616c49f747d800e4ed49775198e2e5724923345934523ccb8639e41bb28981ba18f862e46d45d319185d244248c761c85ae61d47eb1fa8c923279a7d1fada6a3219a6d082c41601041ef07e81ee57b41b307d81b1080d66e) (packedGroup 6 0xda84a212680562d9809a265899a260828e127947e063843e1e0842a17bccba2ea44a3126809a26589821e387860da828e016849e51f405b33296c9015c05a015828e035847256b405b015809a1d384a252b958e1bd805a3b98e2a05e81e20bb810e08994328079495128c0560a3836b11c80d50a3c09a2574057026899626080561e3878625f8cca5b285d5015c4821d3836a015825b33c84a21269481015c91e44e805618b91dd015c91e44e805612686aa10d9465015c5ee247913a14b945a56b94ae56386f60158eda3b88e12393825a0a3957a15b85ce55f436b0da84a22478a1d128ccf2126943624c9471120c91e26085f212087fe01a9f0e7be8436128875e2558a1e07944a325d8776128943615694810dad4ba0da94811ffc982265878e2d4848217c809a249891e1468bd60358d325b2875e28788de0d0477725d94b615695dd128cc0e128897652b855a56b45f3779899626087761e38b52247892617c47770268996260843e4a1878117ccd3225f409b0bb88e223a8a3e24a89962668a2226085f220787761e3806a146811203c843610a80d620d818e2ea809a1e5ca4626784c67f186c11ddc51a03586b32f1818d17cc2ee20088ea02b8c41175c51a0354543519946216b944d146c48611c9459026c3de026823d0bbc996260878610f87810a1c91e837428325b911d08fd43e12694d1026c09a02b80d611c94d1026d4be12394d1018c47e511403722588ae42140330a0803608f809a01880327c68b7a2d7851a0bb854212684860a1855260245433a8907d0bbc0360a0823e053815e19290a90a0c03608f809a018803200f85420579f1a2de8b5e1028282146806a2c68bea06586ba0bb912634e8e85150c03600c8062026823e00f9f1a2de8b5e102851a01a849a12182860bb887e602424317c8b0100dc032026823e1768542018824200d8b9a7c68b5e2a686860128d7e16786ba3618402437803e23f82621e540ff03f87fd150df1a15e9d2e0029e12137cefa7c642871268486658403700c809a00d424300c809a7c68b5e77c8cb6012423f00c809a01884de0268032018824208f851a7228285146c6b205f8e9202c801658286150a1c09a01880320a184df1ae80490a1c30e083824277c809a00c828613784725c68c8e5c444df00c809a460823e0909df230d83ee018945a01286be3618d7e6d681a67be84de13984160e187310e0c0fe5cb42870909df208f842e02684dd090cb5e08fc09a00c9f19026c23e026867e1b182fa08f809a19f86c60908a866f78e91090cb5635e823e026867e01883a60eb83b61b1824205f8e920059f9a7d94243090823f00c80621af877608f809a0e983ae0ed8aaa2fc83f65378df63618d767618c360838b465ce83fe13d844a51684be12e9c4e14695261178542245423f018809a0eb90dd026c09a20a82865b2409b0e08776018823e0f38f32737831a0049efa14b813617982ea00c869e13184b6437976659d979a5bd809a7fb85d63a6485354a952e295438300c8382214490b516848e5114853018823e0f38bf200c96ca30d94de2d1890a4378851242c4be3f548535ce820e0f396e614686be27c891508fcbf208f82811ecc7b2129849a63d47b35ca848e5b342830d18c3508fc06200c8b5e2d194de0d1820e0a086be5ce844a11684be08f851a12686fa32284a664346fb1299901146c7b23238c8a5cd42832d78241018c0620a096ca00c87d90a0c0622fc82827198012309817e37d824300c96e5018c0620d1a1b105fc5da10240b31859f9615b81a67be4063018806686c40630188a9a7618b2200c9f1a0128b5e3618d7635f80f677c8bee05fa1b223f81a610285da02c8851069df1a773808601f851a00240b386c9f1a10280b2069826e098859d069df1a069800a0ac8519069c1a63a740b31be8b4e090845602c8731069c98a277890a069885923fc0324609d862c88a9a7c68b5e03d8bee6d68f7224a800a7849cd214648537618b222a69f1a2d780f62fb9df20928252028806a043840a1cc897a27186e11ccc6f204c87322cd836505fc03e86c407b329848611f96e1018c3e23a48f1100cc17a01e823208d893a2a69d86018817e049816200c88fe043885123fc25e2d7875203d86d23618979214c07a018817e05e803e2ca823208d893a24d812e08780323e886e223f8aa2214898a2659df239f8b561b4a1f20be493b01e821e058893a32d8af605e807a08c8032018816224e827a02e493b01e817a08c81621b48752056407b24e817a374807a019807605f9d762d7895e77c8af2379820e32a824e3a2890a138842e1258e7e3ad94d632394ed3add56a11c95a93a2c1262a89ae6387c9963734cab374807a2d79df22bc807675d895e1ae84e52bcc07675d895e1b4a1ee537820e138842e32a9a6211c9a1901ec93a374807a2fc8c362d1845901ec17a00f8fa240b8ed60568d8635d8d7e02e8e7e2bc8f920eb807a08b4dd324e875205e803e17682fa))) (q (q (packedGroup 6 0x4a8266031c306031426708c80c5034c22e02081ee1a886be01183fa027963603487bd08bcd7e01141cf59386123e64047011803208b891e2a0827a1ae82662aa83ae0739f1a2028f9201c9f8a6ea9e462949d79073c27a09983ae1af86ba011803208b9bae2a0831e1fd83922569baa264839e12e81ce7658445099c22e01180ba09983931fd80322a0891e20287e65128d7629542670118d7608b804600c8a826ea8986256826602e87f60c78dfa09e83ce24783fa0f98f9a71387960e4839638382450e5c2660fe86620aa9a810e4c2660c78dfa09e83ce02e86be1448e320fc824509ec04600c822e2a0891e0c7827a02e83966ea839226186c215385fa3409c4d0e5c80a1f643932a0895a09985723aa87d909ec0322a0827a1fd867e0e5839235a89921c59ba909ec0322a083fa7c68f9201c827908bc31e37e804617787fe08b86c22b1902a02e851e1ec85164f6422f01180321ff880a1fb880e177800a0c7822e02e964e18487f6530871a2959b0e1d1422f1ad804600c87fe20287ee20385de0c79be608b87f659386123c247ff1f685df0c78dfa01180320fe86be17787fe1699fa62dd89fa7288612144845a18c8b9211147ff0ad904e1ecd30a03291cd19dc8761c045df1af831e011803202e9f1a0eb880e1fb8e3a6c385a620f451f19d851d153c6c217e851d0c7c046361804635d804600c85de0c79f1a51280f237e83e62019c4e721869217e94f61f686be1538272169830a0a79e7e2cb454f1af87b200f800a1ff8a5e03289c23798df638b909208388ae15347ff43b8dd61c091c64bd84f605388865cd431f01185de00c87ee1ff964e04a8612001881a3e689aa0c7481b267831f00f830676d831e1af83251ffc032177902e3b58b39177c03e28b8a4e09b87f602e9f1a0e98ef6177883d1fdca5228e8a4628b860e713479704a9d81011c8ee0208f0e04a8dfa3af8a8a597817a41385a601146ff67486fe3268c8669046ff1bf9a3d1e1c06a7be47832be9e851ddc9d2442474f1ea8f711bfcc8e69244af12b8f3238d45cb30b80310e6e11228083990a8c9de35286fe2ef85c90a5c2a20a545d317491f514ecc762a88842295453714d85391c2c03e0ad470300093111bec49a12797951bdc35a1a2834a2ae86210ddc19a1918375156d2d222190a5141c506389454b00f8ea914dc54a5d485365d8454b156854a5d3401b0fe801a00e9fb91acceaa21246ab13d84f2434444b0fb83f602044138148a550c5c9b6263830676d8325026c68e823809a3578fa5080cf0e1cf917205e409b026868e8238cc1026c4061a3a08e31a9e42316a11a359834a0269652080a1720f583d21788411080c4be117847a1128e0e0c5409b3c3808205e823a12f809a2f486e2080849e1239939189c6fa5cd45f31919b46467888646a45ef434939e2219305162db4641e454321e939a22a9369146cd7e3c344a301a8709125c63a1658001120cd9a0f6cd5a64a436b0f587050d4c09e2a342ef0f58c950a3c4a65af422701c9f8a2a094a5064c59a000418f64788a683b411f01d817d046da8a2f840f3242849a1299511026cf0e02092ba11340972ff8be60204087247892a0e982b1015c09a02180560899c1a064857e0468096568408702682ee26589821e4822601580862479e122da83ee28f892624a899a288818e03c842a044811e20d80ae1c0881a03d8d7e2ea8ada1e5828d0bbc0562479e121fd87f2016428f0f7823d089c91e2499905026c09a10e80560218b6a026817e2479e12265898270685e210d818e125879208f88e20f7419301586b2047409b015891e026892678483ee2908bc618c411f24780d631083da146409b0478099063c99626088ea804411f0fb80562479e12021892a249852a2908a222608d9e0f687f214683522ed80d5026c09a047811b1278119047c056706859e021891e784892a26589820f687f214680d60638bc61e481120ac411b01580862479e120fb892a26095ca56f8c42046947e1fd812a010835210b85ae54e409b015809a706852e1d3891e56b957a5688cee0f6851a035818e2db8bc65678b322ee8ea6343409b2908a2272040970158c0e021891e78483ee24a8982310811a51687f604a80420d4842e54d405b046947e1279459015c99a2608482015858601689961e0878e025851a035857a026840610a854204685ee063411b12684b2568405b120809614680d601585920268a422658a22260843e1e1805a3674097015807e02683ee26589820258c4278d812a0bb822608d893e10b878d025c056026899626080961e38782046823678da1b1025c09a0fb8996260843e0648bd610b87865b28c9e13840571208a46290899e015857e162836a0479b02128828e035862655f957a02585f645144a3260899604787861e3836a026945a14684b2035805a568411f01584a22d9809a0fb8996266898210f842a1e08cba2ea818e035851a04784e1128c36a5688c4212c828e516436b) (packedGroup 6 0x9386620988e62593414b0438056014812a0fd88e605280762579ece00f80ea49f81a607a86c284f817e3008c060849b0e09887e237142132a0829a1829b1d07ac12a7b3803e01d858625c9a866fe8f8e20e41a70158052239895e01d91e249f8056014812a2399ece2578076052810e1b0a13e2be8b1a300840a069859e17e84c2093852a09b87e1069c056239805204a86c284f8b0a49f83f625780767b380ea052810e1ef860612d84c20d984560938eb23349ab905fc31a84f9a86239414b12794f1043c10e2398d7e015805204388e640a86c201198b607141335f881c5043c0520158436038843e04a869e1b0a13e2ff8c6210a849e630986a13097b21b681e202b40e340a87521b0405313e80321ed8056200880a02c822a1d486c2038847261f987a043960e231986210b988201484d2622410f10a88c661840e313e80561d49896038842a61984fa02c85ae62440e301584fa00c8802627875262580b2202989a62486c21ed80e210b85ae61940e358498a2115805213498a9015c05609e849a121986d015c23e510810e1f6805600c80b23f28b5e3618d7e1829f4e1b09dce05f4057043803202c8fca51080e21f689fa004813604e9efa3e584c637e8df635d9106361813a0048a5609980562448795038c10e1f681320528b9a1f6810e00c82f210080ea176852e175918202c8d863798df635d8d7e0698106083942e094824a33a843e03896b21cc8b327218bf634386622468f8a0958b0217d83e9052cb9a1f6810e00c82f210080ea3e5864e17685d6460803e0198de637d81a60838252092843e05296b23288c8a13541a700c85da1fc87fa1f780b22d78d763088d7e295859e09885da1678b9a10080ea3e5864e217803e01982b236a898e34180f605287d504cc0b200c8fca3618d7635f81321fc81a67f29efa07483927d341a700f85da3e5859e0c69fa604e800636a413300c88b20929c1a04d831a3e5410f04398a612696b5043c4b22d040b7706875e01d9ece05e812e22d40b302d826e01180b201d83fa0498042294803235f85b277987524b280ea0d3836503acab200740b702c804600c8d7e16c880e3e4880a2d7800a03a810e04c8dce37a8dfe02d41332a78aa602d410f035847233c40b702d803202c88021fb80462d78aa2043a0d22138cb6387410f01d821e791822275b40b7011803235f80b203a85b22038f9200280761d48b5e02d821e79182221b084ce1158cc606940b70118d7e02c80b603adde61d485b20fe964e184834e02b40b702c804600c8d7e16c880e3e4800a200880a77983fa02d801e0598df635d8c2242686ba093842a0438e0e143871a04c84e211c869a55740b702d80b2011803235f85b22038f920028b5e37d80ea1ae81a700c880a1d18dce533847253540eb37d804602c80761d48b5e0fe86c22a583ce8338aaa37340d35f397c224c97a102dc0b2011803e02b8076791803216c880e1fb87520fe8d7600182d20c883261ae831d02cc04616c803235f8dfa3618de637d81ea02c87f608380b60349c1a7be81d2005800a06980ea22c8a3e1e885222c38bf609184a210b84ea061800a09680ca0849215096cdd64c242470be806a6c484ba336892218a40eb1f78e79034c0b637d8de6361804616c80b21fd820e07a80323088d7637e8d7e2d783fa15b8402144850e1b080f60918266034800a03a825a0f940eb00288b21e587a201085060d383ce2f782da03a832626f835613d949e053819a678935a24c98190d5d09207f88a203290e2427872e28142671f987f22018f720159e31091c5b200c89862aa89aa2688ff600281a61fc8e522f1a0c63888791069c132126943a521893251d413352c95b224c959102dcd8601185b202c87f607a803235d8de637e8d7e6cf89fa001802e6ed852a8338cfe7138aaa26a89a251a837a032866902cc1ea011803235f80b217591823088d7637d8de63618dfa0699efa0e087f2201826609b83fa14a8b0e04c835602d804104cc0fe0d9813206783ce091831f10a84d9099c5d635d918200c804635f8d860699efa0e088061fc87e616c81ea02c86be37e83fa0f886f20998bde6889e3102cc6c202c8e9107ac04616c831e011803235f8d8616c86ba0e49efa1ad864e35d8dfa1fd867e0c685fa13087aa8339c4e00189aa3fd832200281ea1fca02e4894393004831a069431f361804600c8d7e0699efa0c7838303484de002431f011803235f8d861ae81a67be85d6460864e35d8dfa1fc880609b85fe0c7867e0d9813207a431f68895d239441eb09281ea41d909243b9cce428422f17e822d09ed6a211c96a5099c1ae0f340ff03f838108bc52a00b89f9034ca822c44047011851a0118d7e23980461af80d200c817a3e88232099808233d83fa1168bc22f3822e03d42670348032020817a08c8fa21af804633d87c208bc46214a40d31af86ba0118cf60fe822e02086a207b80d218387be0998b4a23c8c4e2e484ea0878445099c082)) (q (packedGroup 6 0x18c0d61218061000c0ba051800205681bb0928e01051c0ba07d81e606e8d5a25b9dde0a08a9e05688ce7c680823b581461fb880a05a8d7e3e694e229d86f248f92d651785c249841f72a7815a1c080ba2a29f1a0208ed6200880a35d9a8a097896e0c190d215688ca45d40bb056821e092808230b820e02d869e2a28d7e0d5805202c80ba35d902e7c680ee3b59db674d8f9a200880a0c18f920cf83420e1825e2dc84f6034c1f6034421f3a0864a2a28d5a0208c2e0f880ba7f587ee09488020d39bde092820e30c8c2202d88ce0a18a566a2835e0ab821e0b6854a76d42db2029f7a253882226283210abcd320b68cf6601425328e9272214424b0928de6056424b3539f1a02080ee3b5824a094815a35f8a6a05a880a2a98f9a23382fe0d98c1a0ab982a0c0c5fe06b42ff1c6826260a425309280827c688024588325092e17206e423727b81121ce86d61e341330fe8131070c64642492364818302442418f58ea0666c341630d6868a573a1d26f581c22678411017d6e6056964e2fc83f604a805e06381621068c2603d965e55141635938bf20fd82363e78162111847a17880f653f9bc255142373328235063c15a5b9805e0638cca092823711382364c0424b063805e5b9815a04a8bf200083d6597964e17e841a0948c4e09282fd094cafe163424b0009e9e00c817a87b9cfe1928642092418f01796e6056812a2fc80020f5965e3e7818e12f8ce210c8252180418f3e780020f5815a2fc96e601783f231396e6056964e00083d6017812a597861217e803231e856a6e78a9205e816275c91ea1138cb206343f30588479017cc1e30a96e6056a02a36387ee200880e0fd964e0738f9e240835e0fc805e0f580010fcc3f604a84be1058ce2010843201c8495017d6e6056964e1fba02a20385c6363860a7ad8c2a30783f62008f9e240835a0fc880a1ed844611385e232c83d2017848e61743f35b9815a80a964e0fd812a20388021fb8c2a30783f1073c7f607343f33e789020d78e0e0c1405f67a964264599fe656805e686418f123962a64c994a65098d21a9818e13f43eb0fd823e130893d0f5d94e03798050eed48e12695b90edc3960e7875a6828472665439f67a8472663439767f847266442532d28c4d025d2ca1128bf631d86e61bc825202543933598a7e3789b9e7828b5635143832219265037d50a0378d7e5b9424f189848e12696d5037d50a2d580720e48d7a36280de2a68c360e08bf240ba0b9037cd7a54280de03b9db5049d02e3b59f8903bc12a049902e3b58f99037cc223628d7a35f839201c950a2d5815a0fd809e35180de00f8f1a0e5834a48640df05683f6059880220280de24a826234f40df08380720518396010866284d80ee037874a09382de83e9ac50e5ceaa70f9b0d0e4c3925428d7e056439301c8c2e74543832498ed60fd8bf203d435702e83ae01443532c5807276d8422342434f650847e66443270f582290c8cc6e77a431f651848e685419315181910bdc6be01442bb57082f50abc2ae1a482b90bccb967ea42d30b49a7a69d8c8668242db1c29db50b4e1326858c7e3269a190a2d4e20f240c701480322008a7a2b940b73b280b64188dfa5b980b60f0806638e86b205e40b702d8dfa0318da602d82fa1028012084831a1b1421329f8481080ca7e28240c737e96e60318dfa056902a73740c737e80663c3808205e8a7a11040b701980c64188b5e2d982020148ad62b283c200282b602d42030318b662d78d91031c2022d580322d18b5a0319e066b48a7a01982121b19dc63a58391084c20200c8b562d18b5a81880c6781a125031ca7a01980522b580461ae83b602e879608480c62054203019828a0148ad60118aca1ae808208482010a2cc662be806605e8a7a410835105dc456106845a1018176285427b19292e109bca6e18f862e47d42571be88c1094c7a61dc424b47e866e46442476cf8a2508fc60a289421f3468d2203d42133689b3d069ccd2244417f069817d07ac11e1618ce503ac00a11d808201d844a00f80ea6f09e1207a93c605f848a24341eb069808211d9bc2784849e11c998a24c980d05fc17e68441a71278472666417f122997905bcd7635f859e1cc874e0ee413316888cd043caaa203880a2478f926ea9f8a2628db1038c0320fb80761d480ea05b9fa6167405701d83c5014c056014810e05f86c204c80b20389892611853e071413305f86c204c805201581ea239417f014805604a831a239813205f859284f8c022c68b0a0fd814b18c895d04cc056014812a04c814a0c6a13e1e088e5052c13204397de01480561b0814a2398bf204c805604397de1b0814a0118052239809e71c8d7e00c880a62697de62b8f924a7414b01d9f0e62b856607141330438056014813203898a604a895e7b38de637d820e3e5a13e2ff98aa3188c824d488ea6274133011828a239410f015805205280b240a80e21b081320148056052902a02c803220083f601c812a76d810e) (packedGroup 6 0x37d820e01b801e014800241980c2027c0ba02740c300e8d723608de600780520008c4203e837a0eb8aaa04640bb02b8bfe08e84ea10b80c1020c666474406f00e8002007992e01b91e653780d101bc03a00080823c3809e300812a6cf80461a881ee01482f63a08f6e16685963609db63868a5500ec00211282562ad809e2be8b0a2c6803a25780570c7849e2ec40033a08001006c63a0378545000c0322a2806e35d801a000964e27e9b3e03c944a060401b35f8de602c801e00c8c3202e801a01580ce03f405701483a60eb8aaa02c9e86038891e01540cf033800e47980d31999235033c2424d5401b02e8d7635f80b200782f603480322a28c3217280fe7a1801a16780d63a380ce7e240d711c9585033c03200f80cd034cd7e37980320de866a03280d286f9ef9034cde60de866a03280ba0bd8d7e01485ca02c801e00c8c2203480d635f859e0a684020b08c2206b816e136909a10a8e55033c7ee033816644f40d72a891820489099034c19e0f340bb02c8d7e0bd89fa0049efa1679b3e00c8a8a35d813a001801e59380521728de608380ba1fc8e9e7e9803e0e9819e18a8ffa13d95860f940bb27e80127be813a00780b20bd964e35f82c21728de60838d7601480322a28c221e582662aa89a62a88ffa01e8d06067837a10683ce03480ba566849a51e40bb02e932501bc0322a282e201b877e065801227e40bb18f882101bc03230c8a8a0b883ee018840206a8e9230885ca537841a083806e593880a20080ba2e1906613840bb0e5841a1b1867e2c389e211583b631b823206683ce18f8aee08d932d01bc5ca537820e00c8c322a282e20fb80621068e921b1867e2c3840206a8c2201289fa6cf822e131802200b970e02e803e0b980d20358d2a70f859e28d806e1db89e101bc91e24b80322a282e23a48c3217287b610f9ffe250806d035c03e012813a00c8a8a30c85ca7e9859e35e80061c885b611589660ee9ffd034c6d67f340bb2a282e23a486c601284c26cf867e10081aa0f382a602e811288040bb07c862901eca8a367863202c8d05018ca8a1a1803a3478d9500ec6860419c9d007c6ba014401b03580021018e922a280fa1b1830e03f955202c8d7e35d8dce1679a8a7e2801e84b40030068002020815a00ac2f602c9ff1006c08230c80ba000802a0568d7e35d803a7c68802202816a059806201e9bae1e2810a039801a010407b00080ba0208c320568d7e35d9f1a018807a00a88022a280da2928c0a306874a03440630ca892a0188dcd036ce02059816a200832a0888ed60978dce01880da0e8a1720e280ee381862e35b40ef200810e00690e5036c3660348e668349b4a82340d30b7930501ec02a7c6816605a808220287ee200815a35d8d7e30c80ba000832a2a29dde29d801a01e83b23b58dce01883660109b0e034407b0068ade00180623f9804100ec0820568d7635f802a02e80020ca9f1a3b580ee05a8f9a00e8062306807a2f68e0e1078b862e380da0d98352034c302168407b35f816a00e8d760188c1a20280e636f9a59018c32a098871a168403b00e8b0604c82c24cf85e20ac402b0208c3202e800200a807a35f8e0203480620ca836a85c86961c183de0b58cfa178833a63282c22fe830a0c48d2e1058451034c02a01e808235f80020ca8ed60f1822a33e83dd01ec07a00a82ed01ec0827f5880200a80ba000807a0d3812635480d1049ca8a3658d1e034c80239a820e0dd81da051407b7f580027f78dc900ac15a020802a7c68de202e8a8a0208d7601e93061aa8d7e000832a1fb880a38e81f60498ed63e69a8a5388306097873608a8386063864628780d2434418f0e286526be41277e2818e0ea80cd01ec08230c80ba000832a7c6807a3b58dcd01ec0827c6812601e8d7635f80020ca8a8a2919f8a16886e617f92ca7fa84e5049df1a01e8ed6000832a02087ee35d880a2008de202e8c2231d8b8635f8a8a2959a8a7e2833216985c24c183061aa878a17883ca29281ba17c858901ec07a0208d7635f8c3230880ba0008a8a31b9f1a38e81b26c181ca3b5812687a813203d95460d941b30ca8d7638e8de235f8c222a2898a26c89ae265853a6a29f8a16883661448e6901ec8be378808235d8c3202e80020ca8a8a85088ba5718eee2b489b226587421589ffe07281b64e8807a06c8c8a08341b70ca8e3a7e283665518e69051c7a27bd4003092800208380bb30b8081000c15a06d800202e8146777864a17481e607e8d7e08141e706d9dde02e85e9051c15a31e814506dc24a07982526df820e0a081e60948a8a365800202e9fd60878e3a06d82ed0a0c1e609498da2a28d96727800202e8a9e0a19fd620087ee2df9f8a2b98e3a27a98060a29b41094c1e60008d5a3548a8e7f58d7a6538e3a149421f1908636434931a22b834e2a388027f541e700080ba0928a8a0208c2e35f8d76079821e1aa820d087c55e1d941f729d8e01079c1267c641bb15090d100acad600a414702e81b9)))) (q (q (q (packedGroup 6 0x8616398813a00c80527e68d5a82382f60c1831649d8079009c0220148dfa0008006011801e3989f9a185813a3569d3637982f63c3992e1cf817a76d8faa165863a01a402300196e6001805600c87ee20380262fc812a00e8002008802e0d68c325389bde20e85760a1402f00e802200b85e60f3403b00885da02d402f001802e12a985e031828d00bdf5200040230088006015402300880065b9402300880270018159008d02a1b1400f12581920378f0e01c873d001c00e007867200081aa2ab8006009803211d84c60088cd60b4871d008c00e001802600c847619c800202d8402101801e06a8e92008802e084402319c800200c8476130843e007809278784c60f08aae19f82b20088ace33789221c7907643787ea12440230168a9e0fb803a00882e67c0820100ec21211d4027001800e19c800202d8402101801e06a83c22a78e921a0867e29e9ad2171806e00e8ace01f808601284b6115806200880260d983e9018c67200085c60079ad22a7867e018805a022802e4d48469022c2e67ff406302d8a9e00783ee0c6802e01882e62599f01012c00e007800601240873ca8116009836602185d611d80aa0299b5a2e58c75021c9fa016823d01fc7de6cf847500ec0026b48a7a02d84023e09e326cf8049001c00e19c800202d8402101801e06a83c22ab8e921a0867e1b99e467b392ca38e817a04b82e629e9ad217191ee1c7803a6c3872201f8ada204800635e8d522e8407f05e85c629e80ae2a78ace20088be310807e10b9f0202584e101fc45613482d100ec846787400f00e807e85480b600386c60be85e61d5408310e86c501fc03a0009eb602d406f29e951e22f87a22769e3100ec03a37e800100ec03a01d83ee2a5404f0fb84061448e0a0a4403b37e8013000800e19e85da00e80120078df601386163688e62356834a020807e10083ee1bc820e71c9d3611884161d884ea0f390920288e760a984f605d819a0028bae0218cae303806e36781a62f18d25021cf7a3e19b2a6e18f566a691a66dd922d020c4020fb86f20d88bfe020407f00384020fb800201380120078e621bc8362356834a368861637d85da00e867a118807e020c4ca1609f9a38381762e187262348c7501fc00e10083ee000804e004801e39886f2105867a37d8d5a083834a176803a74d876213a83ce39d82a6032807e0218c3e02084f643840874aa90f250082ce0e0408330f90e24a3814e19b972d01fc07e66b99c616a99d901fc0ca13d909e0cb81fd013c00e0008402101857a356857e01f80b20134013004800d013c56e7a6401719c8001004e152000400f706800e00c87867f29efa1ed801200581d235f9b52020843a071842611b849a0869821005c00e7be801600480322a28c22000804e20e80b27c1404f0be800e7be801201380831b1831a065404f000835a0be800e7f2867a00780b235f804e020806a66d849a5d6408314d849a4ca404f0be80821ec400f000867a3568476027803a022808628b860e1818c4a0d6a0c237d804e0208b62003806b0db80ca023404f6ff9f0e01a8b6628b9c1a293881e356a0c211d86060fb8f32346870e7e6847611880f610684566c984ea06f838e1b8804d027c2f64b182f9021c0023569c1a021861e6d49ace2a1800a82b875d021c01e095408315485324ca849a5a2404f013806f12c8b1d013d9f2126977900ec0521b4403700384b212699d5003d72e127976d000c06e00e801e01480023798df6083800e6ce9b3685d84061008036027807e013802e0f6407f7238d9e0028fe21d7403700d803a014806e0039b36100800211d906600780fa1019b3a379844a13684e610682f21a1807a723817a03280ea19a403700e805201b800e6cd84020008476419801e03e84068339b3a6ff8de6112837a1368aaa0eb8e5e1068686803400f00d806e00e8de601f800e0328f3218f827501fd45200dc08248a806e01f803a007800202e80fa00d84ae6fe403700e800200780ba03e91e601b950a01f8de637d820e014844a101923603383ae0e980ae1dd808625a93ca3ef8a5a3d58d9e030850a1a1813621780360518199033dc9646b40bb479803a37980d1020c03a37982f63a080ba03380da4798082035800a04f9a99033c0ba00e806e0bd8e8200080ce036c0ca3db80d734a859d033cde648d801e03e8de637d820e01482f603380da035809f419809d036c40247340cf36080cd035c01e3fe80fa6cf8de637d820e01482f60338d720168a5604e80c1033c59e47340c33fe80fa70c992a0919bfa0309c8e0e1800a29789c205c40bb48a806e00e8de600782f63a08002068859e1008d8235c80ba11d805a6cf80ce11a813a2958aaa0de8ff9033c03a00082f63a08de6068859e01b840202e84766cf805a0228d723608d1e37d820e112801e2c28bfe03381363508c160de86fe3fe9352295836609a876a2728b623c940cf11d8bfe11280c20de97ee119820a13a40c31bf842e13a40bb00e8de6) (packedGroup 6 0x68d5a45782263f093a900dc002009930600a800e19193c2007927a01080364e24043000800e29c8646007927a009930600f803200a93c20578c120108a7e01183be2b5915e012939e1e795a63bf87c9012c1be6b78856005872a2758a05011c0026c280163dd933a4e740436b198b100fc002003864627d927a4ed8032009839a4f04033000802a003864621780324ed803a4e280424348882229803e4e74043000800e191802a00c93b600e938a27d927a835939e010915e0f4933220998a9010c0020098032003864600a93b600e938a835939e21c801627d927a4f08c0a60b9e924ea403b000885e219889a222804100cc002217802a003864600e938a00c80464c19cba37c80164d088622ba8dba4e74047000885e21a889e22380434e790d268c801500ec00200a802600386461719306010801e00e9279010c0024c1885e43485ee22a803f1e89e3e005403b00086464f080378358dee4e7403300087b6217802a003864687990d24d0886e6b6939d00ac002003864600a803500bdcba005402b000800e191802a4e2802e87990d200c889e21b9306317939d00cc00200a802e879817a00386464e2815e2a78d5a29f8162877974900ac00200b800e1918026171864a4b8802a00c927a0d6868a6cc8ba62b8915e31d8b862e7868a0d68d5a0068a1e09f8a322cf4033000800e191803100ac002009802e171800e1918c3a4f0803a17b801e00a403b0008c3a1918ba600a403749e803330e803100bc002003864600989f649e8c3a00b4033009802f0cb93c100ac32e49e40270008c0a0e49cc2000800e1918d661a393b627d927a4c182ce00a80264e2402b0008a66191889634593ba3d28f520618ec23df87ca6e2879a1e78c3a062939d009c0020038646008cc0a31a8279003c00247d800e46b802a0089236009930600b800247d865e729910a29f9dde48383be27a9cda2b7801623699ba485402f00091f600391ae00a8022009930648d865e2a78c0a424837e4859d9e7298ec64428d5a29f86ae1908102170896e09c802e1bc804239d845e1eb81422958eba05e402f100829e165850216f840e36d402300091f646b802a004cc0a0e4400b000864600291ae00a84ee13c83724c1400f000835a0048646008923648a868a00382be06181da48583fe712920e2aa8d5a000888219689626739586677930633387e200d400f004864648aa1da00340230008012315802e740802100bc002191801248a868a3fb83fe0af81861909c4a25b8c6a48340131918fee004839248d40131919bce442801214088f5002c646002a1e613b9091002c002191922a002923613b84f2424930687687c64428e6e48585ce0b2899226c901a23d8016140887268a9c5a16e400b000835a1918d6631584ee13c90924c183a2879800900ac002191802a48d868e00b9e9e8209b564c18c3a19584f2370402f190896e191802a48d922a00086561a38d660d286463fb8dde31a930648388962988d163d18f4a3d78f526ca8ec23b48f7e6a783322848ae21888e6281084f2304845e01390921ab8cae38385c26fa402b191922a00a861a442402b000864648a9d9e3d19a9a2e286420a9896d009c64648d83721719cba37c920e005889267f88d648580264429bce46b865e05540270dc9cba07882ea070402339b89b6026864225b401f879800227d400b3168009006d62e35682aa1bd401700082c5004c65a17382ca3ab400f191877644285ce355400b00086961de8dd9001c7422c940030008016004800d000c00e005800219c802a7a18afe001895e3e885221854007003802a7068022002801a0098006005800219c801e08e807600f8a2a486871100ac00e0068006005800219c801e08c83ee05d80220028016000867200381ea15b895e1854023003801a0098006005800219c801e08e802200a811e15b8b6a71c86163688812257402b008800e0068006005800219c801e08c83ee05d402324b8006008834600594220329231008c01a001800e005800219c801e24b82fa008802608e8d6215587b1009c006005800219c801e08c83ee1d48176779402324b801a00180160008672007823200383ee35682fa28584567a18e16779841a2bf814a05f401b001801600086720078222003842e02084da13a8bfe2578cbe1c98b866b894de31d400f00380170198005003c016000801a003802200a9eb5008c002006800e356834a001803e3c39c8e6c380221b18c4615d8d91008c2f60118595006e196001400f00086720c380020038022007800600f82f60119c72368801a151863a3c382b62519cf26f140230568056363a02a5b983d60738031007c0521b2400f096800600f86dd001c00600882f6014801e011800e37e8de6000a08e1858da23568e6274d813a7e6802600c8bf20068d7e00a802e00e806a254869225282961fc81d619d824d00ec02e008801e00186ce1268022007802e00186ce12998f900bc0220098d7e00780060118dfa)) (q (packedGroup 4 0x3800a171938a47d8df23568a7e72e8d9a057805e005925a78793aa1bb839e2579775003c002003864600c803e0068026434890637c99fd009c002003864600f801a171938a05481e229c803200a80264e7879e00d927a1a29b3245780423c1802e3908ec21f48c0e01181868618832005872a27988fa4f59735011c68a1719d5213a8cd610b817a39c8c5100bc002003864600f801a171938a00d927a1a29b324578152416802d010c15238f8ef24169cb22b08f1e005818602f86ea27988fa5959d9900dcfd287e4027000801a00f900e391401b000803e00c802a003864600993c24c18036434801a4e28a72054864a4b887ba4e780466ca8042795a04249e8f021a29b320768e4a4579ade4c88015011c0021918a721ee939e304815238f8ef23de87ce32b86ea2eb82160058f163968b89010c00234d879a28386466ca9b867958dae49e864e2f2401b000803e003864600d90d2009930600c802a4f0814e010939e30f801a77d88e249e80161a29b321cb915e4168e3e3c19b8620b8a0e077404300086464f08ba6850927a061833619b8a19006c002003864600f802619292e200d90d205393062a7803200a93c230f9df6576977e49e868a6cc88f6) (packedGroup 3 0x2998abe4ee8f4a0618ec2344885a2e09389008c32e3248399007c002003800a47d868a49e868e4f0801a0059306007938a0cb8c3a83586a9007c002003800a47d868a49e83361a393c2005930629c9d9e0cb89ba3bc8c9228387c9006c002003800a47d939e0059306302801a4f0801e4e28a7221a879e1f28ec23d28d160e493b5007c002003800a47d801a00893c1006c002003800a00690d2007927a4e780164c18dee47d401b00080164c184f60034017000800e002801a27d927a4ed9cc200093c247d8c0a0e6958a0cb885e27089ce30e8b8a005803a0a89389006c002))) (q (packedGroup 2 0x87986a9001c002008801e006800e00280164c191f60cd80124f0866e767832e26e8ef230e8c923238c8645580264e2800622f88ba2f69a39009ca0e27f87c9004c0020048023000801a003800a005930647d89f64ed927a0b380224f08c7284689ae009885e0ae4027000a11a26b8c72) (packedGroup 1 0x826e000800e00280120019279004c002008800e0059306))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem branch1check1 : (runProg 6 (evenMask 217) (branch1after0,get4 branch1after0 0) branch1part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h16 h27 h30 h60 h64 h78 h84 h87 h88 h91 h124 h126
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xaa:=zu 17 1 [19,25,1] (by decide)
  have Xab:=zu 3 1 [1,19,35] (by decide)
  have Xac:=zu 7 0 [5,3,39] (by decide)
  have Xad:=zl 11 0 [10,15,3,27,43] (by decide)
  have Xae:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Xaf:=zu 19 1 [27,3,51] (by decide)
  have Xag:=zl 4 1 [5,6,12,20,36] (by decide)
  have Xah:=zl 7 1 [6,5,3,15,23] (by decide)
  have Xak:=zl 5 1 [7,1,13,21,37] (by decide)
  have Xal:=zu 9 0 [11,25,41] (by decide)
  have Xam:=zl 14 0 [15,10,6,30,46] (by decide)
  have Xan:=zu 3 0 [2,7,11] (by decide)
  have Xao:=zu 22 1 [20,30,6] (by decide)
  have Xap:=zu 6 1 [4,14,22] (by decide)
  have Xaq:=zs 10 (by decide)
  have Xar:=zu 15 1 [11,31,47] (by decide)
  have Xat:=zl 18 0 [19,16,22,2,50] (by decide)
  have Xau:=zu 3 1 [11,19,35] (by decide)
  have Xav:=zl 7 0 [6,5,15,23,39] (by decide)
  have Xax:=zl 19 1 [18,17,27,3,51] (by decide)
  have Xay:=zu 5 0 [7,13,37] (by decide)
  have Xaz:=zl 7 1 [5,3,15,23,39] (by decide)
  have XaC:=zu 9 1 [8,11,25] (by decide)
  have XaD:=zl 14 1 [15,12,10,30,46] (by decide)
  have XaE:=zu 6 1 [2,14,38] (by decide)
  have XaG:=zl 15 1 [14,13,11,31,47] (by decide)
  have XaI:=zu 18 1 [22,2,50] (by decide)
  have XaK:=zu 7 1 [6,5,15] (by decide)
  have XaL:=zl 11 1 [10,9,15,27,43] (by decide)
  have XaN:=zu 20 1 [22,28,52] (by decide)
  have XaQ:=zu 6 1 [7,4,22] (by decide)
  have XaR:=zu 9 1 [11,1,41] (by decide)
  have XaS:=zu 15 1 [14,11,7] (by decide)
  have XaT:=zu 3 1 [2,7,19] (by decide)
  have XaU:=zs 7 (by decide)
  have XaY:=zu 19 1 [18,27,51] (by decide)
  have XaZ:=zu 7 1 [5,3,15] (by decide)
  have Xba:=zs 12 (by decide)
  have Xbc:=zl 5 1 [4,7,1,13,37] (by decide)
  have Xbd:=zl 8 1 [9,10,12,24,40] (by decide)
  have Xbe:=zs 14 (by decide)
  have Xbf:=zl 9 1 [8,11,13,1,41] (by decide)
  have Xbg:=zu 15 1 [14,7,47] (by decide)
  have Xbh:=zu 3 1 [2,19,35] (by decide)
  have Xbi:=zu 7 0 [6,3,23] (by decide)
  have Xbj:=zl 11 0 [10,9,15,3,27] (by decide)
  have Xbl:=zu 17 1 [19,25,49] (by decide)
  have Xbm:=zu 3 1 [7,11,19] (by decide)
  have Xbn:=zl 11 0 [9,15,3,27,43] (by decide)
  have Xbo:=zs 1 (by decide)
  have Xbp:=zl 19 1 [18,17,23,27,3] (by decide)
  have Xbq:=zs 5 (by decide)
  have Xbr:=zl 7 1 [6,5,3,23,39] (by decide)
  have Xbu:=zs 6 (by decide)
  have Xbv:=zu 9 0 [13,25,41] (by decide)
  have Xbw:=zu 3 0 [1,7,11] (by decide)
  have Xbx:=zu 22 1 [20,30,54] (by decide)
  have Xby:=zu 6 1 [4,14,38] (by decide)
  have XbA:=zu 15 1 [7,31,47] (by decide)
  have XbC:=zu 18 1 [19,22,2] (by decide)
  have XbD:=zl 3 1 [2,1,7,11,35] (by decide)
  have XbE:=zl 7 0 [6,3,15,23,39] (by decide)
  have XbF:=zl 19 1 [18,23,27,3,51] (by decide)
  have XbH:=zu 9 1 [8,11,41] (by decide)
  have XbI:=zl 14 1 [15,12,6,30,46] (by decide)
  have XbJ:=zl 3 0 [2,1,7,19,35] (by decide)
  have XbK:=zu 6 1 [2,22,38] (by decide)
  have XbM:=zl 15 1 [14,13,7,31,47] (by decide)
  have XbO:=zu 19 1 [18,17,27] (by decide)
  have XbQ:=zl 11 1 [10,9,3,27,43] (by decide)
  have XbS:=zu 5 1 [4,7,37] (by decide)
  have XbU:=zl 12 1 [13,14,8,4,28] (by decide)
  have XbV:=zu 9 1 [11,25,41] (by decide)
  have XbW:=zu 15 1 [14,11,31] (by decide)
  have XbX:=zu 3 1 [2,7,35] (by decide)
  have XbY:=zu 7 0 [6,5,3] (by decide)
  have XbZ:=zl 10 1 [11,8,14,2,26] (by decide)
  have Xcc:=zu 19 1 [17,27,3] (by decide)
  have Xcg:=zs 9 (by decide)
  have Xch:=zl 14 0 [15,12,10,6,46] (by decide)
  have Xci:=zu 22 1 [20,18,30] (by decide)
  have Xcj:=zu 6 1 [7,14,22] (by decide)
  have Xck:=zl 9 1 [8,11,13,25,41] (by decide)
  have Xcl:=zu 15 1 [14,31,47] (by decide)
  have Xcm:=zu 3 1 [1,7,11] (by decide)
  have Xcn:=zu 7 0 [6,3,39] (by decide)
  have Xco:=zl 11 0 [10,9,15,3,43] (by decide)
  have Xcq:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Xcr:=zl 17 1 [16,21,25,1,49] (by decide)
  have Xcs:=zu 3 1 [7,11,35] (by decide)
  have Xct:=zu 7 0 [3,23,39] (by decide)
  have Xcv:=zl 19 1 [18,17,23,27,51] (by decide)
  have Xcw:=zl 7 1 [6,5,15,23,39] (by decide)
  have Xcy:=zl 1 1 [3,5,9,17,33] (by decide)
  have Xcz:=zu 6 0 [7,14,38] (by decide)
  have XcA:=zl 9 0 [8,13,1,25,41] (by decide)
  have XcB:=zu 3 0 [7,11,35] (by decide)
  have XcC:=zu 22 1 [20,6,54] (by decide)
  have XcD:=zu 6 1 [4,22,38] (by decide)
  have XcE:=zu 10 0 [11,26,42] (by decide)
  have XcF:=zl 15 1 [14,13,11,7,31] (by decide)
  have XcH:=zu 18 1 [19,22,50] (by decide)
  have XcJ:=zl 7 0 [5,3,15,23,39] (by decide)
  have XcK:=zl 11 1 [10,9,15,3,27] (by decide)
  have XcL:=zl 19 1 [17,23,27,3,51] (by decide)
  have XcO:=zu 9 1 [8,25,41] (by decide)
  have XcP:=zl 14 1 [15,10,6,30,46] (by decide)
  have XcQ:=zl 3 0 [2,1,11,19,35] (by decide)
  have XcR:=zu 6 1 [14,22,38] (by decide)
  have XcU:=zu 19 1 [18,17,3] (by decide)
  have XcW:=zu 7 1 [6,3,15] (by decide)
  have XcX:=zl 11 1 [10,15,3,27,43] (by decide)
  have XcZ:=zl 20 1 [21,16,28,4,52] (by decide)
  have Xda:=zu 5 1 [7,1,37] (by decide)
  have Xdb:=zu 13 0 [9,5,29] (by decide)
  have Xdc:=zu 6 1 [7,2,14] (by decide)
  have Xdd:=zu 9 1 [1,25,41] (by decide)
  have Xde:=zu 15 1 [14,11,47] (by decide)
  have Xdf:=zu 3 1 [2,11,19] (by decide)
  have Xdg:=zu 7 0 [6,5,23] (by decide)
  have Xdh:=zs 11 (by decide)
  have Xdk:=zu 19 1 [17,27,51] (by decide)
  have Xdm:=zu 7 1 [5,15,39] (by decide)
  have Xdp:=zl 5 1 [4,7,13,21,37] (by decide)
  have Xdq:=zu 9 0 [11,13,25] (by decide)
  have Xdr:=zl 14 0 [15,12,10,30,46] (by decide)
  have Xds:=zl 2 1 [3,6,10,18,34] (by decide)
  have Xdt:=zu 22 1 [20,18,6] (by decide)
  have Xdu:=zu 6 1 [7,14,38] (by decide)
  have Xdv:=zl 9 1 [8,13,1,25,41] (by decide)
  have Xdw:=zu 15 1 [11,7,31] (by decide)
  have Xdx:=zu 3 1 [1,7,19] (by decide)
  have Xdy:=zu 7 0 [6,23,39] (by decide)
  have Xdz:=zl 11 0 [10,9,15,27,43] (by decide)
  have XdC:=zs 18 (by decide)
  have XdD:=zu 3 1 [7,19,35] (by decide)
  have XdE:=zu 11 1 [9,15,27] (by decide)
  have XdG:=zl 19 1 [18,17,23,3,51] (by decide)
  have XdH:=zl 7 1 [6,3,15,23,39] (by decide)
  have XdK:=zl 14 1 [15,12,10,6,46] (by decide)
  have XdL:=zl 3 0 [2,1,7,11,19] (by decide)
  have XdM:=zu 22 1 [18,30,6] (by decide)
  have XdN:=zu 6 1 [2,14,22] (by decide)
  have XdO:=zu 10 0 [14,26,42] (by decide)
  have XdP:=zl 15 1 [14,13,11,7,47] (by decide)
  have XdR:=zu 7 1 [6,5,3] (by decide)
  have XdS:=zl 11 1 [10,9,15,3,43] (by decide)
  have XdU:=zu 20 1 [22,28,4] (by decide)
  have XdX:=zu 6 1 [7,4,14] (by decide)
  have XdY:=zu 9 1 [11,1,25] (by decide)
  have XdZ:=zl 14 1 [12,10,6,30,46] (by decide)
  have Xea:=zu 3 1 [2,7,11] (by decide)
  have Xeb:=zl 6 1 [7,4,2,14,38] (by decide)
  have Xed:=zl 15 1 [13,11,7,31,47] (by decide)
  have Xef:=zu 19 1 [18,17,51] (by decide)
  have Xeg:=zu 7 1 [6,15,39] (by decide)
  have Xeh:=zl 11 1 [9,15,3,27,43] (by decide)
  have Xej:=zl 5 1 [4,7,1,13,21] (by decide)
  have Xel:=zl 13 0 [12,15,9,5,45] (by decide)
  have Xem:=zu 6 1 [7,2,22] (by decide)
  have Xen:=zl 9 1 [8,11,13,1,25] (by decide)
  have Xeo:=zu 15 1 [14,7,31] (by decide)
  have Xep:=zu 7 0 [6,5,39] (by decide)
  have Xeq:=zu 11 0 [9,3,27] (by decide)
  have Xet:=zu 19 1 [17,3,51] (by decide)
  have Xev:=zu 7 1 [3,15,39] (by decide)
  have Xey:=zl 5 1 [4,1,13,21,37] (by decide)
  have Xez:=zu 9 0 [11,13,41] (by decide)
  have XeA:=zl 14 0 [15,12,6,30,46] (by decide)
  have XeB:=zs 3 (by decide)
  have XeC:=zu 22 1 [20,18,54] (by decide)
  have XeD:=zu 6 1 [7,22,38] (by decide)
  have XeE:=zl 9 1 [11,13,1,25,41] (by decide)
  have XeF:=zu 15 1 [11,7,47] (by decide)
  have XeG:=zu 3 1 [1,11,19] (by decide)
  have XeH:=zu 7 0 [5,3,23] (by decide)
  have XeI:=zl 11 0 [10,9,3,27,43] (by decide)
  have XeJ:=zs 24 (by decide)
  have XeK:=zu 39 1 [35,55,7] (by decide)
  have XeM:=zu 25 0 [24,29,9] (by decide)
  have XeP:=zu 39 0 [38,47,7] (by decide)
  have XeR:=zu 30 1 [31,22,62] (by decide)
  have XeS:=zl 35 1 [34,33,39,43,51] (by decide)
  have XeT:=zu 39 1 [38,37,55] (by decide)
  have XeU:=zs 27 (by decide)
  have XeW:=zl 31 1 [30,29,27,23,15] (by decide)
  have XeX:=zc 5 (by decide)
  have XeY:=zl 37 1 [36,39,33,45,53] (by decide)
  have XeZ:=zu 24 1 [25,28,56] (by decide)
  have Xfa:=zl 39 1 [38,35,47,55,7] (by decide)
  have Xfc:=zl 38 1 [39,36,46,54,6] (by decide)
  have Xfd:=zu 25 0 [27,29,9] (by decide)
  have Xfe:=zl 41 1 [40,43,45,57,9] (by decide)
  have Xff:=zu 30 0 [31,28,26] (by decide)
  have Xfh:=zu 39 0 [37,35,7] (by decide)
  have Xfj:=zu 30 1 [28,14,62] (by decide)
  have Xfk:=zl 35 1 [34,39,43,51,3] (by decide)
  have Xfl:=zu 22 1 [18,30,54] (by decide)
  have Xfm:=zu 39 1 [38,35,7] (by decide)
  have Xfn:=zu 27 0 [25,31,11] (by decide)
  have Xfp:=zl 31 1 [29,27,23,15,63] (by decide)
  have Xfq:=zl 37 0 [36,39,45,53,5] (by decide)
  have Xfr:=zl 37 1 [39,33,45,53,5] (by decide)
  have Xfs:=zl 24 1 [25,26,16,8,56] (by decide)
  have Xfu:=zl 28 1 [29,30,20,12,60] (by decide)
  have Xfv:=zl 33 1 [32,35,41,49,1] (by decide)
  have Xfw:=zu 39 0 [38,37,35] (by decide)
  have Xfx:=zu 25 0 [29,17,57] (by decide)
  have Xfz:=zu 30 0 [28,26,14] (by decide)
  have XfB:=zu 35 0 [33,51,3] (by decide)
  have XfC:=zu 39 0 [35,47,55] (by decide)
  have XfD:=zl 25 1 [24,29,17,9,57] (by decide)
  have XfE:=zu 31 0 [30,29,27] (by decide)
  have XfG:=zl 22 1 [23,20,18,6,54] (by decide)
  have XfH:=zu 39 1 [37,35,47] (by decide)
  have XfI:=zu 27 1 [25,19,11] (by decide)
  have XfL:=zl 38 0 [39,36,34,46,6] (by decide)
  have XfM:=zu 25 0 [24,27,29] (by decide)
  have XfN:=zu 29 0 [28,31,13] (by decide)
  have XfP:=zu 39 0 [38,35,47] (by decide)
  have XfQ:=zu 25 1 [24,27,9] (by decide)
  have XfS:=zu 30 1 [31,28,22] (by decide)
  have XfU:=zu 35 1 [33,39,51] (by decide)
  have XfW:=zu 31 1 [30,27,15] (by decide)
  have XfX:=zl 36 1 [37,38,32,52,4] (by decide)
  have XfY:=zu 39 1 [37,47,7] (by decide)
  have XfZ:=zl 33 0 [32,35,37,49,1] (by decide)
  have Xga:=zu 37 1 [39,33,53] (by decide)
  have Xgb:=zu 24 0 [25,26,28] (by decide)
  have Xgc:=zu 39 1 [47,55,7] (by decide)
  have Xgd:=zu 28 1 [30,20,12] (by decide)
  have Xgf:=zu 33 1 [35,37,1] (by decide)
  have Xgg:=zu 38 1 [36,34,6] (by decide)
  have Xgh:=zu 25 0 [24,29,57] (by decide)
  have Xgi:=zu 41 1 [33,57,9] (by decide)
  have Xgk:=zu 39 0 [38,55,7] (by decide)
  have Xgl:=zu 25 1 [27,17,9] (by decide)
  have Xgn:=zu 30 1 [31,14,62] (by decide)
  have Xgo:=zl 35 1 [34,33,39,43,3] (by decide)
  have Xgp:=zu 39 1 [38,37,7] (by decide)
  have Xgq:=zu 27 0 [26,25,31] (by decide)
  have Xgs:=zl 31 1 [30,29,27,23,63] (by decide)
  have Xgt:=zl 37 0 [36,39,33,45,53] (by decide)
  have Xgu:=zl 37 1 [36,39,33,45,5] (by decide)
  have Xgv:=zu 24 1 [25,8,56] (by decide)
  have Xgw:=zl 39 1 [37,35,47,55,7] (by decide)
  have Xgx:=zl 28 1 [29,30,24,20,12] (by decide)
  have Xgz:=zu 33 1 [37,41,1] (by decide)
  have XgA:=zl 38 1 [39,34,46,54,6] (by decide)
  have XgB:=zu 25 0 [27,29,57] (by decide)
  have XgC:=zu 30 0 [31,26,14] (by decide)
  have XgD:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have XgE:=zu 35 0 [34,33,3] (by decide)
  have XgF:=zu 39 0 [37,47,55] (by decide)
  have XgG:=zl 25 1 [24,27,29,17,9] (by decide)
  have XgI:=zu 30 1 [22,14,62] (by decide)
  have XgJ:=zl 35 1 [33,39,43,51,3] (by decide)
  have XgK:=zu 22 1 [30,6,54] (by decide)
  have XgL:=zu 39 1 [38,47,55] (by decide)
  have XgO:=zc 11 (by decide)
  have XgP:=zl 37 0 [39,33,45,53,5] (by decide)
  have XgQ:=zu 38 0 [39,54,6] (by decide)
  have XgS:=zl 28 1 [29,24,20,12,60] (by decide)
  have XgU:=zl 33 1 [32,37,41,49,1] (by decide)
  have XgV:=zu 39 0 [38,37,47] (by decide)
  have XgW:=zu 25 0 [29,9,57] (by decide)
  have XgY:=zu 30 0 [28,26,62] (by decide)
  have Xha:=zl 35 0 [34,33,39,43,51] (by decide)
  have Xhb:=zu 39 0 [35,47,7] (by decide)
  have Xhc:=zl 25 1 [27,29,17,9,57] (by decide)
  have Xhd:=zu 31 0 [30,29,23] (by decide)
  have Xhf:=zl 22 1 [23,20,30,6,54] (by decide)
  have Xhg:=zu 39 1 [37,35,55] (by decide)
  have Xhh:=zu 27 1 [31,19,11] (by decide)
  have Xhk:=zu 37 1 [36,33,53] (by decide)
  have Xhl:=zl 38 0 [39,36,46,54,6] (by decide)
  have Xhm:=zl 41 0 [40,43,45,33,57] (by decide)
  have Xhp:=zu 39 0 [38,35,55] (by decide)
  have Xhq:=zu 25 1 [24,27,57] (by decide)
  have Xhs:=zu 30 1 [31,28,14] (by decide)
  have Xhv:=zu 31 1 [30,27,63] (by decide)
  have Xhw:=zs 37 (by decide)
  have Xhx:=zu 39 1 [37,55,7] (by decide)
  have Xhz:=zu 37 1 [33,53,5] (by decide)
  have XhA:=zl 24 0 [25,28,16,8,56] (by decide)
  have XhB:=zl 39 1 [38,37,35,47,55] (by decide)
  have XhC:=zu 28 1 [30,20,60] (by decide)
  have XhD:=zu 33 1 [35,41,49] (by decide)
  have XhE:=zl 38 1 [39,36,34,46,54] (by decide)
  have XhF:=zl 41 1 [40,43,45,33,57] (by decide)
  have XhH:=zu 39 0 [37,35,47] (by decide)
  have XhI:=zu 25 1 [27,17,57] (by decide)
  have XhK:=zu 30 1 [28,22,14] (by decide)
  have XhL:=zl 35 1 [34,33,39,51,3] (by decide)
  have XhM:=zu 39 1 [38,35,47] (by decide)
  have XhN:=zu 27 0 [26,25,11] (by decide)
  have XhP:=zl 31 1 [30,29,23,15,63] (by decide)
  have XhQ:=zl 37 0 [36,39,33,45,5] (by decide)
  have XhR:=zl 37 1 [36,39,45,53,5] (by decide)
  have XhT:=zl 28 1 [29,30,24,20,60] (by decide)
  have XhU:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have XhV:=zl 33 1 [32,35,37,41,49] (by decide)
  have XhW:=zl 38 1 [36,34,46,54,6] (by decide)
  have XhX:=zl 41 1 [40,45,33,57,9] (by decide)
  have XhY:=zu 30 0 [31,26,62] (by decide)
  have XhZ:=zs 45 (by decide)
  have Xia:=zu 39 0 [37,47,7] (by decide)
  have Xib:=zl 25 1 [24,27,29,17,57] (by decide)
  have Xid:=zl 30 1 [31,28,26,14,62] (by decide)
  have Xie:=zs 36 (by decide)
  have Xif:=zl 22 1 [23,20,18,30,6] (by decide)
  have Xig:=zu 39 1 [38,47,7] (by decide)
  have Xih:=zu 27 1 [25,31,19] (by decide)
  have Xik:=zl 24 1 [26,28,16,8,56] (by decide)
  have Xim:=zl 28 1 [30,24,20,12,60] (by decide)
  have Xio:=zs 34 (by decide)
  have Xip:=zu 39 0 [38,37,55] (by decide)
  have Xir:=zu 30 0 [28,14,62] (by decide)
  have Xit:=zu 39 0 [35,55,7] (by decide)
  have Xiv:=zu 31 0 [29,27,23] (by decide)
  have Xix:=zl 22 1 [23,18,30,6,54] (by decide)
  have Xiy:=zu 39 1 [37,35,7] (by decide)
  have Xiz:=zl 27 1 [26,25,31,11,59] (by decide)
  have XiB:=zs 33 (by decide)
  have XiC:=zl 38 0 [39,34,46,54,6] (by decide)
  have XiD:=zl 41 0 [40,43,45,33,9] (by decide)
  have XiE:=zu 29 0 [28,25,13] (by decide)
  have XiH:=zu 39 0 [38,35,7] (by decide)
  have XiI:=zu 25 1 [24,17,9] (by decide)
  have XiK:=zu 30 1 [31,28,62] (by decide)
  have XiM:=zu 39 1 [38,37,35] (by decide)
  have XiN:=zl 26 0 [27,24,30,10,58] (by decide)
  have XiO:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have XiP:=zu 31 1 [30,15,63] (by decide)
  have XiQ:=zu 23 0 [31,7,55] (by decide)
  have XiR:=zu 39 1 [35,47,55] (by decide)
  have XiS:=zu 28 1 [30,24,20] (by decide)
  have XiU:=zu 24 1 [25,28,8] (by decide)
  have XiV:=zl 39 1 [38,37,47,55,7] (by decide)
  have XiX:=zu 33 1 [35,41,1] (by decide)
  have XiY:=zl 38 1 [39,36,34,46,6] (by decide)
  have XiZ:=zu 25 0 [27,29,17] (by decide)
  have Xja:=zl 41 1 [40,43,45,33,9] (by decide)
  have Xjb:=zs 30 (by decide)
  have Xjd:=zs 35 (by decide)
  have Xje:=zu 39 0 [37,35,55] (by decide)
  have Xjf:=zu 25 1 [27,9,57] (by decide)
  have Xjh:=zu 30 1 [28,22,62] (by decide)
  have Xji:=zl 35 1 [34,33,43,51,3] (by decide)
  have Xjj:=zu 39 1 [38,35,55] (by decide)
  have Xjk:=zu 27 0 [26,31,11] (by decide)
  have Xjm:=zl 31 1 [30,27,23,15,63] (by decide)
  have Xjn:=zl 37 0 [36,39,33,53,5] (by decide)
  have Xjo:=zl 37 1 [36,33,45,53,5] (by decide)
  have Xjp:=zl 24 1 [25,26,28,16,56] (by decide)
  have Xjr:=zl 28 1 [29,30,24,12,60] (by decide)
  have Xjs:=zl 33 1 [32,35,37,49,1] (by decide)
  have Xjt:=zs 39 (by decide)
  have Xju:=zu 25 0 [29,17,9] (by decide)
  have Xjw:=zu 30 0 [31,14,62] (by decide)
  have Xjy:=zu 39 0 [37,55,7] (by decide)
  have Xjz:=zl 25 1 [24,27,29,9,57] (by decide)
  have XjB:=zs 31 (by decide)
  have XjD:=zl 22 1 [23,20,18,30,54] (by decide)
  have XjE:=zu 39 1 [38,55,7] (by decide)
  have XjF:=zu 27 1 [25,31,11] (by decide)
  have XjI:=zl 38 0 [39,36,34,46,54] (by decide)
  have XjJ:=zs 25 (by decide)
  have XjK:=zs 41 (by decide)
  have XjN:=zu 39 0 [38,37,7] (by decide)
  have XjO:=zu 25 1 [24,27,17] (by decide)
  have XjQ:=zu 30 0 [26,14,62] (by decide)
  have XjS:=zu 39 0 [47,55,7] (by decide)
  have XjU:=zl 31 0 [30,27,23,15,63] (by decide)
  have XjW:=zu 39 1 [37,47,55] (by decide)
  have XjX:=zs 28 (by decide)
  have XjZ:=zu 33 0 [35,37,41] (by decide)
  have Xka:=zl 38 0 [36,34,46,54,6] (by decide)
  have Xkb:=zu 25 0 [24,29,17] (by decide)
  have Xkc:=zl 41 0 [40,43,45,57,9] (by decide)
  have Xkf:=zu 39 0 [38,47,55] (by decide)
  have Xkg:=zu 25 1 [24,17,57] (by decide)
  have Xkh:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Xki:=zu 30 1 [31,22,14] (by decide)
  have Xkk:=zu 39 1 [38,37,47] (by decide)
  have Xkl:=zl 26 0 [24,30,18,10,58] (by decide)
  have Xkm:=zs 43 (by decide)
  have Xkn:=zu 31 1 [27,15,63] (by decide)
  have Xko:=zu 37 0 [39,33,5] (by decide)
  have Xkp:=zu 39 1 [35,47,7] (by decide)
  have Xkq:=zu 28 1 [30,24,12] (by decide)
  have Xks:=zu 33 1 [35,37,41] (by decide)
  have Xku:=zu 37 1 [39,53,5] (by decide)
  have Xkv:=zu 28 1 [30,24,60] (by decide)
  have Xkw:=zu 33 1 [35,37,49] (by decide)
  have Xkx:=zu 38 1 [36,34,54] (by decide)
  have Xky:=zu 41 1 [43,33,9] (by decide)
  have Xkz:=zu 29 0 [31,25,21] (by decide)
  have XkA:=zc 4 (by decide)
  have XkB:=zu 21 0 [20,17,53] (by decide)
  have XkC:=zu 25 1 [24,9,57] (by decide)
  have XkD:=zu 37 0 [39,53,5] (by decide)
  have XkE:=zu 28 1 [24,20,60] (by decide)
  have XkF:=zu 11 1 [9,15,43] (by decide)
  have XkG:=zu 33 1 [37,41,49] (by decide)
  have XkH:=zu 35 0 [34,33,51] (by decide)
  have XkI:=zu 21 0 [23,17,5] (by decide)
  have XkJ:=zl 6 0 [7,4,14,22,38] (by decide)
  have XkK:=zu 25 1 [17,9,57] (by decide)
  have XkL:=zl 3 0 [2,1,7,11,35] (by decide)
  have XkN:=zl 5 0 [4,7,1,13,37] (by decide)
  have XkP:=zu 21 0 [23,5,53] (by decide)
  have XkR:=zc 0 (by decide)
  have XkS:=zu 37 1 [36,39,5] (by decide)
  have XkU:=zu 41 0 [33,57,9] (by decide)
  have XkV:=zl 34 0 [35,32,38,50,2] (by decide)
  have XkW:=zu 21 0 [20,23,29] (by decide)
  have XkY:=zu 21 0 [29,5,53] (by decide)
  have XkZ:=zl 39 0 [38,37,35,55,7] (by decide)
  have Xla:=zu 6 1 [7,2,38] (by decide)
  have Xlb:=zu 26 0 [27,30,18] (by decide)
  have Xlc:=zu 23 0 [21,31,55] (by decide)
  have Xld:=zu 28 0 [29,30,24] (by decide)
  have Xle:=zl 43 1 [41,47,35,59,11] (by decide)
  have Xlg:=zu 37 1 [33,45,53] (by decide)
  have Xlh:=zu 7 0 [5,23,39] (by decide)
  have Xli:=zu 29 0 [31,21,13] (by decide)
  have Xlk:=zu 21 0 [20,29,5] (by decide)
  have Xll:=zu 14 1 [15,12,6] (by decide)
  have Xlm:=zu 11 1 [15,3,27] (by decide)
  have Xlo:=zu 5 0 [7,21,37] (by decide)
  have Xlp:=zl 41 1 [40,43,33,57,9] (by decide)
  have Xlq:=zs 8 (by decide)
  have Xls:=zu 21 0 [23,17,53] (by decide)
  have Xlt:=zl 6 0 [7,2,14,22,38] (by decide)
  have Xlu:=zl 27 0 [25,31,19,11,59] (by decide)
  have Xlv:=zl 24 1 [25,28,16,8,56] (by decide)
  have Xlw:=zu 7 1 [6,5,39] (by decide)
  have Xlx:=zu 20 1 [22,4,52] (by decide)
  have Xlz:=zu 21 0 [17,29,5] (by decide)
  have XlA:=zu 6 1 [7,4,38] (by decide)
  have XlC:=zc 1 (by decide)
  have XlD:=zu 25 0 [24,27,9] (by decide)
  have XlE:=zu 7 1 [5,3,39] (by decide)
  have XlF:=zu 29 0 [28,25,21] (by decide)
  have XlG:=zu 21 0 [20,23,5] (by decide)
  have XlH:=zl 5 1 [4,7,1,21,37] (by decide)
  have XlI:=zu 35 1 [33,39,3] (by decide)
  have XlK:=zl 39 0 [38,37,47,55,7] (by decide)
  have XlL:=zu 26 0 [24,30,18] (by decide)
  have XlM:=zu 23 0 [21,7,55] (by decide)
  have XlN:=zu 28 0 [29,24,20] (by decide)
  have XlO:=zl 33 0 [32,35,41,49,1] (by decide)
  have XlP:=zu 37 1 [39,33,5] (by decide)
  have XlR:=zu 11 1 [9,15,3] (by decide)
  have XlS:=zu 5 0 [4,7,37] (by decide)
  have XlT:=zu 25 0 [24,9,57] (by decide)
  have XlU:=zu 29 0 [25,21,13] (by decide)
  have XlV:=zl 34 1 [35,32,38,50,2] (by decide)
  have XlW:=zu 21 0 [20,29,53] (by decide)
  have XlX:=zu 14 1 [15,12,30] (by decide)
  have XlY:=zl 24 1 [25,26,28,16,8] (by decide)
  have Xma:=zu 5 0 [1,21,37] (by decide)
  have Xmb:=zu 25 0 [27,9,57] (by decide)
  have Xmd:=zu 35 0 [33,39,51] (by decide)
  have Xme:=zu 21 0 [23,29,5] (by decide)
  have Xmf:=zl 6 0 [4,2,14,22,38] (by decide)
  have Xmg:=zl 15 1 [14,11,7,31,47] (by decide)
  have Xmh:=zu 37 1 [36,39,33] (by decide)
  have Xmi:=zu 38 0 [34,54,6] (by decide)
  have Xmj:=zu 25 0 [17,9,57] (by decide)
  have Xml:=zu 35 1 [34,39,51] (by decide)
  have Xmn:=zu 21 0 [17,29,53] (by decide)
  have Xmo:=zu 26 0 [27,24,30] (by decide)
  have Xmp:=zu 37 1 [36,33,5] (by decide)
  have Xmq:=zu 25 0 [24,27,57] (by decide)
  have Xmr:=zu 21 0 [20,23,53] (by decide)
  have Xms:=zu 35 1 [39,43,51] (by decide)
  have Xmt:=zu 37 0 [39,33,53] (by decide)
  have Xmu:=zl 33 0 [32,37,41,49,1] (by decide)
  have Xmv:=zu 37 1 [39,45,53] (by decide)
  have Xmw:=zu 37 1 [45,53,5] (by decide)
  have Xmx:=zl 7 0 [6,5,3,15,39] (by decide)
  have Xmy:=zu 28 1 [24,20,12] (by decide)
  have Xmz:=zu 5 0 [7,13,21] (by decide)
  have XmA:=zu 21 0 [23,17,29] (by decide)
  have XmB:=zl 6 0 [7,4,2,22,38] (by decide)
  have XmC:=zl 9 0 [11,13,1,25,41] (by decide)
  have XmD:=zu 18 1 [19,2,50] (by decide)
  have XmG:=zu 5 0 [13,21,37] (by decide)
  have XmH:=zu 35 0 [33,39,3] (by decide)
  have XmJ:=zu 21 0 [23,29,53] (by decide)
  have XmK:=zu 37 1 [36,39,53] (by decide)
  have XmM:=zu 29 0 [28,31,21] (by decide)
  have XmN:=zu 21 0 [20,23,17] (by decide)
  have XmO:=zu 35 1 [34,51,3] (by decide)
  have XmQ:=zu 21 0 [17,5,53] (by decide)
  have XmR:=zu 26 0 [27,24,18] (by decide)
  have XmS:=zu 3 1 [2,11,35] (by decide)
  have XmT:=zu 23 0 [21,31,7] (by decide)
  have XmU:=zu 37 1 [36,53,5] (by decide)
  have XmV:=zu 29 0 [28,21,13] (by decide)
  have XmW:=zu 21 0 [20,17,29] (by decide)
  have XmX:=zu 35 1 [43,51,3] (by decide)
  have XmY:=zl 23 0 [22,19,31,7,55] (by decide)
  have XmZ:=zl 17 0 [16,19,25,1,49] (by decide)
  have Xna:=zu 37 1 [39,45,5] (by decide)
  have Xnc:=zl 21 1 [20,23,17,29,5] (by decide)
  have Xne:=zl 20 0 [21,22,16,28,52] (by decide)
  have Xnf:=zu 20 1 [21,22,52] (by decide)
  have Xng:=zu 5 1 [4,7,21] (by decide)
  have Xnh:=zl 14 0 [12,10,6,30,46] (by decide)
  have Xni:=zl 17 0 [16,19,21,1,49] (by decide)
  have Xnj:=zu 21 1 [20,17,5] (by decide)
  have Xnk:=zl 21 1 [20,23,17,29,53] (by decide)
  have Xnl:=zl 20 0 [21,22,16,4,52] (by decide)
  have Xnm:=zu 5 0 [7,1,13] (by decide)
  have Xnn:=zu 6 0 [7,2,14] (by decide)
  have Xno:=zu 14 1 [12,10,30] (by decide)
  have Xnp:=zl 17 0 [16,21,25,1,49] (by decide)
  have Xnq:=zu 19 1 [18,3,51] (by decide)
  have Xnr:=zu 21 1 [20,17,53] (by decide)
  have Xns:=zu 5 1 [7,21,37] (by decide)
  have Xnt:=zl 21 1 [20,23,29,5,53] (by decide)
  have Xnu:=zu 3 1 [1,7,35] (by decide)
  have Xnv:=zu 20 1 [21,22,28] (by decide)
  have Xnw:=zu 9 0 [8,11,13] (by decide)
  have Xnx:=zl 17 0 [16,19,21,25,1] (by decide)
  have Xny:=zu 5 1 [4,21,37] (by decide)
  have Xnz:=zu 9 0 [13,1,41] (by decide)
  have XnA:=zu 17 1 [19,21,25] (by decide)
  have XnB:=zu 21 1 [20,5,53] (by decide)
  have XnC:=zu 5 1 [1,21,37] (by decide)
  have XnD:=zu 17 1 [21,25,1] (by decide)
  have XnF:=zl 21 1 [23,17,29,5,53] (by decide)
  have XnG:=zu 20 1 [21,22,4] (by decide)
  have XnH:=zl 5 0 [4,7,1,13,21] (by decide)
  have XnI:=zl 17 0 [16,19,21,25,49] (by decide)
  have XnJ:=zu 5 1 [7,1,21] (by decide)
  have XnK:=zu 11 1 [10,9,15] (by decide)
  have XnL:=zu 17 1 [19,21,1] (by decide)
  have XnN:=zu 21 1 [17,5,53] (by decide)
  have XnP:=zp false [9,17,57] [] 0 0 (by decide)
  have XnR:=zp false [17,23,39] [] 0 0 (by decide)
  have XnT:=zl 63 1 [62,59,55,47,31] (by decide)
  have XnU:=zp true [25,41,59] [] 0 0 (by decide)
  have XnW:=zb 37 5 (by decide)
  have XnX:=zp true [35,38] [32] 0 1 (by decide)
  have XnY:=zp true [11,28,47] [] 0 0 (by decide)
  have XnZ:=zl 58 1 [59,56,62,50,26] (by decide)
  have Xoa:=zp true [28,41,47] [] 0 0 (by decide)
  have Xoc:=zu 55 0 [54,53,39] (by decide)
  have Xod:=zp true [11,47,59] [] 0 0 (by decide)
  have Xoe:=zp true [14,35,59] [] 0 0 (by decide)
  have Xog:=zb 14 3 (by decide)
  have Xoh:=zp true [31,37,47] [] 0 0 (by decide)
  have Xoj:=zc 9 (by decide)
  have Xok:=zp true [7,31,37] [] 0 0 (by decide)
  have Xol:=zu 62 1 [63,58,54] (by decide)
  have Xom:=zp true [25,28,59] [] 0 0 (by decide)
  have Xon:=zl 47 0 [46,43,39,63,15] (by decide)
  have Xoo:=zp true [31,59,62] [] 0 0 (by decide)
  have Xop:=zu 51 1 [50,55,19] (by decide)
  have Xoq:=zb 62 5 (by decide)
  have Xor:=zp true [25,59] [16] 0 0 (by decide)
  have Xos:=zp true [41,47,62] [] 0 0 (by decide)
  have Xot:=zp true [11,14,41] [] 0 0 (by decide)
  have Xou:=zp false [3,15,23] [] 0 0 (by decide)
  have Xov:=zp true [25,55,59] [] 0 0 (by decide)
  have Xox:=zp true [37,59] [32] 0 1 (by decide)
  have Xoy:=zu 54 1 [55,50,38] (by decide)
  have XoA:=zp false [33,39,63] [] 0 0 (by decide)
  have XoB:=zb 47 3 (by decide)
  have XoC:=zp true [7,13,59] [] 0 0 (by decide)
  have XoD:=zu 55 0 [54,39,23] (by decide)
  have XoE:=zl 61 1 [60,63,57,53,29] (by decide)
  have XoF:=zp true [14,38,59] [] 0 0 (by decide)
  have XoH:=zb 18 0 (by decide)
  have XoI:=zp true [31,38,41] [] 0 0 (by decide)
  have XoK:=zb 57 3 (by decide)
  have XoL:=zp true [7,31,59] [] 0 0 (by decide)
  have XoM:=zp false [17,18,63] [] 0 0 (by decide)
  have XoN:=zl 62 1 [63,60,54,46,30] (by decide)
  have XoO:=zb 31 5 (by decide)
  have XoP:=zp false [6,23,63] [] 0 0 (by decide)
  have XoQ:=zu 51 1 [49,35,19] (by decide)
  have XoR:=zp true [11,59] [16] 1 0 (by decide)
  have XoS:=zp true [28,59] [32] 0 0 (by decide)
  have XoT:=zp true [47,55,59] [] 0 0 (by decide)
  have XoU:=zp false [9,23,63] [] 0 0 (by decide)
  have XoV:=zu 53 1 [52,61,37] (by decide)
  have XoW:=zp true [11,25,35] [] 0 0 (by decide)
  have XoX:=zp false [17,24,63] [] 0 0 (by decide)
  have XoY:=zu 57 1 [61,49,41] (by decide)
  have XoZ:=zp true [13,41,59] [] 0 0 (by decide)
  have Xpa:=zb 3 0 (by decide)
  have Xpb:=zp false [5,20,63] [] 0 0 (by decide)
  have Xpc:=zb 41 2 (by decide)
  have Xpd:=zp true [41,47] [32] 0 1 (by decide)
  have Xpe:=zu 54 1 [52,62,22] (by decide)
  have Xpg:=zb 11 4 (by decide)
  have Xph:=zp true [28,59,62] [] 0 0 (by decide)
  have Xpj:=zp true [7,14,59] [] 0 0 (by decide)
  have Xpk:=zp true [13,14,41] [] 0 0 (by decide)
  have Xpl:=zl 61 1 [63,57,53,45,29] (by decide)
  have Xpm:=zp true [14,41,62] [] 0 0 (by decide)
  have Xpp:=zl 55 1 [54,51,63,39,23] (by decide)
  have Xpq:=zp true [13,28,47] [] 0 0 (by decide)
  have Xpr:=zu 63 1 [62,61,47] (by decide)
  have Xps:=zp true [25,31,59] [] 0 0 (by decide)
  have Xpt:=zl 47 1 [46,45,43,63,15] (by decide)
  have Xpu:=zb 33 3 (by decide)
  have Xpv:=zp true [35,55,59] [] 0 0 (by decide)
  have Xpw:=zp true [13,28] [32] 0 1 (by decide)
  have Xpx:=zp true [31,59] [16] 1 0 (by decide)
  have Xpy:=zp false [9,27,57] [] 0 0 (by decide)
  have Xpz:=zu 53 1 [49,61,37] (by decide)
  have XpA:=zp true [11,25,59] [] 0 0 (by decide)
  have XpB:=zp false [17,30,63] [] 0 0 (by decide)
  have XpC:=zl 57 1 [56,59,49,41,25] (by decide)
  have XpD:=zp true [13,55,59] [] 0 0 (by decide)
  have XpE:=zb 42 2 (by decide)
  have XpF:=zp true [59,62] [32] 0 1 (by decide)
  have XpG:=zu 54 1 [62,38,22] (by decide)
  have XpH:=zp true [11,41,47] [] 0 0 (by decide)
  have XpI:=zu 61 1 [60,63,57] (by decide)
  have XpJ:=zp true [14,31,41] [] 0 0 (by decide)
  have XpK:=zb 13 5 (by decide)
  have XpL:=zp true [31,35,47] [] 0 0 (by decide)
  have XpM:=zp true [7,25,59] [] 0 0 (by decide)
  have XpN:=zp false [15,23,63] [] 0 0 (by decide)
  have XpO:=zu 55 1 [54,53,51] (by decide)
  have XpP:=zl 62 0 [63,60,54,46,30] (by decide)
  have XpQ:=zp true [14,59,62] [] 0 0 (by decide)
  have XpR:=zl 47 0 [46,45,43,39,63] (by decide)
  have XpS:=zb 26 2 (by decide)
  have XpT:=zp true [31,47,55] [] 0 0 (by decide)
  have XpU:=zc 6 (by decide)
  have XpV:=zp true [7,47,62] [] 0 0 (by decide)
  have XpW:=zp false [17,20,63] [] 0 0 (by decide)
  have XpY:=zp false [3,5,39] [] 0 0 (by decide)
  have XpZ:=zu 63 1 [61,55,47] (by decide)
  have Xqa:=zp true [25,37,59] [] 0 0 (by decide)
  have Xqc:=zb 37 0 (by decide)
  have Xqe:=zp true [13,59] [32] 0 1 (by decide)
  have Xqf:=zp true [14,59] [32] 0 1 (by decide)
  have Xqg:=zp true [38,59,62] [] 0 0 (by decide)
  have Xqh:=zp false [9,17,63] [] 0 0 (by decide)
  have Xqj:=zl 56 1 [57,58,60,40,24] (by decide)
  have Xqk:=zp true [13,35,59] [] 0 0 (by decide)
  have Xql:=zp true [25,41,62] [] 0 0 (by decide)
  have Xqn:=zb 38 0 (by decide)
  have Xqo:=zp true [35,41] [32] 0 1 (by decide)
  have Xqp:=zp true [11,28,59] [] 0 0 (by decide)
  have Xqq:=zs 60 (by decide)
  have Xqr:=zp true [14,25,41] [] 0 0 (by decide)
  have Xqs:=zp false [30,51,63] [] 0 0 (by decide)
  have Xqt:=zb 7 3 (by decide)
  have Xqu:=zp true [28,41,55] [] 0 0 (by decide)
  have Xqw:=zb 47 0 (by decide)
  have Xqx:=zu 55 0 [54,53,23] (by decide)
  have Xqy:=zp true [11,55,59] [] 0 0 (by decide)
  have Xqz:=zu 61 1 [63,53,45] (by decide)
  have XqB:=zb 14 4 (by decide)
  have XqC:=zp true [31,37,55] [] 0 0 (by decide)
  have XqE:=zb 55 4 (by decide)
  have XqF:=zp true [7,31,38] [] 0 0 (by decide)
  have XqG:=zp false [15,51,54] [] 0 0 (by decide)
  have XqH:=zu 62 1 [63,54,30] (by decide)
  have XqI:=zu 47 1 [45,39,15] (by decide)
  have XqJ:=zb 31 0 (by decide)
  have XqK:=zu 51 1 [50,35,19] (by decide)
  have XqL:=zp true [25,59] [16] 1 0 (by decide)
  have XqM:=zp true [41,55,59] [] 0 0 (by decide)
  have XqN:=zp true [11,14,59] [] 0 0 (by decide)
  have XqO:=zp false [17,23,63] [] 0 0 (by decide)
  have XqP:=zp true [13,38,59] [] 0 0 (by decide)
  have XqQ:=zp false [3,15,54] [] 0 0 (by decide)
  have XqR:=zp true [25,59,62] [] 0 0 (by decide)
  have XqT:=zp true [38,59] [32] 0 1 (by decide)
  have XqU:=zu 54 1 [55,50,22] (by decide)
  have XqV:=zp true [11,31,41] [] 0 0 (by decide)
  have XqX:=zp true [14,28,41] [] 0 0 (by decide)
  have XqY:=zb 11 0 (by decide)
  have XqZ:=zp true [28,47,59] [] 0 0 (by decide)
  have Xrb:=zb 47 4 (by decide)
  have Xrc:=zp true [7,13,62] [] 0 0 (by decide)
  have Xrd:=zp false [15,23,27] [] 0 0 (by decide)
  have Xre:=zp true [13,14,35] [] 0 0 (by decide)
  have Xrf:=zl 61 1 [60,63,57,45,29] (by decide)
  have Xrg:=zp true [14,41,47] [] 0 0 (by decide)
  have Xri:=zb 18 1 (by decide)
  have Xrj:=zp true [31,38,47] [] 0 0 (by decide)
  have Xrl:=zl 55 1 [54,53,51,63,23] (by decide)
  have Xrm:=zp false [23,30,53] [] 0 0 (by decide)
  have Xrn:=zl 62 1 [63,58,54,46,30] (by decide)
  have Xro:=zp true [25,31,41] [] 0 0 (by decide)
  have Xrp:=zu 47 1 [39,63,15] (by decide)
  have Xrq:=zp false [6,39,54] [] 0 0 (by decide)
  have Xrr:=zu 51 1 [55,35,19] (by decide)
  have Xrs:=zp true [11,59] [32] 0 1 (by decide)
  have Xrt:=zp true [28,59] [32] 0 1 (by decide)
  have Xru:=zp true [55,59,62] [] 0 0 (by decide)
  have Xrv:=zu 53 1 [55,49,61] (by decide)
  have Xrw:=zp true [11,25,37] [] 0 0 (by decide)
  have Xrx:=zu 57 1 [61,49,25] (by decide)
  have Xry:=zp true [13,41,62] [] 0 0 (by decide)
  have Xrz:=zp false [24,57,63] [] 0 0 (by decide)
  have XrA:=zb 3 4 (by decide)
  have XrC:=zb 41 3 (by decide)
  have XrD:=zp true [41,59] [32] 0 1 (by decide)
  have XrF:=zp true [14,31,35] [] 0 0 (by decide)
  have XrG:=zp false [5,6,15] [] 0 0 (by decide)
  have XrH:=zb 11 5 (by decide)
  have XrJ:=zl 55 0 [54,53,63,39,23] (by decide)
  have XrK:=zs 62 (by decide)
  have XrL:=zp true [14,47,59] [] 0 0 (by decide)
  have XrM:=zp false [5,15,23] [] 0 0 (by decide)
  have XrO:=zb 23 0 (by decide)
  have XrP:=zp true [31,41,55] [] 0 0 (by decide)
  have XrQ:=zp false [6,15,23] [] 0 0 (by decide)
  have XrS:=zp true [7,38,59] [] 0 0 (by decide)
  have XrT:=zl 55 1 [53,51,63,39,23] (by decide)
  have XrU:=zp true [13,28,59] [] 0 0 (by decide)
  have XrV:=zp false [3,5,15] [] 0 0 (by decide)
  have XrW:=zu 63 1 [62,61,31] (by decide)
  have XrX:=zl 47 1 [46,45,39,63,15] (by decide)
  have XrY:=zb 33 5 (by decide)
  have Xsa:=zp true [31,59] [32] 0 1 (by decide)
  have Xsb:=zl 53 1 [52,55,49,37,21] (by decide)
  have Xsc:=zp true [11,28,35] [] 0 0 (by decide)
  have Xsd:=zu 58 0 [62,42,26] (by decide)
  have Xse:=zp true [13,59,62] [] 0 0 (by decide)
  have Xsf:=zp false [30,39,51] [] 0 0 (by decide)
  have Xsg:=zp true [28,35,59] [] 0 0 (by decide)
  have Xsh:=zp false [5,23,39] [] 0 0 (by decide)
  have Xsi:=zb 42 4 (by decide)
  have Xsj:=zp true [7,11,59] [] 0 0 (by decide)
  have Xsk:=zl 54 1 [55,52,50,62,38] (by decide)
  have Xsl:=zp true [11,41,55] [] 0 0 (by decide)
  have Xsm:=zp false [5,6,63] [] 0 0 (by decide)
  have Xsn:=zb 14 0 (by decide)
  have Xso:=zp true [31,35,55] [] 0 0 (by decide)
  have Xsp:=zp true [13,25,31] [] 0 0 (by decide)
  have Xsq:=zl 62 0 [63,58,54,46,30] (by decide)
  have Xsr:=zl 47 0 [46,45,43,39,15] (by decide)
  have Xss:=zb 26 4 (by decide)
  have Xst:=zp true [31,47,59] [] 0 0 (by decide)
  have Xsu:=zp false [6,15,54] [] 0 0 (by decide)
  have Xsv:=zb 62 2 (by decide)
  have Xsw:=zp true [7,55,59] [] 0 0 (by decide)
  have Xsx:=zp false [17,23,27] [] 0 0 (by decide)
  have Xsz:=zp true [13,31,59] [] 0 0 (by decide)
  have XsA:=zp false [23,39,54] [] 0 0 (by decide)
  have XsB:=zu 63 1 [61,55,31] (by decide)
  have XsC:=zb 37 1 (by decide)
  have XsD:=zp true [37,59,62] [] 0 0 (by decide)
  have XsF:=zp true [13,62] [32] 0 1 (by decide)
  have XsG:=zp true [41,47,55] [] 0 0 (by decide)
  have XsH:=zl 52 1 [53,54,60,36,20] (by decide)
  have XsI:=zp true [11,13,59] [] 0 0 (by decide)
  have XsJ:=zs 57 (by decide)
  have XsK:=zp true [25,47,59] [] 0 0 (by decide)
  have XsL:=zb 38 3 (by decide)
  have XsM:=zp true [35,59] [32] 0 1 (by decide)
  have XsO:=zb 7 5 (by decide)
  have XsP:=zp true [28,41,59] [] 0 0 (by decide)
  have XsQ:=zp false [5,23,63] [] 0 0 (by decide)
  have XsS:=zb 47 1 (by decide)
  have XsT:=zp true [11,59,62] [] 0 0 (by decide)
  have XsU:=zu 61 1 [57,53,45] (by decide)
  have XsV:=zp true [14,37,59] [] 0 0 (by decide)
  have XsX:=zb 14 5 (by decide)
  have XsY:=zp true [31,37,59] [] 0 0 (by decide)
  have XsZ:=zb 57 0 (by decide)
  have Xta:=zp true [7,31,47] [] 0 0 (by decide)
  have Xtb:=zu 55 1 [53,51,39] (by decide)
  have Xtc:=zp false [23,27,63] [] 0 0 (by decide)
  have Xtd:=zl 62 1 [63,60,58,54,46] (by decide)
  have Xte:=zb 31 2 (by decide)
  have Xtf:=zu 51 1 [49,55,35] (by decide)
  have Xtg:=zp true [7,59] [32] 0 1 (by decide)
  have Xth:=zp true [25,59] [32] 0 1 (by decide)
  have Xti:=zp true [41,55,62] [] 0 0 (by decide)
  have Xtj:=zp false [9,23,39] [] 0 0 (by decide)
  have Xtk:=zu 53 1 [52,55,61] (by decide)
  have Xtl:=zp true [11,25,28] [] 0 0 (by decide)
  have Xtm:=zu 57 1 [56,61,41] (by decide)
  have Xto:=zb 41 0 (by decide)
  have Xtp:=zu 54 1 [55,62,22] (by decide)
  have Xtq:=zp false [18,23,63] [] 0 0 (by decide)
  have Xts:=zp true [14,28,47] [] 0 0 (by decide)
  have Xtt:=zb 11 1 (by decide)
  have Xtu:=zp true [28,47,62] [] 0 0 (by decide)
  have Xtw:=zc 10 (by decide)
  have Xtx:=zp false [15,23,33] [] 0 0 (by decide)
  have Xty:=zp true [13,14,37] [] 0 0 (by decide)
  have Xtz:=zl 61 1 [60,63,53,45,29] (by decide)
  have XtA:=zp true [14,41,55] [] 0 0 (by decide)
  have XtC:=zp true [31,38,55] [] 0 0 (by decide)
  have XtE:=zp true [7,35,59] [] 0 0 (by decide)
  have XtF:=zl 55 1 [54,53,51,39,23] (by decide)
  have XtG:=zp false [23,30,54] [] 0 0 (by decide)
  have XtH:=zl 62 1 [60,58,54,46,30] (by decide)
  have XtI:=zl 47 1 [46,45,43,39,63] (by decide)
  have XtJ:=zp true [35,41,59] [] 0 0 (by decide)
  have XtK:=zl 51 1 [50,49,55,59,35] (by decide)
  have XtL:=zp true [31,41] [32] 0 1 (by decide)
  have XtM:=zp true [11,25,41] [] 0 0 (by decide)
  have XtN:=zp false [17,27,57] [] 0 0 (by decide)
  have XtO:=zu 57 1 [61,41,25] (by decide)
  have XtP:=zp true [13,47,59] [] 0 0 (by decide)
  have XtQ:=zb 41 5 (by decide)
  have XtR:=zp true [47,59] [32] 0 1 (by decide)
  have XtS:=zu 54 1 [50,62,22] (by decide)
  have XtU:=zp true [14,31,37] [] 0 0 (by decide)
  have XtV:=zb 13 1 (by decide)
  have XtX:=zp false [15,23,54] [] 0 0 (by decide)
  have XtY:=zl 62 0 [63,60,58,54,46] (by decide)
  have XtZ:=zp true [14,47,62] [] 0 0 (by decide)
  have Xub:=zb 24 0 (by decide)
  have Xuc:=zp true [31,41,59] [] 0 0 (by decide)
  have Xud:=zp false [6,15,30] [] 0 0 (by decide)
  have Xue:=zl 50 1 [51,54,58,34,18] (by decide)
  have Xuf:=zc 7 (by decide)
  have Xug:=zp true [7,41,59] [] 0 0 (by decide)
  have Xuh:=zp false [23,33,63] [] 0 0 (by decide)
  have Xui:=zu 63 1 [62,55,31] (by decide)
  have Xuj:=zl 47 1 [46,43,39,63,15] (by decide)
  have Xuk:=zp false [9,15,54] [] 0 0 (by decide)
  have Xul:=zp false [9,33,39] [] 0 0 (by decide)
  have Xum:=zs 54 (by decide)
  have Xun:=zp true [11,28,37] [] 0 0 (by decide)
  have Xup:=zp true [14,25,28] [] 0 0 (by decide)
  have Xuq:=zp false [30,39,53] [] 0 0 (by decide)
  have Xur:=zb 42 5 (by decide)
  have Xus:=zp true [7,13,14] [] 0 0 (by decide)
  have Xut:=zs 55 (by decide)
  have Xuu:=zp true [11,41,59] [] 0 0 (by decide)
  have Xuv:=zu 61 1 [60,57,53] (by decide)
  have Xuw:=zp true [14,31,59] [] 0 0 (by decide)
  have Xux:=zb 14 1 (by decide)
  have Xuy:=zp true [31,35,59] [] 0 0 (by decide)
  have Xuz:=zb 55 0 (by decide)
  have XuA:=zp true [7,28,59] [] 0 0 (by decide)
  have XuB:=zp false [15,30,51] [] 0 0 (by decide)
  have XuC:=zu 55 1 [54,53,39] (by decide)
  have XuD:=zp false [23,27,39] [] 0 0 (by decide)
  have XuE:=zl 62 0 [60,58,54,46,30] (by decide)
  have XuF:=zp true [25,28,41] [] 0 0 (by decide)
  have XuG:=zl 47 0 [46,45,43,63,15] (by decide)
  have XuH:=zp false [6,15,63] [] 0 0 (by decide)
  have XuI:=zb 62 3 (by decide)
  have XuJ:=zp true [7,59,62] [] 0 0 (by decide)
  have XuK:=zp false [17,23,30] [] 0 0 (by decide)
  have XuL:=zp false [3,5,63] [] 0 0 (by decide)
  have XuM:=zp false [23,39,57] [] 0 0 (by decide)
  have XuN:=zu 63 1 [61,47,31] (by decide)
  have XuO:=zp true [25,38,59] [] 0 0 (by decide)
  have XuP:=zb 37 3 (by decide)
  have XuQ:=zp true [38,41,59] [] 0 0 (by decide)
  have XuR:=zp false [9,17,27] [] 0 0 (by decide)
  have XuT:=zp true [41,47,59] [] 0 0 (by decide)
  have XuU:=zs 53 (by decide)
  have XuV:=zl 57 0 [56,59,61,49,25] (by decide)
  have XuW:=zp true [13,37,59] [] 0 0 (by decide)
  have XuY:=zb 38 5 (by decide)
  have XuZ:=zp true [37,38] [32] 0 1 (by decide)
  have Xva:=zu 54 1 [55,52,22] (by decide)
  have Xvb:=zp false [17,57,63] [] 0 0 (by decide)
  have Xvd:=zp true [14,25,59] [] 0 0 (by decide)
  have Xve:=zb 9 3 (by decide)
  have Xvf:=zp true [28,41,62] [] 0 0 (by decide)
  have Xvh:=zb 47 2 (by decide)
  have Xvi:=zu 55 0 [54,51,23] (by decide)
  have Xvj:=zl 61 1 [60,63,57,53,45] (by decide)
  have Xvl:=zp true [7,31,55] [] 0 0 (by decide)
  have Xvm:=zp false [15,53,63] [] 0 0 (by decide)
  have Xvn:=zp true [13,25,59] [] 0 0 (by decide)
  have Xvo:=zp false [23,30,39] [] 0 0 (by decide)
  have Xvp:=zl 62 1 [63,60,58,46,30] (by decide)
  have Xvq:=zp true [7,62] [32] 0 1 (by decide)
  have Xvr:=zp true [28,59] [16] 0 0 (by decide)
  have Xvs:=zp true [41,59,62] [] 0 0 (by decide)
  have Xvt:=zp true [11,25,31] [] 0 0 (by decide)
  have Xvu:=zu 57 1 [56,61,25] (by decide)
  have Xvv:=zp true [13,41,55] [] 0 0 (by decide)
  have Xvw:=zp false [23,57,63] [] 0 0 (by decide)
  have Xvx:=zp true [28,31,59] [] 0 0 (by decide)
  have Xvz:=zb 41 1 (by decide)
  have XvA:=zp true [41,47] [16] 1 0 (by decide)
  have XvB:=zu 54 1 [55,38,22] (by decide)
  have XvC:=zp true [11,31,59] [] 0 0 (by decide)
  have XvE:=zp true [14,28,59] [] 0 0 (by decide)
  have XvF:=zb 11 2 (by decide)
  have XvG:=zp true [28,55,59] [] 0 0 (by decide)
  have XvI:=zb 47 5 (by decide)
  have XvJ:=zp true [7,14,47] [] 0 0 (by decide)
  have XvK:=zp false [15,23,39] [] 0 0 (by decide)
  have XvL:=zp true [13,14,38] [] 0 0 (by decide)
  have XvM:=zl 61 1 [60,57,53,45,29] (by decide)
  have XvN:=zp true [14,41,59] [] 0 0 (by decide)
  have XvP:=zp true [31,38,59] [] 0 0 (by decide)
  have XvR:=zc 8 (by decide)
  have XvS:=zp true [7,37,59] [] 0 0 (by decide)
  have XvT:=zl 55 1 [54,53,63,39,23] (by decide)
  have XvU:=zp false [23,30,63] [] 0 0 (by decide)
  have XvV:=zu 63 1 [62,61,55] (by decide)
  have XvW:=zl 47 1 [46,45,43,39,15] (by decide)
  have XvX:=zp false [9,15,23] [] 0 0 (by decide)
  have XvY:=zp false [9,24,63] [] 0 0 (by decide)
  have XvZ:=zu 53 1 [55,61,37] (by decide)
  have Xwa:=zp false [17,63] [46] 0 1 (by decide)
  have Xwb:=zb 5 1 (by decide)
  have Xwc:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Xwd:=zb 42 0 (by decide)
  have Xwe:=zp true [55,59] [32] 0 1 (by decide)
  have Xwf:=zu 54 1 [50,38,22] (by decide)
  have Xwg:=zp false [20,23,39] [] 0 0 (by decide)
  have Xwi:=zp false [5,6,39] [] 0 0 (by decide)
  have Xwj:=zb 13 2 (by decide)
  have Xwk:=zp true [31,35,41] [] 0 0 (by decide)
  have Xwl:=zc 3 (by decide)
  have Xwm:=zp false [15,23,57] [] 0 0 (by decide)
  have Xwn:=zl 55 0 [53,51,63,39,23] (by decide)
  have Xwo:=zp true [13,14,59] [] 0 0 (by decide)
  have Xwp:=zl 62 0 [63,60,58,46,30] (by decide)
  have Xwq:=zp true [14,55,59] [] 0 0 (by decide)
  have Xwr:=zp false [5,15,39] [] 0 0 (by decide)
  have Xws:=zs 47 (by decide)
  have Xwt:=zb 26 0 (by decide)
  have Xwu:=zs 51 (by decide)
  have Xwv:=zb 62 0 (by decide)
  have Xww:=zp true [7,47,59] [] 0 0 (by decide)
  have Xwy:=zu 63 1 [62,47,31] (by decide)
  have Xwz:=zp true [25,35,59] [] 0 0 (by decide)
  have XwB:=zb 35 1 (by decide)
  have XwC:=zp true [37,41,59] [] 0 0 (by decide)
  have XwD:=zp false [9,15,63] [] 0 0 (by decide)
  have XwE:=zp true [13,59] [16] 1 0 (by decide)
  have XwF:=zp true [35,37] [32] 0 1 (by decide)
  have XwG:=zu 54 0 [55,62,38] (by decide)
  have XwH:=zp true [11,28,41] [] 0 0 (by decide)
  have XwJ:=zb 7 0 (by decide)
  have XwL:=zb 44 1 (by decide)
  have XwM:=zu 55 0 [54,53,51] (by decide)
  have XwN:=zp true [11,41,62] [] 0 0 (by decide)
  have XwO:=zp false [20,23,63] [] 0 0 (by decide)
  have XwP:=zu 61 1 [63,57,53] (by decide)
  have XwQ:=zb 14 2 (by decide)
  have XwR:=zb 55 3 (by decide)
  have XwS:=zp true [7,31,35] [] 0 0 (by decide)
  have XwT:=zp false [15,33,54] [] 0 0 (by decide)
  have XwU:=zu 62 1 [63,60,58] (by decide)
  have XwV:=zp false [5,15,63] [] 0 0 (by decide)
  have XwW:=zl 47 0 [46,45,39,63,15] (by decide)
  have XwX:=zp true [31,55,59] [] 0 0 (by decide)
  have XwY:=zu 51 1 [50,55,35] (by decide)
  have XwZ:=zb 62 4 (by decide)
  have Xxa:=zp true [11,13,25] [] 0 0 (by decide)
  have Xxc:=zp false [3,6,15] [] 0 0 (by decide)
  have Xxd:=zp false [23,39,63] [] 0 0 (by decide)
  have Xxe:=zu 63 1 [55,47,31] (by decide)
  have Xxf:=zp true [25,41,47] [] 0 0 (by decide)
  have Xxh:=zb 37 4 (by decide)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u20 := (R u84 (zs 19 (by decide)) 84)
  have u23 := (R u87 (zs 22 (by decide)) 87)
  have u94 := (R u30 (zs 29 (by decide)) 30)
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have u62 := (R u126 (zs 61 (by decide)) 126)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have Xai:=bk45.1.1.1.1.2.1
  have Xaj:=bk65.1.2.2.2.1.1
  have Xas:=bk65.1.1.1.2.1
  have Xaw:=bk1.1.2.1.2.1.1
  have XaA:=bk109.1.1.1.2.1
  have XaB:=bk1.2.1.2.1.1
  have XaF:=bk107.1.1.1.2.1.1
  have XaH:=bk65.1.1.2.1.2.1
  have XaJ:=bk65.2.2.1.2.1.2
  have XaM:=bk65.1.2.1.2.1.2
  have XaO:=bk65.2.2.2.2.2.2
  have XaP:=bk109.1.1.1.2.2.1
  have XaV:=bk107.1.1.1.2.1.2
  have XaW:=bk1.1.2.2.2.1.2
  have XaX:=bk65.1.1.2.2.1.1
  have Xbb:=bk65.1.2.2.1.2.1
  have Xbk:=bk65.1.2.2.2.2.1
  have Xbs:=bk45.1.1.2.1.1
  have Xbt:=bk65.1.2.1.1.2.1
  have Xbz:=bk43.1.1.1.1.1
  have XbB:=bk65.1.1.1.2.2.1
  have XbG:=bk109.1.1.1.1.2
  have XbL:=bk107.1.1.1.1.1
  have XbN:=bk65.1.1.2.1.2.2
  have XbP:=bk65.2.2.1.1.2.1
  have XbR:=bk65.1.2.1.2.2.1
  have XbT:=bk65.2.2.2.2.1.2
  have Xca:=bk1.1.2.2.2.2.1
  have Xcb:=bk65.1.1.2.2.1.2
  have Xcd:=bk65.2.2.1.2.2.2
  have Xce:=bk45.1.1.1.1.1
  have Xcf:=bk65.1.2.1.2.2.2
  have Xcp:=bk65.1.2.2.2.2.2
  have Xcu:=bk1.1.2.1.2.1.2
  have Xcx:=bk45.1.1.1.2.2.2
  have XcG:=bk65.1.1.1.1.1
  have XcI:=bk1.2.2.1.2.1.2
  have XcM:=bk109.1.1.1.1.1
  have XcN:=bk1.2.1.1.2.1.2
  have XcS:=bk107.1.1.1.1.2.1
  have XcT:=bk65.1.1.2.1.1
  have XcV:=bk65.2.2.1.1.2.2
  have XcY:=bk65.1.2.1.1.2.2
  have Xdi:=bk1.2.1.1.1.1
  have Xdj:=bk65.1.1.2.2.2.2
  have Xdl:=bk65.2.1.2.2.2.2
  have Xdn:=bk45.1.1.1.2.1
  have Xdo:=bk65.1.2.2.1.1
  have XdA:=bk65.2.1.1.1.1
  have XdB:=bk65.1.1.1.1.2.1
  have XdF:=bk1.1.2.1.2.2.1
  have XdI:=bk45.1.1.1.2.2.1
  have XdJ:=bk1.2.1.2.1.2.2
  have XdQ:=bk65.1.1.1.1.2.2
  have XdT:=bk1.1.2.1.1.2.1
  have XdV:=bk65.2.2.2.2.2.1
  have XdW:=bk109.1.1.1.2.2.2
  have Xec:=bk107.1.1.2.1.1
  have Xee:=bk65.1.1.2.2.2.1
  have Xei:=bk65.1.2.1.2.1.1
  have Xek:=bk65.2.2.2.2.1.1
  have Xer:=bk65.1.2.2.2.1.2
  have Xes:=bk65.1.2.1.1.1
  have Xeu:=bk65.2.2.1.1.1
  have Xew:=bk45.1.1.1.1.2.2
  have Xex:=bk65.1.2.2.1.2.2
  have XeL:=bk45.1.2.2.1.2.2
  have XeN:=bk109.1.2.2.1.1
  have XeO:=bk107.1.1.2.2.2.2
  have XeQ:=bk107.1.2.2.2.2.1
  have XeV:=bk43.2.1.2.1.2.2
  have Xfb:=bk45.1.2.1.2.1
  have Xfg:=bk109.2.1.2.1.1
  have Xfi:=bk107.1.2.2.2.1.1
  have Xfo:=bk43.2.1.2.2.1.2
  have Xft:=bk107.1.2.1.1.2.2
  have Xfy:=bk43.1.2.2.2.1.2
  have XfA:=bk45.2.2.1.1.1
  have XfF:=bk109.1.1.2.1.1
  have XfJ:=bk107.2.1.2.1.1
  have XfK:=bk65.2.1.2.2.1.2
  have XfO:=bk109.2.1.1.2.1
  have XfR:=bk43.1.2.1.2.2.2
  have XfT:=bk45.2.1.2.1.1
  have XfV:=bk107.1.2.1.2.2.1
  have Xge:=bk45.1.2.2.1.2.1
  have Xgj:=bk107.1.1.2.2.2.1
  have Xgm:=bk107.1.2.2.2.2.2
  have Xgr:=bk43.2.1.2.1.2.1
  have Xgy:=bk45.2.1.1.2.2.2
  have XgH:=bk107.1.2.2.1.2.1
  have XgM:=bk43.2.1.1.2.2.1
  have XgN:=bk1.2.1.2.2.1.1
  have XgR:=bk107.1.2.1.2.1.1
  have XgT:=bk109.1.2.2.2.1
  have XgX:=bk43.2.1.1.1.1
  have XgZ:=bk45.2.1.2.2.2.2
  have Xhe:=bk109.1.1.2.2.1
  have Xhi:=bk107.2.1.2.2.2.1
  have Xhj:=bk65.2.1.2.2.2.1
  have Xhn:=bk109.2.1.1.2.2.2
  have Xho:=bk107.1.1.2.1.2.2
  have Xhr:=bk43.1.2.1.2.2.1
  have Xht:=bk109.2.2.1.1.1
  have Xhu:=bk107.2.1.1.2.1.2
  have Xhy:=bk45.1.2.2.2.2.2
  have XhG:=bk109.1.2.1.2.1
  have XhJ:=bk107.1.2.2.2.1.2
  have XhO:=bk43.2.1.2.1.1
  have XhS:=bk43.1.2.1.1.2.1
  have Xic:=bk107.1.2.2.1.2.2
  have Xii:=bk107.2.1.2.1.2.2
  have Xij:=bk1.2.1.2.2.1.2
  have Xil:=bk107.1.2.1.2.1.2
  have Xin:=bk109.2.1.1.1.1
  have Xiq:=bk43.1.2.2.2.1.1
  have Xis:=bk45.2.1.2.2.1
  have Xiu:=bk107.2.1.1.1.2.1
  have Xiw:=bk109.1.1.2.1.2
  have XiA:=bk107.2.1.2.2.1.2
  have XiF:=bk109.2.1.1.1.2
  have XiG:=bk107.1.1.2.2.1.2
  have XiJ:=bk43.2.1.1.2.1.2
  have XiL:=bk109.2.1.2.2.2.2
  have XiT:=bk45.1.2.2.2.1
  have XiW:=bk45.1.2.1.2.2.1
  have Xjc:=bk109.1.2.1.1.2
  have Xjg:=bk107.2.1.1.1.1
  have Xjl:=bk43.2.1.2.2.2.1
  have Xjq:=bk107.1.2.1.1.2.1
  have Xjv:=bk43.1.2.2.2.2.2
  have Xjx:=bk45.2.2.1.1.2.1
  have XjA:=bk107.1.2.2.1.1
  have XjC:=bk45.1.1.2.2.1
  have XjG:=bk107.2.1.2.1.2.1
  have XjH:=bk65.2.1.2.2.1.1
  have XjL:=bk109.1.2.2.1.2
  have XjM:=bk43.1.1.2.1.2.2
  have XjP:=bk43.1.2.2.1.2.1
  have XjR:=bk45.2.1.2.1.2.2
  have XjT:=bk107.1.2.1.2.2.2
  have XjV:=bk109.1.1.2.2.2.1
  have XjY:=bk107.2.1.1.2.2.1
  have Xkd:=bk109.1.2.1.2.2.2
  have Xke:=bk107.1.1.2.2.1.1
  have Xkj:=bk109.2.2.1.1.2
  have Xkr:=bk45.2.1.1.1.1
  have Xkt:=bk1.1.1.1.1.2.1
  have XkM:=bk109.1.2.2.2.2.1
  have XkO:=bk65.2.1.2.1.2.2
  have XkQ:=bk107.2.1.1.1.2.2
  have XkT:=bk65.2.2.1.2.2.1
  have XkX:=bk65.2.1.1.2.1.2
  have Xlf:=bk1.1.1.1.2.1
  have Xlj:=bk109.1.2.1.2.2.1
  have Xln:=bk1.1.2.2.1.2.1
  have Xlr:=bk1.2.1.1.2.1.1
  have Xly:=bk65.2.1.1.2.2.2
  have XlB:=bk107.2.1.1.2.1.1
  have XlJ:=bk65.2.1.1.1.2.2
  have XlQ:=bk45.1.2.1.2.2.2
  have XlZ:=bk1.1.2.2.2.1.1
  have Xmc:=bk1.2.2.2.2.1.2
  have Xmk:=bk65.2.2.2.1.2.2
  have Xmm:=bk65.2.1.2.1.1
  have XmE:=bk1.2.2.1.2.2.1
  have XmF:=bk109.1.2.2.2.2.2
  have XmI:=bk1.2.1.1.2.2.1
  have XmL:=bk65.2.2.1.2.1.1
  have XmP:=bk65.2.1.2.1.2.1
  have Xnb:=bk65.2.2.2.1.1
  have Xnd:=bk1.1.2.2.2.2.2
  have XnE:=bk1.1.2.1.2.2.2
  have XnM:=bk1.2.2.1.2.2.2
  have XnO:=bk1.2.2.2.2.1.1
  by_cases h22 : (∃ i, (z i).2.val=21 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0)
  · have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
    have u86 := (R u22 (zs 21 (by decide)) 22)
    have good : Claims4 f s24623 := ⟨⟨⟨⟨⟨⟨Xkt,(R (R (zp true [14,59] [16] 0 0 (by decide)) u60 60) u124 124),Xkt,Xkt⟩,⟨(R u84 Xaa 84),(zp true [38,47,62] [] 0 0 (by decide)),(R u84 Xaa 84),(R u84 Xaa 84)⟩,⟨Xku,XnP,Xku,Xku⟩,bk113.2.1.2.2.2.2⟩,⟨⟨(R u84 Xab 84),(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),(R u84 Xab 84),(R u84 Xab 84)⟩,⟨XeJ,(R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64),XeJ,XeJ⟩,⟨XeK,(R XnR u88 88),XeK,XeK⟩,bk113.2.2.2.2.2.2⟩,⟨⟨Xac,(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),Xac,Xac⟩,⟨Xkv,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),Xkv,Xkv⟩,⟨XeL,(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),XeL,XeL⟩,(R XnT u124 124)⟩,⟨⟨(R Xad u16 16),(R (R XnU u60 60) u124 124),(R Xad u16 16),(R Xad u16 16)⟩,⟨Xkw,(zp false [5,20,27] [] 0 0 (by decide)),Xkw,Xkw⟩,bk113.1.1.1.1.2.2,XnW⟩⟩,⟨⟨⟨(R u65 Xae 65),XnX,(R u65 Xae 65),(R u65 Xae 65)⟩,⟨(R u84 Xaf 84),(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),(R u84 Xaf 84),(R u84 Xaf 84)⟩,⟨Xkx,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Xkx,Xkx⟩,(R (zl 54 0 [55,52,50,38,22] (by decide)) u23 23)⟩,⟨⟨Xag,XnY,Xag,Xag⟩,⟨(R u30 XeM 30),(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),(R u30 XeM 30),(R u30 XeM 30)⟩,⟨Xky,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),Xky,Xky⟩,(R (R XnZ u91 91) u124 124)⟩,⟨⟨(R Xah u88 88),(zp true [14,25,37] [] 0 0 (by decide)),(R Xah u88 88),(R Xah u88 88)⟩,⟨(R u30 (R u22 Xkz 22) 30),(R (R (zp false [3,23,63] [] 0 0 (by decide)) u64 64) u88 88),(R u30 (R u22 Xkz 22) 30),(R u30 (R u22 Xkz 22) 30)⟩,⟨XeN,(zp false [30,51,54] [] 0 0 (by decide)),XeN,XeN⟩,(zb 7 1 (by decide))⟩,⟨⟨Xai,Xoa,Xai,Xai⟩,⟨XeO,(R (zp false [5,23,54] [] 0 0 (by decide)) u88 88),XeO,XeO⟩,bk49.1.2.1.1.2.2,XkA⟩⟩,⟨⟨⟨Xaj,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Xaj,Xaj⟩,⟨(R u22 XkB 22),(zp false [5,57] [40] 1 0 (by decide)),(R u22 XkB 22),(R u22 XkB 22)⟩,⟨XeP,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),XeP,XeP⟩,Xoc⟩,⟨⟨(R (R Xak u78 78) u86 86),(R (R Xod u60 60) u124 124),(R (R Xak u78 78) u86 86),(R (R Xak u78 78) u86 86)⟩,⟨XkC,(R (zp false [23,27] [46] 0 1 (by decide)) u88 88),XkC,XkC⟩,⟨XeQ,(zp false [20,27,53] [] 0 0 (by decide)),XeQ,XeQ⟩,(R u126 (zu 61 1 [63,57,45] (by decide)) 126)⟩,⟨⟨Xal,(R (R Xoe u60 60) u124 124),Xal,Xal⟩,⟨(R u87 XeR 87),(zp false [5,9,20] [] 0 0 (by decide)),(R u87 XeR 87),(R u87 XeR 87)⟩,bk109.2.1.2.2.1,Xog⟩,⟨⟨(R Xam u16 16),Xoh,(R Xam u16 16),(R Xam u16 16)⟩,⟨XeS,(zp false [5,39,57] [] 0 0 (by decide)),XeS,XeS⟩,bk49.2.1.1.1.2.1,Xoj⟩⟩,⟨⟨⟨Xan,Xok,Xan,Xan⟩,⟨(R u87 Xao 87),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R u87 Xao 87),(R u87 Xao 87)⟩,⟨XeT,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),XeT,XeT⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨(R u87 Xap 87),(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),(R u87 Xap 87),(R u87 Xap 87)⟩,⟨XeU,(zp false [27,30] [46] 0 1 (by decide)),XeU,XeU⟩,⟨XeV,(R (zp false [23,27,53] [] 0 0 (by decide)) u88 88),XeV,XeV⟩,Xol⟩,⟨⟨Xaq,(R (R Xom u60 60) u124 124),Xaq,Xaq⟩,⟨(R (R XeW u88 88) u94 94),(zp false [5,17,20] [] 0 0 (by decide)),(R (R XeW u88 88) u94 94),(R (R XeW u88 88) u94 94)⟩,(R (R Xon u16 16) u64 64),XeX⟩,⟨⟨Xar,(R (R Xoo u60 60) u124 124),Xar,Xar⟩,⟨XkD,(R (zp false [6,23,33] [] 0 0 (by decide)) u88 88),XkD,XkD⟩,(R u84 Xop 84),Xoq⟩⟩⟩,⟨⟨⟨⟨Xas,(R (R Xor u60 60) u124 124),Xas,Xas⟩,⟨(R (R Xat u20 20) u23 23),Xos,(R (R Xat u20 20) u23 23),(R (R Xat u20 20) u23 23)⟩,⟨XeY,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),XeY,XeY⟩,(R u22 (zu 53 0 [55,37,21] (by decide)) 22)⟩,⟨⟨(R u84 Xau 84),Xot,(R u84 Xau 84),(R u84 Xau 84)⟩,⟨XeZ,(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),XeZ,XeZ⟩,⟨Xfa,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),Xfa,Xfa⟩,(R (zl 57 0 [56,61,49,41,25] (by decide)) u62 62)⟩,⟨⟨(R Xav u16 16),(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),(R Xav u16 16),(R Xav u16 16)⟩,⟨XkE,(R (R Xou u16 16) u88 88),XkE,XkE⟩,⟨Xfb,(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),Xfb,Xfb⟩,XkA⟩,⟨⟨XkF,(R (R Xov u60 60) u124 124),XkF,XkF⟩,⟨XkG,(zp false [5,20,51] [] 0 0 (by decide)),XkG,XkG⟩,bk113.1.1.2.1.2.1,(zb 39 1 (by decide))⟩⟩,⟨⟨⟨Xaw,(R (R Xox u60 60) u124 124),Xaw,Xaw⟩,⟨(R u84 Xax 84),(zp false [5,20] [40] 1 0 (by decide)),(R u84 Xax 84),(R u84 Xax 84)⟩,⟨Xfc,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Xfc,Xfc⟩,Xoy⟩,⟨⟨Xay,(zp true [11,31,38] [] 0 0 (by decide)),Xay,Xay⟩,⟨(R u30 Xfd 30),(zp false [20,30] [46] 0 1 (by decide)),(R u30 Xfd 30),(R u30 Xfd 30)⟩,⟨Xfe,(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),Xfe,Xfe⟩,(R u126 bk109.2.2.2.1.2.1 126)⟩,⟨⟨(R Xaz u88 88),(zp true [14,28,31] [] 0 0 (by decide)),(R Xaz u88 88),(R Xaz u88 88)⟩,⟨(R u27 Xff 27),(zp false [3,33,39] [] 0 0 (by decide)),(R u27 Xff 27),(R u27 Xff 27)⟩,⟨Xfg,(R XoA u64 64),Xfg,Xfg⟩,(zb 9 4 (by decide))⟩,⟨⟨XaA,(zp true [28,47,55] [] 0 0 (by decide)),XaA,XaA⟩,⟨XkH,(zp false [5,24,57] [] 0 0 (by decide)),XkH,XkH⟩,bk113.1.2.1.2.2.1,XoB⟩⟩,⟨⟨⟨XaB,(R (R (R XoC u60 60) u78 78) u124 124),XaB,XaB⟩,⟨(R u22 XkI 22),(zp false [6,20] [40] 1 0 (by decide)),(R u22 XkI 22),(R u22 XkI 22)⟩,⟨Xfh,(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u88 88),Xfh,Xfh⟩,XoD⟩,⟨⟨(R XkJ u23 23),(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),(R XkJ u23 23),(R XkJ u23 23)⟩,⟨XkK,(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),XkK,XkK⟩,⟨Xfi,(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),Xfi,Xfi⟩,(R u126 (R XoE u94 94) 126)⟩,⟨⟨XaC,(R (R XoF u60 60) u124 124),XaC,XaC⟩,⟨Xfj,(zp false [5,9,39] [] 0 0 (by decide)),Xfj,Xfj⟩,(R u45 bk43.2.2.1.1.2.2 45),XoH⟩,⟨⟨XaD,XoI,XaD,XaD⟩,⟨Xfk,(zp false [5,53,57] [] 0 0 (by decide)),Xfk,Xfk⟩,bk113.2.1.2.1.1,XoK⟩⟩,⟨⟨⟨XkL,(R (R XoL u60 60) u124 124),XkL,XkL⟩,⟨(R u87 Xfl 87),(R (R (zp false [15,23] [40] 1 0 (by decide)) u16 16) u88 88),(R u87 Xfl 87),(R u87 Xfl 87)⟩,⟨Xfm,(R XoM u64 64),Xfm,Xfm⟩,(zu 55 1 [51,63,39] (by decide))⟩,⟨⟨XaE,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),XaE,XaE⟩,⟨Xfn,(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),Xfn,Xfn⟩,⟨Xfo,(R (zp false [23,30,51] [] 0 0 (by decide)) u88 88),Xfo,Xfo⟩,XoN⟩,⟨⟨XaF,(zp true [25,31,38] [] 0 0 (by decide)),XaF,XaF⟩,⟨(R (R Xfp u88 88) u94 94),(zp false [5,17,30] [] 0 0 (by decide)),(R (R Xfp u88 88) u94 94),(R (R Xfp u88 88) u94 94)⟩,(zu 47 1 [43,63,15] (by decide)),XoO⟩,⟨⟨(R XaG u78 78),(zp true [35,38,47] [] 0 0 (by decide)),(R XaG u78 78),(R XaG u78 78)⟩,⟨Xfq,(R (R XoP u64 64) u88 88),Xfq,Xfq⟩,(R u84 XoQ 84),(R (R XoR u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨XaH,(R (R XoS u60 60) u124 124),XaH,XaH⟩,⟨(R u87 XaI 87),(R (R XoT u60 60) u124 124),(R u87 XaI 87),(R u87 XaI 87)⟩,⟨Xfr,(R (R XoU u64 64) u88 88),Xfr,Xfr⟩,(R u126 XoV 126)⟩,⟨⟨XaJ,XoW,XaJ,XaJ⟩,⟨(R Xfs u91 91),(zp false [17,53] [40] 1 0 (by decide)),(R Xfs u91 91),(R Xfs u91 91)⟩,⟨(R u109 Xft 109),(R XoX u64 64),(R u109 Xft 109),(R u109 Xft 109)⟩,(R u126 XoY 126)⟩,⟨⟨XaK,(R (R (R XoZ u60 60) u78 78) u124 124),XaK,XaK⟩,⟨(R Xfu u94 94),(zp false [3,17,39] [] 0 0 (by decide)),(R Xfu u94 94),(R Xfu u94 94)⟩,⟨XkM,(zp false [24,27,57] [] 0 0 (by decide)),XkM,XkM⟩,Xpa⟩,⟨⟨XaL,(zp true [28,31,62] [] 0 0 (by decide)),XaL,XaL⟩,⟨Xfv,(R Xpb u64 64),Xfv,Xfv⟩,bk113.1.1.2.2.2.1,Xpc⟩⟩,⟨⟨⟨XaM,Xpd,XaM,XaM⟩,⟨(R u87 XaN 87),(zp false [5,24] [40] 1 0 (by decide)),(R u87 XaN 87),(R u87 XaN 87)⟩,⟨Xfw,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Xfw,Xfw⟩,(R u87 Xpe 87)⟩,⟨⟨XkN,(zp true [11,35,47] [] 0 0 (by decide)),XkN,XkN⟩,⟨(R u30 Xfx 30),(zp false [20,51] [40] 1 0 (by decide)),(R u30 Xfx 30),(R u30 Xfx 30)⟩,⟨Xfy,(R (zp false [20,23,27] [] 0 0 (by decide)) u88 88),Xfy,Xfy⟩,bk109.2.2.2.2.2.1⟩,⟨⟨XaO,(zp true [14,28,62] [] 0 0 (by decide)),XaO,XaO⟩,⟨(R u27 Xfz 27),(zp false [3,39,57] [] 0 0 (by decide)),(R u27 Xfz 27),(R u27 Xfz 27)⟩,⟨XfA,(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),XfA,XfA⟩,Xpg⟩,⟨⟨XaP,(R (R Xph u60 60) u124 124),XaP,XaP⟩,⟨XfB,(zp false [5,27,57] [] 0 0 (by decide)),XfB,XfB⟩,bk113.2.1.1.1.1,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨XkO,(R (R Xpj u60 60) u124 124),XkO,XkO⟩,⟨(R u22 XkP 22),(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),(R u22 XkP 22),(R u22 XkP 22)⟩,⟨XfC,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88),XfC,XfC⟩,(zu 55 0 [51,39,23] (by decide))⟩,⟨⟨(R u87 XaQ 87),(R Xpk u78 78),(R u87 XaQ 87),(R u87 XaQ 87)⟩,⟨(R XfD u94 94),(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),(R XfD u94 94),(R XfD u94 94)⟩,⟨XkQ,(R (zp false [20,54,63] [] 0 0 (by decide)) u64 64),XkQ,XkQ⟩,(R u126 (R Xpl u94 94) 126)⟩,⟨⟨XaR,Xpm,XaR,XaR⟩,⟨(R u30 XfE 30),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R u30 XfE 30),(R u30 XfE 30)⟩,(R u109 bk107.2.2.1.1.2.2 109),(zb 18 5 (by decide))⟩,⟨⟨XaS,(zp true [31,38,62] [] 0 0 (by decide)),XaS,XaS⟩,⟨XfF,(R (zp false [6,9,23] [] 0 0 (by decide)) u88 88),XfF,XfF⟩,bk113.2.1.1.2.2.2,XkR⟩⟩,⟨⟨⟨(R u84 XaT 84),(zp true [7,38,47] [] 0 0 (by decide)),(R u84 XaT 84),(R u84 XaT 84)⟩,⟨(R (R u87 XfG 87) u88 88),(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),(R (R u87 XfG 87) u88 88),(R (R u87 XfG 87) u88 88)⟩,⟨XfH,(zp false [17,20,39] [] 0 0 (by decide)),XfH,XfH⟩,(R Xpp u88 88)⟩,⟨⟨XaU,(R Xpq u78 78),XaU,XaU⟩,⟨(R u84 XfI 84),(zp false [3,5,6] [] 0 0 (by decide)),(R u84 XfI 84),(R u84 XfI 84)⟩,⟨XfJ,(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),XfJ,XfJ⟩,(R u126 Xpr 126)⟩,⟨⟨XaV,(R (R Xps u60 60) u124 124),XaV,XaV⟩,⟨(R u113 XfK 113),(zp false [5,17,54] [] 0 0 (by decide)),(R u113 XfK 113),(R u113 XfK 113)⟩,Xpt,Xpu⟩,⟨⟨(R u49 XaW 49),(R (R Xpv u60 60) u124 124),(R u49 XaW 49),(R u49 XaW 49)⟩,⟨XkS,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),XkS,XkS⟩,bk49.2.2.1.2.2.2,(R Xpw u78 78)⟩⟩⟩,⟨⟨⟨⟨XaX,(R (R Xpx u60 60) u124 124),XaX,XaX⟩,⟨(R u84 XaY 84),(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),(R u84 XaY 84),(R u84 XaY 84)⟩,⟨XfL,Xpy,XfL,XfL⟩,(R u126 Xpz 126)⟩,⟨⟨XkT,(R (R XpA u60 60) u124 124),XkT,XkT⟩,⟨(R u30 XfM 30),(zp false [18,20] [40] 1 0 (by decide)),(R u30 XfM 30),(R u30 XfM 30)⟩,⟨XkU,(R XpB u64 64),XkU,XkU⟩,(R XpC u124 124)⟩,⟨⟨XaZ,(R (R (R XpD u60 60) u78 78) u124 124),XaZ,XaZ⟩,⟨(R u30 XfN 30),(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),(R u30 XfN 30),(R u30 XfN 30)⟩,⟨XfO,(zp false [27,51,53] [] 0 0 (by decide)),XfO,XfO⟩,(zb 6 1 (by decide))⟩,⟨⟨Xba,(zp true [28,35,55] [] 0 0 (by decide)),Xba,Xba⟩,⟨XkV,(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),XkV,XkV⟩,bk49.1.2.2.1.1,XpE⟩⟩,⟨⟨⟨Xbb,(R (R XpF u60 60) u124 124),Xbb,Xbb⟩,⟨(R u30 (R u22 XkW 22) 30),(zp false [5,33] [40] 1 0 (by decide)),(R u30 (R u22 XkW 22) 30),(R u30 (R u22 XkW 22) 30)⟩,⟨XfP,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),XfP,XfP⟩,(R u87 XpG 87)⟩,⟨⟨(R Xbc u78 78),XpH,(R Xbc u78 78),(R Xbc u78 78)⟩,⟨XfQ,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),XfQ,XfQ⟩,⟨XfR,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),XfR,XfR⟩,(R u126 XpI 126)⟩,⟨⟨Xbd,XpJ,Xbd,Xbd⟩,⟨(R u87 XfS 87),(zp false [5,6,53] [] 0 0 (by decide)),(R u87 XfS 87),(R u87 XfS 87)⟩,⟨XfT,(zp false [51,53,54] [] 0 0 (by decide)),XfT,XfT⟩,XpK⟩,⟨⟨Xbe,XpL,Xbe,Xbe⟩,⟨XfU,(zp false [5,33,53] [] 0 0 (by decide)),XfU,XfU⟩,bk49.2.1.2.1.2.1,(zb 54 4 (by decide))⟩⟩,⟨⟨⟨XkX,(R (R XpM u60 60) u124 124),XkX,XkX⟩,⟨(R u30 (R u22 XkY 22) 30),(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),(R u30 (R u22 XkY 22) 30),(R u30 (R u22 XkY 22) 30)⟩,⟨XkZ,(R (R (R XpN u16 16) u64 64) u88 88),XkZ,XkZ⟩,XpO⟩,⟨⟨Xla,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Xla,Xla⟩,⟨(R u27 Xlb 27),(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),(R u27 Xlb 27),(R u27 Xlb 27)⟩,⟨XfV,(R (R (zp false [23,24,63] [] 0 0 (by decide)) u64 64) u88 88),XfV,XfV⟩,(R XpP u64 64)⟩,⟨⟨(R Xbf u78 78),(R (R XpQ u60 60) u124 124),(R Xbf u78 78),(R Xbf u78 78)⟩,⟨XfW,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),XfW,XfW⟩,(R XpR u64 64),XpS⟩,⟨⟨Xbg,XpT,Xbg,Xbg⟩,⟨XfX,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),XfX,XfX⟩,(R (R (zl 51 0 [50,49,55,59,19] (by decide)) u20 20) u60 60),XpU⟩⟩,⟨⟨⟨(R u84 Xbh 84),XpV,(R u84 Xbh 84),(R u84 Xbh 84)⟩,⟨(R u22 Xlc 22),(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),(R u22 Xlc 22),(R u22 Xlc 22)⟩,⟨XfY,(R XpW u64 64),XfY,XfY⟩,bk113.2.2.2.1.2.2⟩,⟨⟨Xbi,(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),Xbi,Xbi⟩,⟨(R u30 Xld 30),XpY,(R u30 Xld 30),(R u30 Xld 30)⟩,⟨(R Xle u124 124),(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),(R Xle u124 124),(R Xle u124 124)⟩,(R u126 XpZ 126)⟩,⟨⟨(R Xbj u16 16),(R (R Xqa u60 60) u124 124),(R Xbj u16 16),(R Xbj u16 16)⟩,⟨XfZ,(zp false [5,18,53] [] 0 0 (by decide)),XfZ,XfZ⟩,bk49.1.1.2.1.2.1,Xqc⟩,⟨⟨(R u113 Xbk 113),(zp true [37,47,55] [] 0 0 (by decide)),(R u113 Xbk 113),(R u113 Xbk 113)⟩,⟨Xga,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),Xga,Xga⟩,bk113.2.2.1.1.1,(R (R (R Xqe u60 60) u78 78) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xlf,(R (R Xqf u60 60) u124 124),Xlf,Xlf⟩,⟨(R u84 Xbl 84),(R (R Xqg u60 60) u124 124),(R u84 Xbl 84),(R u84 Xbl 84)⟩,⟨Xlg,(R Xqh u64 64),Xlg,Xlg⟩,bk113.2.1.2.2.2.1⟩,⟨⟨(R u84 Xbm 84),(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),(R u84 Xbm 84),(R u84 Xbm 84)⟩,⟨(R u27 Xgb 27),(zp false [17,20] [40] 1 0 (by decide)),(R u27 Xgb 27),(R u27 Xgb 27)⟩,⟨Xgc,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Xgc,Xgc⟩,Xqj⟩,⟨⟨Xlh,(R (R (R Xqk u60 60) u78 78) u124 124),Xlh,Xlh⟩,⟨Xgd,(R (zp false [3,6,63] [] 0 0 (by decide)) u64 64),Xgd,Xgd⟩,⟨Xge,(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),Xge,Xge⟩,XkR⟩,⟨⟨(R Xbn u16 16),Xql,(R Xbn u16 16),(R Xbn u16 16)⟩,⟨Xgf,(zp false [5,20,30] [] 0 0 (by decide)),Xgf,Xgf⟩,bk113.1.1.1.1.2.1,Xqn⟩⟩,⟨⟨⟨Xbo,Xqo,Xbo,Xbo⟩,⟨(R (R u84 Xbp 84) u88 88),(zp false [5,17] [40] 1 0 (by decide)),(R (R u84 Xbp 84) u88 88),(R (R u84 Xbp 84) u88 88)⟩,⟨Xgg,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),Xgg,Xgg⟩,(R (zl 54 0 [55,52,62,38,22] (by decide)) u23 23)⟩,⟨⟨Xbq,(R (R Xqp u60 60) u124 124),Xbq,Xbq⟩,⟨(R u30 Xgh 30),(zp false [20,24] [40] 1 0 (by decide)),(R u30 Xgh 30),(R u30 Xgh 30)⟩,⟨Xgi,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),Xgi,Xgi⟩,Xqq⟩,⟨⟨(R Xbr u88 88),Xqr,(R Xbr u88 88),(R Xbr u88 88)⟩,⟨(R u30 (R u22 Xli 22) 30),(zp false [3,24,39] [] 0 0 (by decide)),(R u30 (R u22 Xli 22) 30),(R u30 (R u22 Xli 22) 30)⟩,⟨Xlj,(R Xqs u64 64),Xlj,Xlj⟩,Xqt⟩,⟨⟨Xbs,Xqu,Xbs,Xbs⟩,⟨Xgj,(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),Xgj,Xgj⟩,bk113.1.2.2.1.1,Xqw⟩⟩,⟨⟨⟨Xbt,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Xbt,Xbt⟩,⟨(R u30 (R u22 Xlk 22) 30),(zp false [5,57] [46] 0 1 (by decide)),(R u30 (R u22 Xlk 22) 30),(R u30 (R u22 Xlk 22) 30)⟩,⟨Xgk,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Xgk,Xgk⟩,Xqx⟩,⟨⟨Xbu,(R (R Xqy u60 60) u124 124),Xbu,Xbu⟩,⟨Xgl,(R (zp false [23,30] [40] 1 0 (by decide)) u88 88),Xgl,Xgl⟩,⟨Xgm,(zp false [20,30,53] [] 0 0 (by decide)),Xgm,Xgm⟩,(R u126 Xqz 126)⟩,⟨⟨Xbv,(zp true [14,37,41] [] 0 0 (by decide)),Xbv,Xbv⟩,⟨Xgn,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),Xgn,Xgn⟩,(R u126 bk109.2.1.2.2.2.1 126),XqB⟩,⟨⟨Xll,XqC,Xll,Xll⟩,⟨Xgo,(R (zp false [5,39,63] [] 0 0 (by decide)) u64 64),Xgo,Xgo⟩,bk113.2.1.2.1.2.2,XqE⟩⟩,⟨⟨⟨Xbw,XqF,Xbw,Xbw⟩,⟨(R u87 Xbx 87),(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),(R u87 Xbx 87),(R u87 Xbx 87)⟩,⟨Xgp,(R XqG u16 16),Xgp,Xgp⟩,(zu 55 1 [53,51,63] (by decide))⟩,⟨⟨Xby,(R (zp true [13,25,47] [] 0 0 (by decide)) u78 78),Xby,Xby⟩,⟨(R u27 Xgq 27),(zp false [27,39] [46] 0 1 (by decide)),(R u27 Xgq 27),(R u27 Xgq 27)⟩,⟨Xgr,(R (zp false [23,27,54] [] 0 0 (by decide)) u88 88),Xgr,Xgr⟩,XqH⟩,⟨⟨Xbz,(zp true [25,28,62] [] 0 0 (by decide)),Xbz,Xbz⟩,⟨(R (R Xgs u88 88) u94 94),(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),(R (R Xgs u88 88) u94 94),(R (R Xgs u88 88) u94 94)⟩,XqI,XqJ⟩,⟨⟨XbA,(zp true [35,37,38] [] 0 0 (by decide)),XbA,XbA⟩,⟨Xgt,(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),Xgt,Xgt⟩,(R u84 XqK 84),(zp true [7,31] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨XbB,(R (R XqL u60 60) u124 124),XbB,XbB⟩,⟨(R u87 (R u84 XbC 84) 87),(R (R XqM u60 60) u124 124),(R u87 (R u84 XbC 84) 87),(R u87 (R u84 XbC 84) 87)⟩,⟨Xgu,(R (zp false [9,23,27] [] 0 0 (by decide)) u88 88),Xgu,Xgu⟩,(R (zl 53 0 [52,55,49,61,37] (by decide)) u62 62)⟩,⟨⟨XbD,(R (R XqN u60 60) u124 124),XbD,XbD⟩,⟨Xgv,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Xgv,Xgv⟩,⟨Xgw,(R (R XqO u64 64) u88 88),Xgw,Xgw⟩,(R (R (zl 57 0 [59,61,49,41,25] (by decide)) u60 60) u62 62)⟩,⟨⟨(R XbE u16 16),(R (R (R XqP u60 60) u78 78) u124 124),(R XbE u16 16),(R XbE u16 16)⟩,⟨(R Xgx u94 94),(R XqQ u16 16),(R Xgx u94 94),(R Xgx u94 94)⟩,⟨Xgy,(R (R (zp false [23,53,63] [] 0 0 (by decide)) u64 64) u88 88),Xgy,Xgy⟩,(zb 0 5 (by decide))⟩,⟨⟨Xlm,(R (R XqR u60 60) u124 124),Xlm,Xlm⟩,⟨Xgz,(zp false [5,20,53] [] 0 0 (by decide)),Xgz,Xgz⟩,bk113.1.1.2.1.1,(zb 39 4 (by decide))⟩⟩,⟨⟨⟨Xln,(R (R XqT u60 60) u124 124),Xln,Xln⟩,⟨(R (R u84 XbF 84) u88 88),(zp false [5,20] [46] 0 1 (by decide)),(R (R u84 XbF 84) u88 88),(R (R u84 XbF 84) u88 88)⟩,⟨XgA,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),XgA,XgA⟩,(R u87 XqU 87)⟩,⟨⟨(R u22 Xlo 22),XqV,(R u22 Xlo 22),(R u22 Xlo 22)⟩,⟨(R u30 XgB 30),(zp false [20,33] [40] 1 0 (by decide)),(R u30 XgB 30),(R u30 XgB 30)⟩,⟨Xlp,(R (zp false [18,23,53] [] 0 0 (by decide)) u88 88),Xlp,Xlp⟩,(R u126 bk109.2.2.2.1.1 126)⟩,⟨⟨Xlq,XqX,Xlq,Xlq⟩,⟨(R u27 XgC 27),(zp false [3,39,51] [] 0 0 (by decide)),(R u27 XgC 27),(R u27 XgC 27)⟩,⟨(R u109 XgD 109),(zp false [39,51,53] [] 0 0 (by decide)),(R u109 XgD 109),(R u109 XgD 109)⟩,XqY⟩,⟨⟨XbG,(R (R XqZ u60 60) u124 124),XbG,XbG⟩,⟨XgE,(R (zp false [5,24,63] [] 0 0 (by decide)) u64 64),XgE,XgE⟩,bk113.1.2.2.2.2.1,Xrb⟩⟩,⟨⟨⟨Xlr,(R Xrc u78 78),Xlr,Xlr⟩,⟨(R u22 Xls 22),(R (zp false [6,23] [40] 1 0 (by decide)) u88 88),(R u22 Xls 22),(R u22 Xls 22)⟩,⟨XgF,(R (R Xrd u16 16) u88 88),XgF,XgF⟩,(zu 55 0 [53,51,39] (by decide))⟩,⟨⟨(R Xlt u23 23),(R Xre u78 78),(R Xlt u23 23),(R Xlt u23 23)⟩,⟨(R XgG u94 94),(R (zp false [23,39] [40] 1 0 (by decide)) u88 88),(R XgG u94 94),(R XgG u94 94)⟩,⟨XgH,(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),XgH,XgH⟩,(R u126 (R Xrf u94 94) 126)⟩,⟨⟨XbH,Xrg,XbH,XbH⟩,⟨(R u87 XgI 87),(zp false [5,9,53] [] 0 0 (by decide)),(R u87 XgI 87),(R u87 XgI 87)⟩,(R u45 bk43.2.2.1.2.1.1 45),Xri⟩,⟨⟨XbI,Xrj,XbI,XbI⟩,⟨XgJ,(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),XgJ,XgJ⟩,bk113.2.1.1.2.2.1,(zb 57 4 (by decide))⟩⟩,⟨⟨⟨(R XbJ u20 20),(zp true [7,35,47] [] 0 0 (by decide)),(R XbJ u20 20),(R XbJ u20 20)⟩,⟨(R u87 XgK 87),(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u88 88),(R u87 XgK 87),(R u87 XgK 87)⟩,⟨XgL,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),XgL,XgL⟩,(R Xrl u88 88)⟩,⟨⟨(R u87 XbK 87),(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),(R u87 XbK 87),(R u87 XbK 87)⟩,⟨(R (R Xlu u20 20) u60 60),(zp false [30,53] [46] 0 1 (by decide)),(R (R Xlu u20 20) u60 60),(R (R Xlu u20 20) u60 60)⟩,⟨XgM,(R Xrm u88 88),XgM,XgM⟩,Xrn⟩,⟨⟨XbL,Xro,XbL,XbL⟩,⟨(R u49 XgN 49),(zp false [5,17,39] [] 0 0 (by decide)),(R u49 XgN 49),(R u49 XgN 49)⟩,Xrp,XgO⟩,⟨⟨(R XbM u78 78),(zp true [35,38,55] [] 0 0 (by decide)),(R XbM u78 78),(R XbM u78 78)⟩,⟨XgP,Xrq,XgP,XgP⟩,(R u84 Xrr 84),(R (R Xrs u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨XbN,(R (R Xrt u60 60) u124 124),XbN,XbN⟩,⟨(R u84 XbO 84),(R (R Xru u60 60) u124 124),(R u84 XbO 84),(R u84 XbO 84)⟩,⟨XgQ,(zp false [9,24,27] [] 0 0 (by decide)),XgQ,XgQ⟩,(R u126 Xrv 126)⟩,⟨⟨XbP,Xrw,XbP,XbP⟩,⟨Xlv,(zp false [17,53] [46] 0 1 (by decide)),Xlv,Xlv⟩,⟨(R u109 XgR 109),(zp false [17,27,53] [] 0 0 (by decide)),(R u109 XgR 109),(R u109 XgR 109)⟩,(R u126 Xrx 126)⟩,⟨⟨Xlw,(R Xry u78 78),Xlw,Xlw⟩,⟨(R XgS u94 94),(zp false [3,17,53] [] 0 0 (by decide)),(R XgS u94 94),(R XgS u94 94)⟩,⟨XgT,(R Xrz u64 64),XgT,XgT⟩,XrA⟩,⟨⟨XbQ,(zp true [28,35,38] [] 0 0 (by decide)),XbQ,XbQ⟩,⟨XgU,(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),XgU,XgU⟩,bk113.1.2.1.1.2.2,XrC⟩⟩,⟨⟨⟨XbR,(R (R XrD u60 60) u124 124),XbR,XbR⟩,⟨(R u87 Xlx 87),(zp false [5,27] [40] 1 0 (by decide)),(R u87 Xlx 87),(R u87 Xlx 87)⟩,⟨XgV,(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u88 88),XgV,XgV⟩,(R u87 (zu 54 1 [52,38,22] (by decide)) 87)⟩,⟨⟨XbS,(zp true [11,37,47] [] 0 0 (by decide)),XbS,XbS⟩,⟨(R u30 XgW 30),(zp false [20,53] [40] 1 0 (by decide)),(R u30 XgW 30),(R u30 XgW 30)⟩,⟨XgX,(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),XgX,XgX⟩,bk109.2.2.2.2.1⟩,⟨⟨XbT,XrF,XbT,XbT⟩,⟨(R u27 XgY 27),(R XrG u16 16),(R u27 XgY 27),(R u27 XgY 27)⟩,⟨XgZ,(zp false [39,53,54] [] 0 0 (by decide)),XgZ,XgZ⟩,XrH⟩,⟨⟨(R XbU u78 78),(zp true [31,35,37] [] 0 0 (by decide)),(R XbU u78 78),(R XbU u78 78)⟩,⟨Xha,(R (zp false [5,27,63] [] 0 0 (by decide)) u64 64),Xha,Xha⟩,bk113.1.2.2.2.2.2,(zb 53 1 (by decide))⟩⟩,⟨⟨⟨Xly,(zp true [7,25,31] [] 0 0 (by decide)),Xly,Xly⟩,⟨(R u30 (R u22 Xlz 22) 30),(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),(R u30 (R u22 Xlz 22) 30),(R u30 (R u22 Xlz 22) 30)⟩,⟨Xhb,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),Xhb,Xhb⟩,(R XrJ u64 64)⟩,⟨⟨XlA,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),XlA,XlA⟩,⟨(R Xhc u94 94),(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),(R Xhc u94 94),(R Xhc u94 94)⟩,⟨XlB,(R (zp false [23,24,27] [] 0 0 (by decide)) u88 88),XlB,XlB⟩,XrK⟩,⟨⟨XbV,(R (R XrL u60 60) u124 124),XbV,XbV⟩,⟨(R u30 Xhd 30),(R (R XrM u16 16) u88 88),(R u30 Xhd 30),(R u30 Xhd 30)⟩,(R u109 bk107.2.2.1.2.1.1 109),XrO⟩,⟨⟨XbW,XrP,XbW,XbW⟩,⟨Xhe,(R (R XrQ u16 16) u88 88),Xhe,Xhe⟩,bk113.2.1.1.1.2.1,XlC⟩⟩,⟨⟨⟨XbX,(R (R XrS u60 60) u124 124),XbX,XbX⟩,⟨(R (R u87 Xhf 87) u88 88),(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),(R (R u87 Xhf 87) u88 88),(R (R u87 Xhf 87) u88 88)⟩,⟨Xhg,(zp false [17,20,51] [] 0 0 (by decide)),Xhg,Xhg⟩,(R XrT u88 88)⟩,⟨⟨XbY,(R (R (R XrU u60 60) u78 78) u124 124),XbY,XbY⟩,⟨(R u84 Xhh 84),(R XrV u16 16),(R u84 Xhh 84),(R u84 Xhh 84)⟩,⟨Xhi,(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),Xhi,Xhi⟩,(R u126 XrW 126)⟩,⟨⟨(R XbZ u91 91),(zp true [25,35,38] [] 0 0 (by decide)),(R XbZ u91 91),(R XbZ u91 91)⟩,⟨(R u113 Xhj 113),(R (zp false [5,17,63] [] 0 0 (by decide)) u64 64),(R u113 Xhj 113),(R u113 Xhj 113)⟩,XrX,XrY⟩,⟨⟨(R u49 Xca 49),(zp true [37,38,47] [] 0 0 (by decide)),(R u49 Xca 49),(R u49 Xca 49)⟩,⟨Xhk,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),Xhk,Xhk⟩,bk113.2.2.1.2.1,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨Xcb,(R (R Xsa u60 60) u124 124),Xcb,Xcb⟩,⟨(R u84 Xcc 84),(zp false [5,9] [40] 1 0 (by decide)),(R u84 Xcc 84),(R u84 Xcc 84)⟩,⟨Xhl,(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),Xhl,Xhl⟩,(R Xsb u86 86)⟩,⟨⟨Xcd,Xsc,Xcd,Xcd⟩,⟨XlD,(R (zp false [18,23] [40] 1 0 (by decide)) u88 88),XlD,XlD⟩,⟨Xhm,(zp false [17,33,53] [] 0 0 (by decide)),Xhm,Xhm⟩,(R u43 (R u27 Xsd 27) 43)⟩,⟨⟨XlE,(R (R (R Xse u60 60) u78 78) u124 124),XlE,XlE⟩,⟨(R u30 (R u22 XlF 22) 30),(zp false [3,20,39] [] 0 0 (by decide)),(R u30 (R u22 XlF 22) 30),(R u30 (R u22 XlF 22) 30)⟩,⟨Xhn,Xsf,Xhn,Xhn⟩,(zb 6 4 (by decide))⟩,⟨⟨Xce,(R (R Xsg u60 60) u124 124),Xce,Xce⟩,⟨Xho,(R Xsh u88 88),Xho,Xho⟩,bk49.1.2.1.2.2.1,Xsi⟩⟩,⟨⟨⟨Xcf,(R (R Xsj u60 60) u124 124),Xcf,Xcf⟩,⟨(R u22 XlG 22),(zp false [5,33] [46] 0 1 (by decide)),(R u22 XlG 22),(R u22 XlG 22)⟩,⟨Xhp,(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),Xhp,Xhp⟩,Xsk⟩,⟨⟨(R XlH u86 86),Xsl,(R XlH u86 86),(R XlH u86 86)⟩,⟨Xhq,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),Xhq,Xhq⟩,⟨Xhr,(R (zp false [20,23,54] [] 0 0 (by decide)) u88 88),Xhr,Xhr⟩,(R u126 (zu 61 1 [60,63,53] (by decide)) 126)⟩,⟨⟨Xcg,(zp true [14,31,47] [] 0 0 (by decide)),Xcg,Xcg⟩,⟨Xhs,(R Xsm u64 64),Xhs,Xhs⟩,⟨Xht,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Xht,Xht⟩,Xsn⟩,⟨⟨(R Xch u16 16),Xso,(R Xch u16 16),(R Xch u16 16)⟩,⟨XlI,(R (zp false [5,33,63] [] 0 0 (by decide)) u64 64),XlI,XlI⟩,bk49.2.1.1.2.2.2,(zb 54 5 (by decide))⟩⟩,⟨⟨⟨XlJ,(zp true [7,28,47] [] 0 0 (by decide)),XlJ,XlJ⟩,⟨(R u87 Xci 87),(zp false [9,53] [40] 1 0 (by decide)),(R u87 Xci 87),(R u87 Xci 87)⟩,⟨XlK,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),XlK,XlK⟩,(zu 55 1 [54,53,63] (by decide))⟩,⟨⟨(R u87 Xcj 87),(R Xsp u78 78),(R u87 Xcj 87),(R u87 Xcj 87)⟩,⟨(R u27 XlL 27),(R (R (zp false [23,63] [40] 1 0 (by decide)) u64 64) u88 88),(R u27 XlL 27),(R u27 XlL 27)⟩,⟨Xhu,(R (zp false [23,27,30] [] 0 0 (by decide)) u88 88),Xhu,Xhu⟩,(R Xsq u64 64)⟩,⟨⟨(R Xck u78 78),(zp true [25,28,31] [] 0 0 (by decide)),(R Xck u78 78),(R Xck u78 78)⟩,⟨Xhv,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Xhv,Xhv⟩,(R Xsr u16 16),Xss⟩,⟨⟨Xcl,(R (R Xst u60 60) u124 124),Xcl,Xcl⟩,⟨Xhw,(R Xsu u16 16),Xhw,Xhw⟩,(R (zl 51 0 [50,49,55,35,19] (by decide)) u20 20),Xsv⟩⟩,⟨⟨⟨Xcm,(R (R Xsw u60 60) u124 124),Xcm,Xcm⟩,⟨(R u22 XlM 22),(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),(R u22 XlM 22),(R u22 XlM 22)⟩,⟨Xhx,(R Xsx u88 88),Xhx,Xhx⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Xcn,(R (R (R Xsz u60 60) u78 78) u124 124),Xcn,Xcn⟩,⟨(R u30 XlN 30),(zp false [3,5,53] [] 0 0 (by decide)),(R u30 XlN 30),(R u30 XlN 30)⟩,⟨Xhy,(R XsA u88 88),Xhy,Xhy⟩,(R u126 XsB 126)⟩,⟨⟨(R Xco u16 16),(zp true [25,38,47] [] 0 0 (by decide)),(R Xco u16 16),(R Xco u16 16)⟩,⟨XlO,(R (zp false [5,18,63] [] 0 0 (by decide)) u64 64),XlO,XlO⟩,bk113.1.1.1.2.1,XsC⟩,⟨⟨(R u113 Xcp 113),(R (R XsD u60 60) u124 124),(R u113 Xcp 113),(R u113 Xcp 113)⟩,⟨XlP,(zp false [9,17,24] [] 0 0 (by decide)),XlP,XlP⟩,bk113.2.2.2.1.1,(R XsF u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Xcq 1),(zp true [25,28] [16] 1 0 (by decide)),(R u1 Xcq 1),(R u1 Xcq 1)⟩,⟨(R Xcr u86 86),XsG,(R Xcr u86 86),(R Xcr u86 86)⟩,⟨Xhz,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),Xhz,Xhz⟩,XsH⟩,⟨⟨Xcs,(R (R (R XsI u60 60) u78 78) u124 124),Xcs,Xcs⟩,⟨XhA,(zp false [17,20] [46] 0 1 (by decide)),XhA,XhA⟩,⟨XhB,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),XhB,XhB⟩,XsJ⟩,⟨⟨Xct,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Xct,Xct⟩,⟨XhC,(zp false [3,9,39] [] 0 0 (by decide)),XhC,XhC⟩,⟨XlQ,(R (R (zp false [23,51,63] [] 0 0 (by decide)) u64 64) u88 88),XlQ,XlQ⟩,(zb 0 1 (by decide))⟩,⟨⟨XlR,(R (R XsK u60 60) u124 124),XlR,XlR⟩,⟨XhD,(zp false [5,20,33] [] 0 0 (by decide)),XhD,XhD⟩,bk113.1.1.2.1.2.2,XsL⟩⟩,⟨⟨⟨Xcu,(R (R XsM u60 60) u124 124),Xcu,Xcu⟩,⟨(R (R u84 Xcv 84) u88 88),(zp false [5,17] [46] 0 1 (by decide)),(R (R u84 Xcv 84) u88 88),(R (R u84 Xcv 84) u88 88)⟩,⟨XhE,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),XhE,XhE⟩,(R (zl 54 0 [55,50,62,38,22] (by decide)) u23 23)⟩,⟨⟨XlS,(zp true [11,31,35] [] 0 0 (by decide)),XlS,XlS⟩,⟨XlT,(zp false [20,27] [40] 1 0 (by decide)),XlT,XlT⟩,⟨XhF,(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),XhF,XhF⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R Xcw u88 88),(zp true [14,25,47] [] 0 0 (by decide)),(R Xcw u88 88),(R Xcw u88 88)⟩,⟨(R u30 (R u22 XlU 22) 30),(zp false [3,27,39] [] 0 0 (by decide)),(R u30 (R u22 XlU 22) 30),(R u30 (R u22 XlU 22) 30)⟩,⟨XhG,(zp false [30,53,54] [] 0 0 (by decide)),XhG,XhG⟩,XsO⟩,⟨⟨Xcx,(R (R XsP u60 60) u124 124),Xcx,Xcx⟩,⟨XlV,(R (R XsQ u64 64) u88 88),XlV,XlV⟩,bk113.1.2.2.1.2.1,XsS⟩⟩,⟨⟨⟨Xcy,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Xcy,Xcy⟩,⟨(R u30 (R u22 XlW 22) 30),(R (zp false [5,63] [40] 1 0 (by decide)) u64 64),(R u30 (R u22 XlW 22) 30),(R u30 (R u22 XlW 22) 30)⟩,⟨XhH,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),XhH,XhH⟩,(zu 55 0 [54,51,39] (by decide))⟩,⟨⟨Xcz,(R (R XsT u60 60) u124 124),Xcz,Xcz⟩,⟨XhI,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),XhI,XhI⟩,⟨XhJ,(zp false [20,33,53] [] 0 0 (by decide)),XhJ,XhJ⟩,(R u126 XsU 126)⟩,⟨⟨XcA,(R (R XsV u60 60) u124 124),XcA,XcA⟩,⟨(R u87 XhK 87),(zp false [5,9,24] [] 0 0 (by decide)),(R u87 XhK 87),(R u87 XhK 87)⟩,(R u126 bk109.2.1.2.1.2 126),XsX⟩,⟨⟨XlX,(R (R XsY u60 60) u124 124),XlX,XlX⟩,⟨XhL,(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),XhL,XhL⟩,bk113.2.1.2.2.1,XsZ⟩⟩,⟨⟨⟨XcB,Xta,XcB,XcB⟩,⟨(R u87 XcC 87),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u87 XcC 87),(R u87 XcC 87)⟩,⟨XhM,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),XhM,XhM⟩,Xtb⟩,⟨⟨(R u87 XcD 87),(R (zp true [13,25,55] [] 0 0 (by decide)) u78 78),(R u87 XcD 87),(R u87 XcD 87)⟩,⟨(R u27 XhN 27),(zp false [27,53] [40] 1 0 (by decide)),(R u27 XhN 27),(R u27 XhN 27)⟩,⟨XhO,(R (R Xtc u64 64) u88 88),XhO,XhO⟩,Xtd⟩,⟨⟨(R u43 (R u27 XcE 27) 43),(zp true [25,31,35] [] 0 0 (by decide)),(R u43 (R u27 XcE 27) 43),(R u43 (R u27 XcE 27) 43)⟩,⟨(R (R XhP u88 88) u94 94),(zp false [5,17,24] [] 0 0 (by decide)),(R (R XhP u88 88) u94 94),(R (R XhP u88 88) u94 94)⟩,(zu 47 1 [45,63,15] (by decide)),Xte⟩,⟨⟨(R XcF u78 78),(zp true [35,37,47] [] 0 0 (by decide)),(R XcF u78 78),(R XcF u78 78)⟩,⟨XhQ,(R (zp false [6,23,53] [] 0 0 (by decide)) u88 88),XhQ,XhQ⟩,Xtf,(R (R Xtg u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨XcG,(R (R Xth u60 60) u124 124),XcG,XcG⟩,⟨(R u87 (R u84 XcH 84) 87),Xti,(R u87 (R u84 XcH 84) 87),(R u87 (R u84 XcH 84) 87)⟩,⟨XhR,(R Xtj u88 88),XhR,XhR⟩,(R u126 Xtk 126)⟩,⟨⟨XcI,Xtl,XcI,XcI⟩,⟨(R XlY u91 91),(zp false [17,30] [46] 0 1 (by decide)),(R XlY u91 91),(R XlY u91 91)⟩,⟨(R u45 XhS 45),(zp false [17,24,27] [] 0 0 (by decide)),(R u45 XhS 45),(R u45 XhS 45)⟩,(R u126 Xtm 126)⟩,⟨⟨(R XcJ u16 16),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R XcJ u16 16),(R XcJ u16 16)⟩,⟨(R XhT u94 94),(zp false [3,17,20] [] 0 0 (by decide)),(R XhT u94 94),(R XhT u94 94)⟩,⟨(R u45 XhU 45),(R (R (zp false [23,54,63] [] 0 0 (by decide)) u64 64) u88 88),(R u45 XhU 45),(R u45 XhU 45)⟩,XeX⟩,⟨⟨XcK,(zp true [28,31,47] [] 0 0 (by decide)),XcK,XcK⟩,⟨XhV,(zp false [5,20,54] [] 0 0 (by decide)),XhV,XhV⟩,bk113.1.2.1.1.1,Xto⟩⟩,⟨⟨⟨XlZ,(zp true [38,62] [32] 0 1 (by decide)),XlZ,XlZ⟩,⟨(R (R u84 XcL 84) u88 88),(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),(R (R u84 XcL 84) u88 88),(R (R u84 XcL 84) u88 88)⟩,⟨XhW,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),XhW,XhW⟩,(R u87 Xtp 87)⟩,⟨⟨(R u22 Xma 22),(zp true [11,31,55] [] 0 0 (by decide)),(R u22 Xma 22),(R u22 Xma 22)⟩,⟨Xmb,(zp false [20,39] [40] 1 0 (by decide)),Xmb,Xmb⟩,⟨XhX,(R (R Xtq u64 64) u88 88),XhX,XhX⟩,(R u126 bk109.2.2.1.2.2.2 126)⟩,⟨⟨Xmc,Xts,Xmc,Xmc⟩,⟨(R u27 XhY 27),(zp false [3,39,53] [] 0 0 (by decide)),(R u27 XhY 27),(R u27 XhY 27)⟩,⟨XhZ,(zp false [39,51,54] [] 0 0 (by decide)),XhZ,XhZ⟩,Xtt⟩,⟨⟨XcM,Xtu,XcM,XcM⟩,⟨Xmd,(zp false [5,27,30] [] 0 0 (by decide)),Xmd,Xmd⟩,bk113.1.2.2.2.1,Xtw⟩⟩,⟨⟨⟨XcN,(zp true [7,14,31] [] 0 0 (by decide)),XcN,XcN⟩,⟨(R u30 (R u22 Xme 22) 30),(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),(R u30 (R u22 Xme 22) 30),(R u30 (R u22 Xme 22) 30)⟩,⟨Xia,(R (R Xtx u16 16) u88 88),Xia,Xia⟩,(zu 55 0 [53,51,23] (by decide))⟩,⟨⟨(R Xmf u23 23),(R Xty u78 78),(R Xmf u23 23),(R Xmf u23 23)⟩,⟨(R Xib u94 94),(R (zp false [23,39] [46] 0 1 (by decide)) u88 88),(R Xib u94 94),(R Xib u94 94)⟩,⟨Xic,(zp false [20,53,57] [] 0 0 (by decide)),Xic,Xic⟩,(R u126 (R Xtz u94 94) 126)⟩,⟨⟨XcO,XtA,XcO,XcO⟩,⟨(R Xid u91 91),(zp false [5,9,57] [] 0 0 (by decide)),(R Xid u91 91),(R Xid u91 91)⟩,(R u45 bk43.2.2.1.1.2.1 45),(zb 18 3 (by decide))⟩,⟨⟨XcP,XtC,XcP,XcP⟩,⟨Xie,(R (zp false [5,54,63] [] 0 0 (by decide)) u64 64),Xie,Xie⟩,bk113.2.1.1.2.1,(zb 57 5 (by decide))⟩⟩,⟨⟨⟨(R XcQ u20 20),(R (R XtE u60 60) u124 124),(R XcQ u20 20),(R XcQ u20 20)⟩,⟨(R (R u87 Xif 87) u88 88),(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),(R (R u87 Xif 87) u88 88),(R (R u87 Xif 87) u88 88)⟩,⟨Xig,(zp false [17,20,24] [] 0 0 (by decide)),Xig,Xig⟩,(R XtF u88 88)⟩,⟨⟨(R u87 XcR 87),(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),(R u87 XcR 87),(R u87 XcR 87)⟩,⟨(R u84 Xih 84),(zp false [39,54] [40] 1 0 (by decide)),(R u84 Xih 84),(R u84 Xih 84)⟩,⟨Xii,(R XtG u88 88),Xii,Xii⟩,XtH⟩,⟨⟨XcS,(zp true [25,31,47] [] 0 0 (by decide)),XcS,XcS⟩,⟨(R u49 Xij 49),(zp false [5,17,51] [] 0 0 (by decide)),(R u49 Xij 49),(R u49 Xij 49)⟩,XtI,(zb 33 0 (by decide))⟩,⟨⟨Xmg,(R (R XtJ u60 60) u124 124),Xmg,Xmg⟩,⟨Xmh,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Xmh,Xmh⟩,(R XtK u124 124),(R (zp true [13,25] [16] 1 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨XcT,XtL,XcT,XcT⟩,⟨(R u84 XcU 84),(zp false [3,20] [40] 1 0 (by decide)),(R u84 XcU 84),(R u84 XcU 84)⟩,⟨Xmi,(zp false [9,24,57] [] 0 0 (by decide)),Xmi,Xmi⟩,(zu 53 1 [55,49,37] (by decide))⟩,⟨⟨XcV,XtM,XcV,XcV⟩,⟨(R Xik u91 91),(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),(R Xik u91 91),(R Xik u91 91)⟩,⟨(R u109 Xil 109),XtN,(R u109 Xil 109),(R u109 Xil 109)⟩,(R u126 XtO 126)⟩,⟨⟨XcW,(R (R (R XtP u60 60) u78 78) u124 124),XcW,XcW⟩,⟨Xim,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),Xim,Xim⟩,⟨Xin,(zp false [27,39,51] [] 0 0 (by decide)),Xin,Xin⟩,(zb 3 5 (by decide))⟩,⟨⟨XcX,(zp true [28,35,41] [] 0 0 (by decide)),XcX,XcX⟩,⟨Xio,(R (zp false [5,23,27] [] 0 0 (by decide)) u88 88),Xio,Xio⟩,bk113.1.1.1.1.1,XtQ⟩⟩,⟨⟨⟨XcY,(R (R XtR u60 60) u124 124),XcY,XcY⟩,⟨(R XcZ u86 86),(zp false [5,30] [40] 1 0 (by decide)),(R XcZ u86 86),(R XcZ u86 86)⟩,⟨Xip,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),Xip,Xip⟩,(R u87 XtS 87)⟩,⟨⟨Xda,(zp true [11,38,41] [] 0 0 (by decide)),Xda,Xda⟩,⟨Xmj,(zp false [20,54] [46] 0 1 (by decide)),Xmj,Xmj⟩,⟨Xiq,(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),Xiq,Xiq⟩,bk109.2.2.1.2.2.1⟩,⟨⟨Xmk,XtU,Xmk,Xmk⟩,⟨Xir,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),Xir,Xir⟩,⟨Xis,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Xis,Xis⟩,XtV⟩,⟨⟨(R u30 Xdb 30),(zp true [31,35,38] [] 0 0 (by decide)),(R u30 Xdb 30),(R u30 Xdb 30)⟩,⟨Xml,(zp false [5,30,39] [] 0 0 (by decide)),Xml,Xml⟩,bk113.1.2.1.2.1,(zb 54 1 (by decide))⟩⟩,⟨⟨⟨Xmm,(zp true [7,25,37] [] 0 0 (by decide)),Xmm,Xmm⟩,⟨(R u30 (R u22 Xmn 22) 30),(zp false [9,20] [40] 1 0 (by decide)),(R u30 (R u22 Xmn 22) 30),(R u30 (R u22 Xmn 22) 30)⟩,⟨Xit,(R (R XtX u16 16) u88 88),Xit,Xit⟩,(R (zl 55 0 [54,51,63,39,23] (by decide)) u64 64)⟩,⟨⟨Xdc,(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),Xdc,Xdc⟩,⟨(R u27 Xmo 27),(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),(R u27 Xmo 27),(R u27 Xmo 27)⟩,⟨Xiu,(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),Xiu,Xiu⟩,(R XtY u64 64)⟩,⟨⟨Xdd,XtZ,Xdd,Xdd⟩,⟨(R u30 Xiv 30),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R u30 Xiv 30),(R u30 Xiv 30)⟩,(R u109 bk107.2.2.1.1.2.1 109),Xub⟩,⟨⟨Xde,(R (R Xuc u60 60) u124 124),Xde,Xde⟩,⟨Xiw,(R Xud u16 16),Xiw,Xiw⟩,Xue,Xuf⟩⟩,⟨⟨⟨(R u84 Xdf 84),(R (R Xug u60 60) u124 124),(R u84 Xdf 84),(R u84 Xdf 84)⟩,⟨(R (R u87 Xix 87) u88 88),(R (zp false [15,33] [46] 0 1 (by decide)) u16 16),(R (R u87 Xix 87) u88 88),(R (R u87 Xix 87) u88 88)⟩,⟨Xiy,(zp false [17,20,53] [] 0 0 (by decide)),Xiy,Xiy⟩,(zs 56 (by decide))⟩,⟨⟨Xdg,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Xdg,Xdg⟩,⟨(R (R Xiz u91 91) u124 124),(zp false [3,5,20] [] 0 0 (by decide)),(R (R Xiz u91 91) u124 124),(R (R Xiz u91 91) u124 124)⟩,⟨XiA,(R (R Xuh u64 64) u88 88),XiA,XiA⟩,Xui⟩,⟨⟨Xdh,(zp true [25,35,47] [] 0 0 (by decide)),Xdh,Xdh⟩,⟨XiB,(zp false [5,18,20] [] 0 0 (by decide)),XiB,XiB⟩,Xuj,(zb 34 5 (by decide))⟩,⟨⟨(R u49 Xdi 49),(zp true [37,38,55] [] 0 0 (by decide)),(R u49 Xdi 49),(R u49 Xdi 49)⟩,⟨Xmp,(R Xuk u16 16),Xmp,Xmp⟩,bk113.2.2.1.1.2.2,(R (zp true [13,38] [16] 0 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨Xdj,(zp true [31,62] [32] 0 1 (by decide)),Xdj,Xdj⟩,⟨(R u84 Xdk 84),(zp false [5,9] [46] 0 1 (by decide)),(R u84 Xdk 84),(R u84 Xdk 84)⟩,⟨XiC,Xul,XiC,XiC⟩,Xum⟩,⟨⟨Xdl,Xun,Xdl,Xdl⟩,⟨Xmq,(zp false [18,53] [40] 1 0 (by decide)),Xmq,Xmq⟩,⟨XiD,(zp false [17,39,53] [] 0 0 (by decide)),XiD,XiD⟩,bk107.2.2.2.1.1⟩,⟨⟨Xdm,Xup,Xdm,Xdm⟩,⟨(R u30 XiE 30),(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),(R u30 XiE 30),(R u30 XiE 30)⟩,⟨XiF,Xuq,XiF,XiF⟩,(zb 6 5 (by decide))⟩,⟨⟨Xdn,(zp true [28,38,47] [] 0 0 (by decide)),Xdn,Xdn⟩,⟨XiG,(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),XiG,XiG⟩,bk49.1.2.2.1.2.2,Xur⟩⟩,⟨⟨⟨Xdo,(R Xus u78 78),Xdo,Xdo⟩,⟨(R u22 Xmr 22),(zp false [5,39] [46] 0 1 (by decide)),(R u22 Xmr 22),(R u22 Xmr 22)⟩,⟨XiH,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),XiH,XiH⟩,Xut⟩,⟨⟨(R (R Xdp u78 78) u86 86),(R (R Xuu u60 60) u124 124),(R (R Xdp u78 78) u86 86),(R (R Xdp u78 78) u86 86)⟩,⟨XiI,(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),XiI,XiI⟩,⟨XiJ,(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),XiJ,XiJ⟩,(R u126 Xuv 126)⟩,⟨⟨Xdq,(R (R Xuw u60 60) u124 124),Xdq,Xdq⟩,⟨XiK,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),XiK,XiK⟩,⟨XiL,(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),XiL,XiL⟩,Xux⟩,⟨⟨(R Xdr u16 16),(R (R Xuy u60 60) u124 124),(R Xdr u16 16),(R Xdr u16 16)⟩,⟨Xms,(zp false [5,39,53] [] 0 0 (by decide)),Xms,Xms⟩,bk49.2.1.1.2.1,Xuz⟩⟩,⟨⟨⟨Xds,(R (R XuA u60 60) u124 124),Xds,Xds⟩,⟨(R u87 Xdt 87),(zp false [9,57] [40] 1 0 (by decide)),(R u87 Xdt 87),(R u87 Xdt 87)⟩,⟨XiM,(R XuB u16 16),XiM,XiM⟩,XuC⟩,⟨⟨Xdu,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Xdu,Xdu⟩,⟨(R u27 XiN 27),(R (R (zp false [23,63] [46] 0 1 (by decide)) u64 64) u88 88),(R u27 XiN 27),(R u27 XiN 27)⟩,⟨(R u107 XiO 107),(R XuD u88 88),(R u107 XiO 107),(R u107 XiO 107)⟩,XuE⟩,⟨⟨(R Xdv u78 78),XuF,(R Xdv u78 78),(R Xdv u78 78)⟩,⟨XiP,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),XiP,XiP⟩,(R (R XuG u16 16) u64 64),(zb 27 3 (by decide))⟩,⟨⟨Xdw,(zp true [31,47,62] [] 0 0 (by decide)),Xdw,Xdw⟩,⟨Xmt,(R (R XuH u16 16) u64 64),Xmt,Xmt⟩,(R (R (zl 51 0 [50,49,59,35,19] (by decide)) u20 20) u60 60),XuI⟩⟩,⟨⟨⟨(R u84 Xdx 84),(R (R XuJ u60 60) u124 124),(R u84 Xdx 84),(R u84 Xdx 84)⟩,⟨XiQ,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),XiQ,XiQ⟩,⟨XiR,(R XuK u88 88),XiR,XiR⟩,bk113.2.2.2.2.2.1⟩,⟨⟨Xdy,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Xdy,Xdy⟩,⟨XiS,(R XuL u64 64),XiS,XiS⟩,⟨XiT,(R XuM u88 88),XiT,XiT⟩,(R u126 XuN 126)⟩,⟨⟨(R Xdz u16 16),(R (R XuO u60 60) u124 124),(R Xdz u16 16),(R Xdz u16 16)⟩,⟨Xmu,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),Xmu,Xmu⟩,bk113.1.1.1.2.2.1,XuP⟩,⟨⟨(R u113 XdA 113),(R (R XuQ u60 60) u124 124),(R u113 XdA 113),(R u113 XdA 113)⟩,⟨Xmv,XuR,Xmv,Xmv⟩,bk113.2.2.1.2.2.2,(zp true [14,31] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨XdB,(zp true [25,28] [32] 0 1 (by decide)),XdB,XdB⟩,⟨XdC,(R (R XuT u60 60) u124 124),XdC,XdC⟩,⟨Xmw,(zp false [9,20,53] [] 0 0 (by decide)),Xmw,Xmw⟩,XuU⟩,⟨⟨(R u84 XdD 84),(zp true [11,14,31] [] 0 0 (by decide)),(R u84 XdD 84),(R u84 XdD 84)⟩,⟨XiU,(R (zp false [17,23] [40] 0 0 (by decide)) u88 88),XiU,XiU⟩,⟨XiV,(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),XiV,XiV⟩,(R (R XuV u60 60) u62 62)⟩,⟨⟨(R Xmx u16 16),(R (R (R XuW u60 60) u78 78) u124 124),(R Xmx u16 16),(R Xmx u16 16)⟩,⟨Xmy,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Xmy,Xmy⟩,⟨XiW,(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),XiW,XiW⟩,XlC⟩,⟨⟨XdE,(zp true [25,47,62] [] 0 0 (by decide)),XdE,XdE⟩,⟨XiX,(zp false [5,20,39] [] 0 0 (by decide)),XiX,XiX⟩,bk113.1.1.2.2.1,XuY⟩⟩,⟨⟨⟨XdF,XuZ,XdF,XdF⟩,⟨(R (R u84 XdG 84) u88 88),(zp false [5,18] [40] 1 0 (by decide)),(R (R u84 XdG 84) u88 88),(R (R u84 XdG 84) u88 88)⟩,⟨XiY,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),XiY,XiY⟩,(R u87 Xva 87)⟩,⟨⟨(R u22 Xmz 22),(zp true [11,31,37] [] 0 0 (by decide)),(R u22 Xmz 22),(R u22 Xmz 22)⟩,⟨(R u30 XiZ 30),(zp false [20,30] [40] 1 0 (by decide)),(R u30 XiZ 30),(R u30 XiZ 30)⟩,⟨Xja,(R Xvb u64 64),Xja,Xja⟩,(R u126 bk109.2.2.2.1.2.2 126)⟩,⟨⟨(R XdH u88 88),(R (R Xvd u60 60) u124 124),(R XdH u88 88),(R XdH u88 88)⟩,⟨Xjb,(zp false [3,30,39] [] 0 0 (by decide)),Xjb,Xjb⟩,⟨Xjc,(R (zp false [30,57,63] [] 0 0 (by decide)) u64 64),Xjc,Xjc⟩,Xve⟩,⟨⟨XdI,Xvf,XdI,XdI⟩,⟨Xjd,(zp false [5,24,27] [] 0 0 (by decide)),Xjd,Xjd⟩,bk113.1.2.1.2.2.2,Xvh⟩⟩,⟨⟨⟨XdJ,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),XdJ,XdJ⟩,⟨(R u30 (R u22 XmA 22) 30),(R (zp false [5,63] [46] 0 1 (by decide)) u64 64),(R u30 (R u22 XmA 22) 30),(R u30 (R u22 XmA 22) 30)⟩,⟨Xje,(R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64),Xje,Xje⟩,Xvi⟩,⟨⟨(R XmB u23 23),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R XmB u23 23),(R XmB u23 23)⟩,⟨Xjf,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),Xjf,Xjf⟩,⟨Xjg,(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),Xjg,Xjg⟩,(R u126 Xvj 126)⟩,⟨⟨XmC,(zp true [14,38,47] [] 0 0 (by decide)),XmC,XmC⟩,⟨(R u87 Xjh 87),(zp false [5,9,27] [] 0 0 (by decide)),(R u87 Xjh 87),(R u87 Xjh 87)⟩,(R u45 bk43.2.2.1.2.1.2 45),(zb 17 4 (by decide))⟩,⟨⟨XdK,(zp true [31,37,62] [] 0 0 (by decide)),XdK,XdK⟩,⟨Xji,(zp false [5,53,54] [] 0 0 (by decide)),Xji,Xji⟩,bk113.2.1.2.1.2.1,(zb 57 1 (by decide))⟩⟩,⟨⟨⟨(R XdL u20 20),Xvl,(R XdL u20 20),(R XdL u20 20)⟩,⟨(R u87 XdM 87),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R u87 XdM 87),(R u87 XdM 87)⟩,⟨Xjj,(R (R Xvm u16 16) u64 64),Xjj,Xjj⟩,(zu 55 1 [53,63,39] (by decide))⟩,⟨⟨(R u87 XdN 87),(R (R (R Xvn u60 60) u78 78) u124 124),(R u87 XdN 87),(R u87 XdN 87)⟩,⟨(R u27 Xjk 27),(zp false [27,54] [46] 0 1 (by decide)),(R u27 Xjk 27),(R u27 Xjk 27)⟩,⟨Xjl,(R Xvo u88 88),Xjl,Xjl⟩,Xvp⟩,⟨⟨(R u43 (R u27 XdO 27) 43),(zp true [25,31,37] [] 0 0 (by decide)),(R u43 (R u27 XdO 27) 43),(R u43 (R u27 XdO 27) 43)⟩,⟨(R Xjm u88 88),(zp false [5,17,27] [] 0 0 (by decide)),(R Xjm u88 88),(R Xjm u88 88)⟩,(zu 47 1 [43,39,15] (by decide)),(zb 31 4 (by decide))⟩,⟨⟨(R XdP u78 78),(zp true [35,37,55] [] 0 0 (by decide)),(R XdP u78 78),(R XdP u78 78)⟩,⟨Xjn,(R (zp false [6,23,57] [] 0 0 (by decide)) u88 88),Xjn,Xjn⟩,(R u84 (zu 51 1 [49,55,19] (by decide)) 84),Xvq⟩⟩⟩,⟨⟨⟨⟨XdQ,(R (R Xvr u60 60) u124 124),XdQ,XdQ⟩,⟨(R u84 XmD 84),(R (R Xvs u60 60) u124 124),(R u84 XmD 84),(R u84 XmD 84)⟩,⟨Xjo,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),Xjo,Xjo⟩,(zu 53 1 [52,55,37] (by decide))⟩,⟨⟨XmE,Xvt,XmE,XmE⟩,⟨(R Xjp u91 91),(zp false [17,39] [46] 0 1 (by decide)),(R Xjp u91 91),(R Xjp u91 91)⟩,⟨(R u109 Xjq 109),(zp false [17,24,57] [] 0 0 (by decide)),(R u109 Xjq 109),(R u109 Xjq 109)⟩,(R u126 Xvu 126)⟩,⟨⟨XdR,(R Xvv u78 78),XdR,XdR⟩,⟨(R Xjr u94 94),(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),(R Xjr u94 94),(R Xjr u94 94)⟩,⟨XmF,(R (R Xvw u64 64) u88 88),XmF,XmF⟩,XgO⟩,⟨⟨XdS,(R (R Xvx u60 60) u124 124),XdS,XdS⟩,⟨Xjs,(zp false [5,20,57] [] 0 0 (by decide)),Xjs,Xjs⟩,bk113.1.1.2.2.2.2,Xvz⟩⟩,⟨⟨⟨XdT,XvA,XdT,XdT⟩,⟨(R u87 XdU 87),(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),(R u87 XdU 87),(R u87 XdU 87)⟩,⟨Xjt,(R (R (zp false [15,17,63] [] 0 0 (by decide)) u16 16) u64 64),Xjt,Xjt⟩,(R u87 XvB 87)⟩,⟨⟨(R u22 XmG 22),(R (R XvC u60 60) u124 124),(R u22 XmG 22),(R u22 XmG 22)⟩,⟨(R u30 Xju 30),(zp false [20,39] [46] 0 1 (by decide)),(R u30 Xju 30),(R u30 Xju 30)⟩,⟨Xjv,(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),Xjv,Xjv⟩,bk109.2.2.2.2.2.2⟩,⟨⟨XdV,(R (R XvE u60 60) u124 124),XdV,XdV⟩,⟨Xjw,(zp false [3,39,54] [] 0 0 (by decide)),Xjw,Xjw⟩,⟨Xjx,(zp false [39,51,57] [] 0 0 (by decide)),Xjx,Xjx⟩,XvF⟩,⟨⟨XdW,(R (R XvG u60 60) u124 124),XdW,XdW⟩,⟨XmH,(zp false [5,27,53] [] 0 0 (by decide)),XmH,XmH⟩,bk113.1.2.2.1.2.2,XvI⟩⟩,⟨⟨⟨XmI,XvJ,XmI,XmI⟩,⟨(R u30 (R u22 XmJ 22) 30),(zp false [6,27] [46] 0 1 (by decide)),(R u30 (R u22 XmJ 22) 30),(R u30 (R u22 XmJ 22) 30)⟩,⟨Xjy,(R (R XvK u16 16) u88 88),Xjy,Xjy⟩,(zu 55 0 [53,39,23] (by decide))⟩,⟨⟨XdX,(R XvL u78 78),XdX,XdX⟩,⟨(R Xjz u94 94),(R (zp false [23,51] [40] 1 0 (by decide)) u88 88),(R Xjz u94 94),(R Xjz u94 94)⟩,⟨XjA,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),XjA,XjA⟩,(R u126 (R XvM u94 94) 126)⟩,⟨⟨XdY,(R (R XvN u60 60) u124 124),XdY,XdY⟩,⟨XjB,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),XjB,XjB⟩,(R u109 bk107.2.2.1.2.1.2 109),(zb 18 4 (by decide))⟩,⟨⟨XdZ,(R (R XvP u60 60) u124 124),XdZ,XdZ⟩,⟨XjC,(R (zp false [5,57,63] [] 0 0 (by decide)) u64 64),XjC,XjC⟩,bk113.2.1.1.1.2.2,XvR⟩⟩,⟨⟨⟨Xea,(R (R XvS u60 60) u124 124),Xea,Xea⟩,⟨(R (R u87 XjD 87) u88 88),(R (zp false [15,27] [46] 0 1 (by decide)) u16 16),(R (R u87 XjD 87) u88 88),(R (R u87 XjD 87) u88 88)⟩,⟨XjE,(zp false [17,20,27] [] 0 0 (by decide)),XjE,XjE⟩,(R XvT u88 88)⟩,⟨⟨Xeb,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Xeb,Xeb⟩,⟨XjF,(zp false [53,57] [40] 1 0 (by decide)),XjF,XjF⟩,⟨XjG,(R (R XvU u64 64) u88 88),XjG,XjG⟩,(R u126 XvV 126)⟩,⟨⟨Xec,(zp true [25,31,55] [] 0 0 (by decide)),Xec,Xec⟩,⟨(R u113 XjH 113),(zp false [5,17,53] [] 0 0 (by decide)),(R u113 XjH 113),(R u113 XjH 113)⟩,XvW,(zb 33 1 (by decide))⟩,⟨⟨(R Xed u78 78),(zp true [35,47,55] [] 0 0 (by decide)),(R Xed u78 78),(R Xed u78 78)⟩,⟨XmK,(R (R XvX u16 16) u88 88),XmK,XmK⟩,bk49.2.2.1.1.2.2,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨Xee,(zp true [31,47] [32] 0 1 (by decide)),Xee,Xee⟩,⟨(R u84 Xef 84),(R (zp false [3,23] [40] 0 0 (by decide)) u88 88),(R u84 Xef 84),(R u84 Xef 84)⟩,⟨XjI,(R XvY u64 64),XjI,XjI⟩,(R u126 XvZ 126)⟩,⟨⟨XmL,(zp true [11,25,47] [] 0 0 (by decide)),XmL,XmL⟩,⟨XjJ,(R Xwa u64 64),XjJ,XjJ⟩,⟨XjK,(zp false [17,30,53] [] 0 0 (by decide)),XjK,XjK⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨Xeg,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Xeg,Xeg⟩,⟨(R u30 (R u22 XmM 22) 30),(zp false [3,18,39] [] 0 0 (by decide)),(R u30 (R u22 XmM 22) 30),(R u30 (R u22 XmM 22) 30)⟩,⟨XjL,(zp false [27,39,53] [] 0 0 (by decide)),XjL,XjL⟩,Xwb⟩,⟨⟨Xeh,(zp true [28,35,47] [] 0 0 (by decide)),Xeh,Xeh⟩,⟨XjM,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),XjM,XjM⟩,(R u113 Xwc 113),Xwd⟩⟩,⟨⟨⟨Xei,(R (R Xwe u60 60) u124 124),Xei,Xei⟩,⟨(R u22 XmN 22),(zp false [5,30] [46] 0 1 (by decide)),(R u22 XmN 22),(R u22 XmN 22)⟩,⟨XjN,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),XjN,XjN⟩,(R u87 Xwf 87)⟩,⟨⟨(R (R Xej u78 78) u86 86),(zp true [11,38,47] [] 0 0 (by decide)),(R (R Xej u78 78) u86 86),(R (R Xej u78 78) u86 86)⟩,⟨XjO,(zp false [20,57] [40] 1 0 (by decide)),XjO,XjO⟩,⟨XjP,(R Xwg u88 88),XjP,XjP⟩,bk109.2.2.1.2.1⟩,⟨⟨Xek,(zp true [14,31,38] [] 0 0 (by decide)),Xek,Xek⟩,⟨(R u27 XjQ 27),Xwi,(R u27 XjQ 27),(R u27 XjQ 27)⟩,⟨XjR,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),XjR,XjR⟩,Xwj⟩,⟨⟨(R Xel u16 16),Xwk,(R Xel u16 16),(R Xel u16 16)⟩,⟨XmO,(zp false [5,30,53] [] 0 0 (by decide)),XmO,XmO⟩,(zs 50 (by decide)),Xwl⟩⟩,⟨⟨⟨XmP,(zp true [7,25,47] [] 0 0 (by decide)),XmP,XmP⟩,⟨(R u22 XmQ 22),(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),(R u22 XmQ 22),(R u22 XmQ 22)⟩,⟨XjS,(R (R Xwm u16 16) u88 88),XjS,XjS⟩,(R Xwn u64 64)⟩,⟨⟨(R u87 Xem 87),(R (R (R Xwo u60 60) u78 78) u124 124),(R u87 Xem 87),(R u87 Xem 87)⟩,⟨(R u27 XmR 27),(R (zp false [23,57] [40] 1 0 (by decide)) u88 88),(R u27 XmR 27),(R u27 XmR 27)⟩,⟨XjT,(R (zp false [23,24,54] [] 0 0 (by decide)) u88 88),XjT,XjT⟩,(R Xwp u64 64)⟩,⟨⟨(R Xen u78 78),(R (R Xwq u60 60) u124 124),(R Xen u78 78),(R Xen u78 78)⟩,⟨(R (R XjU u16 16) u64 64),(R Xwr u16 16),(R (R XjU u16 16) u64 64),(R (R XjU u16 16) u64 64)⟩,Xws,Xwt⟩,⟨⟨Xeo,(zp true [31,41,62] [] 0 0 (by decide)),Xeo,Xeo⟩,⟨XjV,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),XjV,XjV⟩,Xwu,Xwv⟩⟩,⟨⟨⟨XmS,(R (R Xww u60 60) u124 124),XmS,XmS⟩,⟨(R u22 XmT 22),(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),(R u22 XmT 22),(R u22 XmT 22)⟩,⟨XjW,(zp false [17,20,54] [] 0 0 (by decide)),XjW,XjW⟩,bk49.2.2.2.1.1⟩,⟨⟨Xep,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Xep,Xep⟩,⟨XjX,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),XjX,XjX⟩,⟨XjY,(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),XjY,XjY⟩,Xwy⟩,⟨⟨Xeq,(R (R Xwz u60 60) u124 124),Xeq,Xeq⟩,⟨XjZ,(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),XjZ,XjZ⟩,bk49.1.1.1.1.2.2,XwB⟩,⟨⟨(R u113 Xer 113),(R (R XwC u60 60) u124 124),(R u113 Xer 113),(R u113 Xer 113)⟩,⟨XmU,(R (R XwD u16 16) u64 64),XmU,XmU⟩,bk113.2.2.1.1.2.1,(R (R (R XwE u60 60) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨Xes,XwF,Xes,Xes⟩,⟨(R u84 Xet 84),(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),(R u84 Xet 84),(R u84 Xet 84)⟩,⟨Xka,(zp false [9,39,54] [] 0 0 (by decide)),Xka,Xka⟩,XwG⟩,⟨⟨Xeu,XwH,Xeu,Xeu⟩,⟨(R u30 Xkb 30),(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),(R u30 Xkb 30),(R u30 Xkb 30)⟩,⟨Xkc,(zp false [17,39,57] [] 0 0 (by decide)),Xkc,Xkc⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Xev,(zp true [14,25,31] [] 0 0 (by decide)),Xev,Xev⟩,⟨(R u30 (R u22 XmV 22) 30),(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),(R u30 (R u22 XmV 22) 30),(R u30 (R u22 XmV 22) 30)⟩,⟨Xkd,(zp false [30,51,53] [] 0 0 (by decide)),Xkd,Xkd⟩,XwJ⟩,⟨⟨Xew,(zp true [28,38,55] [] 0 0 (by decide)),Xew,Xew⟩,⟨Xke,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),Xke,Xke⟩,bk49.1.2.2.2.2.2,XwL⟩⟩,⟨⟨⟨Xex,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Xex,Xex⟩,⟨(R u30 (R u22 XmW 22) 30),(zp false [5,53] [40] 1 0 (by decide)),(R u30 (R u22 XmW 22) 30),(R u30 (R u22 XmW 22) 30)⟩,⟨Xkf,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),Xkf,Xkf⟩,XwM⟩,⟨⟨(R (R Xey u78 78) u86 86),XwN,(R (R Xey u78 78) u86 86),(R (R Xey u78 78) u86 86)⟩,⟨Xkg,(R (zp false [23,27] [40] 1 0 (by decide)) u88 88),Xkg,Xkg⟩,⟨(R u43 Xkh 43),(R (R XwO u64 64) u88 88),(R u43 Xkh 43),(R u43 Xkh 43)⟩,(R u126 XwP 126)⟩,⟨⟨Xez,(zp true [14,31,62] [] 0 0 (by decide)),Xez,Xez⟩,⟨(R u87 Xki 87),(zp false [5,9,17] [] 0 0 (by decide)),(R u87 Xki 87),(R u87 Xki 87)⟩,⟨(R u126 Xkj 126),(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),(R u126 Xkj 126),(R u126 Xkj 126)⟩,XwQ⟩,⟨⟨(R XeA u16 16),(zp true [31,37,38] [] 0 0 (by decide)),(R XeA u16 16),(R XeA u16 16)⟩,⟨XmX,(zp false [5,39,54] [] 0 0 (by decide)),XmX,XmX⟩,bk49.2.1.1.1.2.2,XwR⟩⟩,⟨⟨⟨XeB,XwS,XeB,XeB⟩,⟨(R u87 XeC 87),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R u87 XeC 87),(R u87 XeC 87)⟩,⟨Xkk,(R XwT u16 16),Xkk,Xkk⟩,(zu 55 1 [54,51,63] (by decide))⟩,⟨⟨(R u87 XeD 87),(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),(R u87 XeD 87),(R u87 XeD 87)⟩,⟨(R u27 Xkl 27),(zp false [24,53] [40] 1 0 (by decide)),(R u27 Xkl 27),(R u27 Xkl 27)⟩,⟨Xkm,(R (zp false [23,27,51] [] 0 0 (by decide)) u88 88),Xkm,Xkm⟩,XwU⟩,⟨⟨(R XeE u78 78),(zp true [25,28,47] [] 0 0 (by decide)),(R XeE u78 78),(R XeE u78 78)⟩,⟨Xkn,(R (R XwV u16 16) u64 64),Xkn,Xkn⟩,(R (R XwW u16 16) u64 64),(zb 27 5 (by decide))⟩,⟨⟨XeF,(R (R XwX u60 60) u124 124),XeF,XeF⟩,⟨Xko,(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),Xko,Xko⟩,XwY,XwZ⟩⟩,⟨⟨⟨(R u84 XeG 84),(R Xxa u78 78),(R u84 XeG 84),(R u84 XeG 84)⟩,⟨(R (R XmY u20 20) u23 23),(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),(R (R XmY u20 20) u23 23),(R (R XmY u20 20) u23 23)⟩,⟨Xkp,(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),Xkp,Xkp⟩,bk113.2.2.2.2.1.2⟩,⟨⟨XeH,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),XeH,XeH⟩,⟨Xkq,(R Xxc u16 16),Xkq,Xkq⟩,⟨Xkr,(R (R Xxd u64 64) u88 88),Xkr,Xkr⟩,Xxe⟩,⟨⟨XeI,Xxf,XeI,XeI⟩,⟨Xks,(zp false [5,20,24] [] 0 0 (by decide)),Xks,Xks⟩,bk113.1.1.1.2.2.2,Xxh⟩,⟨⟨(R XmZ u20 20),(zp true [38,47,55] [] 0 0 (by decide)),(R XmZ u20 20),(R XmZ u20 20)⟩,⟨Xna,(zp false [9,17,53] [] 0 0 (by decide)),Xna,Xna⟩,bk113.2.2.1.2.2.1,(zp true [14,38] [32] 0 1 (by decide))⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (splice4 (n:=217) (p:=branch1part0) (a:=branch1tab0) (depth:=6) (init4 good) branch1check0) branch1part1 branch1check1)
  · have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
    have good : Claims4 f s21769 := ⟨⟨⟨⟨⟨⟨(R u1 Xcq 1),(zp true [11,25,62] [] 0 0 (by decide)),(R u1 Xcq 1),(R u1 Xcq 1)⟩,⟨(R (R u84 XdG 84) u88 88),(R (R Xtq u64 64) u88 88),(R (R u84 XdG 84) u88 88),(R (R u84 XdG 84) u88 88)⟩,XhB,(R u126 Xqz 126)⟩,⟨⟨Xnb,(R (R XoF u60 60) u124 124),Xnb,Xnb⟩,XhI,XiW,Xri⟩,⟨⟨XdV,(R (R XqZ u60 60) u124 124),XdV,XdV⟩,(R u30 XfE 30),(R u113 Xwc 113),XsZ⟩,⟨⟨(R XbU u78 78),(R Xwr u16 16),(R XbU u78 78),(R XbU u78 78)⟩,XgP,(zu 54 1 [55,62,38] (by decide)),(R (R Xox u60 60) u124 124)⟩⟩,⟨⟨⟨Xcu,XwN,Xcu,Xcu⟩,⟨(R (R Xnc u88 88) u94 94),(R (R Xxd u64 64) u88 88),(R (R Xnc u88 88) u94 94),(R (R Xnc u88 88) u94 94)⟩,Xgi,Xol⟩,⟨⟨(R Xbc u78 78),(R (R (R (zp true [21,25,59] [] 0 0 (by decide)) u22 22) u60 60) u124 124),(R Xbc u78 78),(R Xbc u78 78)⟩,(R u27 Xjk 27),XhZ,Xte⟩,⟨⟨XdY,(R (R Xuc u60 60) u124 124),XdY,XdY⟩,(R u113 XfK 113),bk113.2.1.2.1.1,(R (R (zp true [7,59] [16] 1 0 (by decide)) u60 60) u124 124)⟩,⟨⟨XbW,Xrq,XbW,XbW⟩,Xgg,(R (zl 55 0 [54,53,51,63,39] (by decide)) u64 64),(R Xus u78 78)⟩⟩,⟨⟨⟨XdJ,(R Xsp u78 78),XdJ,XdJ⟩,(R (R u87 XfG 87) u88 88),XeQ,Xxe⟩,⟨⟨(R u87 XcD 87),(R (zp true [21,38,55] [] 0 0 (by decide)) u22 22),(R u87 XcD 87),(R u87 XcD 87)⟩,(R Xjr u94 94),(R u45 bk43.2.2.1.1.2.1 45),XsL⟩,⟨⟨Xec,(R (R (zp true [38,47,59] [] 0 0 (by decide)) u60 60) u124 124),Xec,Xec⟩,bk43.1.1.2.2.1.2,bk49.2.2.1.2.2.1,(zp true [14,41] [32] 0 1 (by decide))⟩,⟨⟨(R u49 Xnd 49),Xul,(R u49 Xnd 49),(R u49 Xnd 49)⟩,XeP,bk113.2.2.2.2.2.2,Xvl⟩⟩,⟨⟨⟨Xcm,(R (zp true [14,21,28] [] 0 0 (by decide)) u22 22),Xcm,Xcm⟩,(R u30 XfM 30),XhO,Xpg⟩,⟨⟨(R Xav u16 16),(R (R Xqa u60 60) u124 124),(R Xav u16 16),(R Xav u16 16)⟩,(R u27 Xfz 27),Xpt,Xqw⟩,⟨⟨XbQ,(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),XbQ,XbQ⟩,XgJ,(R u126 Xrv 126),(R (R Xth u60 60) u124 124)⟩,⟨⟨XdC,(R XwT u16 16),XdC,XdC⟩,XhM,Xqq,(zp true [11,14,28] [] 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨XcG,XwH,XcG,XcG⟩,⟨(R (R Xne u22 22) u23 23),(R Xwg u88 88),(R (R Xne u22 22) u23 23),(R (R Xne u22 22) u23 23)⟩,Xgw,(R u126 (R Xrf u94 94) 126)⟩,⟨⟨Xbq,Xpm,Xbq,Xbq⟩,(R Xjz u94 94),XgT,(zb 23 2 (by decide))⟩,⟨⟨Xbd,Xwk,Xbd,Xbd⟩,XfW,bk113.1.2.2.1.1,XkR⟩,⟨⟨(R Xch u16 16),(R (R XsQ u64 64) u88 88),(R Xch u16 16),(R Xch u16 16)⟩,XeY,(R u87 Xpe 87),(R (R (zp true [41,59] [16] 1 0 (by decide)) u60 60) u124 124)⟩⟩,⟨⟨⟨XdT,(R Xre u78 78),XdT,XdT⟩,⟨(R u87 Xci 87),(R Xrz u64 64),(R u87 Xci 87),(R u87 Xci 87)⟩,XhX,XoN⟩,⟨⟨Xbu,(R (zp true [21,28,38] [] 0 0 (by decide)) u22 22),Xbu,Xbu⟩,(R u84 XfI 84),Xis,Xpu⟩,⟨⟨(R Xen u78 78),(R (R Xoo u60 60) u124 124),(R Xen u78 78),(R Xen u78 78)⟩,XfZ,bk113.2.1.1.2.2.2,(R (zp true [11,21] [32] 0 1 (by decide)) u22 22)⟩,⟨⟨Xcl,(R Xuk u16 16),Xcl,Xcl⟩,Xfc,XuC,(zp true [7,14,28] [] 0 0 (by decide))⟩⟩,⟨⟨⟨XeB,(R (R (R Xsz u60 60) u78 78) u124 124),XeB,XeB⟩,(R (R (R (zl 23 0 [22,21,19,31,7] (by decide)) u20 20) u22 22) u23 23),Xfi,XgO⟩,⟨⟨(R u87 XcR 87),(R (zp true [21,41,55] [] 0 0 (by decide)) u22 22),(R u87 XcR 87),(R u87 XcR 87)⟩,(R u30 (zu 29 0 [28,31,25] (by decide)) 30),(R u109 bk107.2.2.1.1.2.1 109),Xpc⟩,⟨⟨Xeq,(R (R XuT u60 60) u124 124),Xeq,Xeq⟩,XeO,bk113.2.2.2.1.1,(zp true [14,62] [32] 0 1 (by decide))⟩,⟨⟨(R u113 Xcp 113),(R (R Xrd u16 16) u88 88),(R u113 Xcp 113),(R u113 Xcp 113)⟩,Xfh,(R u126 Xtm 126),(R (R XrS u60 60) u124 124)⟩⟩,⟨⟨⟨(R u84 Xab 84),Xup,(R u84 Xab 84),(R u84 Xab 84)⟩,(R u30 XiZ 30),Xii,Xwj⟩,⟨⟨XaK,Xql,XaK,XaK⟩,(R u87 XfS 87),bk49.1.1.1.2.1,Xrb⟩,⟨⟨Xce,(R XuL u64 64),Xce,Xce⟩,Xhe,(R u126 Xpz 126),(R (R Xrt u60 60) u124 124)⟩,⟨⟨(R u87 XaI 87),(R XoM u64 64),(R u87 XaI 87),(R u87 XaI 87)⟩,Xig,(R u126 bk109.2.2.2.1.2.2 126),(R (zp true [11,21,28] [] 0 0 (by decide)) u22 22)⟩⟩⟩,⟨⟨⟨⟨XcT,XqV,XcT,XcT⟩,⟨(R u87 Xnf 87),(R (R Xtc u64 64) u88 88),(R u87 Xnf 87),(R u87 Xnf 87)⟩,(R u109 XgR 109),XrK⟩,⟨⟨Xng,(R (R XpQ u60 60) u124 124),Xng,Xng⟩,(R u27 (zl 26 0 [27,24,30,18,58] (by decide)) 27),Xhn,Xwt⟩,⟨⟨Xez,Xoh,Xez,Xez⟩,(R (R XeW u88 88) u94 94),bk113.1.2.2.2.1,XpU⟩,⟨⟨Xnh,(R Xsu u16 16),Xnh,Xnh⟩,Xfr,(R u87 XpG 87),(R (R (zp true [55,59] [16] 1 0 (by decide)) u60 60) u124 124)⟩⟩,⟨⟨⟨Xei,(R (R (R Xwo u60 60) u78 78) u124 124),Xei,Xei⟩,⟨(R u87 Xbx 87),(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),(R u87 Xbx 87),(R u87 Xbx 87)⟩,XgX,(R u126 Xpr 126)⟩,⟨⟨(R u87 XaQ 87),(R (zp true [21,28,62] [] 0 0 (by decide)) u22 22),(R u87 XaQ 87),(R u87 XaQ 87)⟩,(R u30 (zu 28 0 [29,24,12] (by decide)) 30),XiL,Xqc⟩,⟨⟨(R XeE u78 78),(R (R Xpv u60 60) u124 124),(R XeE u78 78),(R XeE u78 78)⟩,XiX,XwY,(R (R (zp true [13,21] [16] 1 0 (by decide)) u22 22) u78 78)⟩,⟨⟨XbA,XnP,XbA,XbA⟩,Xfw,(R XvT u88 88),(R (R (R (zp true [7,21,59] [] 0 0 (by decide)) u22 22) u60 60) u124 124)⟩⟩,⟨⟨⟨(R XdL u20 20),(R (R (R XqP u60 60) u78 78) u124 124),(R XdL u20 20),(R XdL u20 20)⟩,XhA,Xiu,Xwb⟩,⟨⟨Xdg,(R (R (R (zp true [21,55,59] [] 0 0 (by decide)) u22 22) u60 60) u124 124),Xdg,Xdg⟩,(R (R u30 (R (zl 29 0 [28,31,25,21,61] (by decide)) u22 22) 30) u62 62),(R Xsr u16 16),XpE⟩,⟨⟨XeI,(R (R Xvs u60 60) u124 124),XeI,XeI⟩,XfB,bk113.2.1.2.2.2.1,(R (zp true [21,37] [32] 0 1 (by decide)) u22 22)⟩,⟨⟨(R (R Xni u20 20) u22 22),(R (R XtX u16 16) u88 88),(R (R Xni u20 20) u22 22),(R (R Xni u20 20) u22 22)⟩,XfC,(R u126 XtO 126),(R (R Xsw u60 60) u124 124)⟩⟩,⟨⟨⟨(R u84 Xau 84),Xts,(R u84 Xau 84),(R u84 Xau 84)⟩,(R u30 Xfx 30),XiA,XwQ⟩,⟨⟨Xdm,(R (R Xvx u60 60) u124 124),Xdm,Xdm⟩,(R u87 XeR 87),bk113.1.1.1.1.2.2,(zb 48 1 (by decide))⟩,⟨⟨Xbs,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Xbs,Xbs⟩,XfX,Xum,(R (R Xsa u60 60) u124 124)⟩,⟨⟨(R u84 XaY 84),(R XnR u88 88),(R u84 XaY 84),(R u84 XaY 84)⟩,Xiy,bk109.2.2.2.2.2.2,(R (R (R (zp true [11,21,59] [] 0 0 (by decide)) u22 22) u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨Xdj,(R (R (zp true [11,38,59] [] 0 0 (by decide)) u60 60) u124 124),Xdj,Xdj⟩,⟨Xnj,(R (R XvU u64 64) u88 88),Xnj,Xnj⟩,XiD,(R Xsq u64 64)⟩,⟨⟨Xda,(R (zp true [21,25,38] [] 0 0 (by decide)) u22 22),Xda,Xda⟩,(R u27 Xkl 27),XhG,(zb 29 3 (by decide))⟩,⟨⟨XcA,Xrj,XcA,XcA⟩,(R (R Xfp u88 88) u94 94),bk113.1.2.1.2.1,XwZ⟩,⟨⟨XbI,(R (zp false [6,27,63] [] 0 0 (by decide)) u64 64),XbI,XbI⟩,XfL,Xoc,(zp true [7,11,14] [] 0 0 (by decide))⟩⟩,⟨⟨⟨Xex,(R (R (zp true [13,21,38] [] 0 0 (by decide)) u22 22) u78 78),Xex,Xex⟩,(R u87 (zu 22 1 [18,6,54] (by decide)) 87),XfR,Xwy⟩,⟨⟨Xdu,(R (R (R (zp true [21,35,59] [] 0 0 (by decide)) u22 22) u60 60) u124 124),Xdu,Xdu⟩,Xgd,(R u126 bk109.2.1.2.1.2 126),XnW⟩,⟨⟨(R u43 (R u27 XdO 27) 43),(R (R (zp true [37,47,59] [] 0 0 (by decide)) u60 60) u124 124),(R u43 (R u27 XdO 27) 43),(R u43 (R u27 XdO 27) 43)⟩,Xfv,(R u84 XoQ 84),(R (R (R Xqe u60 60) u78 78) u124 124)⟩,⟨⟨(R XbM u78 78),(zp false [9,24,30] [] 0 0 (by decide)),(R XbM u78 78),(R XbM u78 78)⟩,XfP,bk49.2.2.2.1.1,XwS⟩⟩,⟨⟨⟨(R u84 XaT 84),(R (R (R XtP u60 60) u78 78) u124 124),(R u84 XaT 84),(R u84 XaT 84)⟩,(R Xjp u91 91),(R u107 XiO 107),Xve⟩,⟨⟨Xdy,(R (R Xom u60 60) u124 124),Xdy,Xdy⟩,(zu 30 0 [31,28,62] (by decide)),XqI,XwL⟩,⟨⟨XdE,(R (zp false [5,63] [40] 0 0 (by decide)) u64 64),XdE,XdE⟩,Xgo,(zu 53 0 [55,49,37] (by decide)),(R (R (R (zp true [21,59] [32] 0 1 (by decide)) u22 22) u60 60) u124 124)⟩,⟨⟨(R u84 Xaa 84),(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),(R u84 Xaa 84),(R u84 Xaa 84)⟩,XiM,(R u43 (R u27 Xsd 27) 43),(R Xxa u78 78)⟩⟩,⟨⟨⟨XaJ,XpJ,XaJ,XaJ⟩,Xhq,Xkr,(zb 17 0 (by decide))⟩,⟨⟨(R Xcw u88 88),Xoa,(R Xcw u88 88),(R Xcw u88 88)⟩,Xfj,bk113.1.1.2.1.1,(zb 55 1 (by decide))⟩,⟨⟨XbG,Xwi,XbG,XbG⟩,Xgt,(R u87 Xva 87),(R (R (zp true [35,59] [16] 1 0 (by decide)) u60 60) u124 124)⟩,⟨⟨(R u84 Xet 84),XtN,(R u84 Xet 84),(R u84 Xet 84)⟩,XiR,bk109.2.2.1.2.1,Xrw⟩⟩⟩⟩,⟨⟨⟨⟨⟨XdB,(zp true [11,28,31] [] 0 0 (by decide)),XdB,XdB⟩,⟨(R u84 Xax 84),(R (zp false [18,27,63] [] 0 0 (by decide)) u64 64),(R u84 Xax 84),(R u84 Xax 84)⟩,(zl 39 1 [38,37,35,55,7] (by decide)),(R u126 XsU 126)⟩,⟨⟨Xdl,Xrg,Xdl,Xdl⟩,Xjf,Xfb,(zb 20 0 (by decide))⟩,⟨⟨XaO,Xtu,XaO,XaO⟩,(R u30 Xhd 30),bk49.1.2.2.2.2.2,XoK⟩,⟨⟨(R u30 Xdb 30),(R (R XwV u16 16) u64 64),(R u30 Xdb 30),(R u30 Xdb 30)⟩,Xhk,(R u87 Xtp 87),(R (R XqT u60 60) u124 124)⟩⟩,⟨⟨⟨XdF,(R (R Xod u60 60) u124 124),XdF,XdF⟩,⟨(R (R Xnk u88 88) u94 94),(R (R Xvw u64 64) u88 88),(R (R Xnk u88 88) u94 94),(R (R Xnk u88 88) u94 94)⟩,XhF,XqH⟩,⟨⟨(R Xdp u78 78),(R (zp true [21,25,62] [] 0 0 (by decide)) u22 22),(R Xdp u78 78),(R Xdp u78 78)⟩,Xfn,Xjx,(zb 31 3 (by decide))⟩,⟨⟨XaR,XpT,XaR,XaR⟩,(R u113 Xhj 113),bk113.2.1.1.2.2.1,(R (R Xtg u60 60) u124 124)⟩,⟨⟨Xde,(zp false [6,51,54] [] 0 0 (by decide)),Xde,Xde⟩,(zu 38 1 [36,54,6] (by decide)),(R XrJ u64 64),(R (R (R XoC u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨XaB,(R (R (R Xvn u60 60) u78 78) u124 124),XaB,XaB⟩,(R (R u87 Xhf 87) u88 88),Xgm,(R XnT u124 124)⟩,⟨⟨(R u87 XdN 87),(R (R (R (zp true [21,38,59] [] 0 0 (by decide)) u22 22) u60 60) u124 124),(R u87 XdN 87),(R u87 XdN 87)⟩,(R Xfu u94 94),(R u109 bk107.2.2.1.2.1.2 109),XuY⟩,⟨⟨XaV,(R (R (zp true [38,55,59] [] 0 0 (by decide)) u60 60) u124 124),XaV,XaV⟩,Xho,bk49.2.2.1.2.1,(R (R (zp true [14,59] [16] 1 0 (by decide)) u60 60) u124 124)⟩,⟨⟨(R u49 Xdi 49),(R (zp false [9,39,63] [] 0 0 (by decide)) u64 64),(R u49 Xdi 49),(R u49 Xdi 49)⟩,Xgk,Xqj,(R (R XoL u60 60) u124 124)⟩⟩,⟨⟨⟨(R u84 Xdx 84),(R (zp true [14,21,41] [] 0 0 (by decide)) u22 22),(R u84 Xdx 84),(R u84 Xdx 84)⟩,(R u30 Xkb 30),Xjl,XrH⟩,⟨⟨(R XbE u16 16),(R (R XuO u60 60) u124 124),(R XbE u16 16),(R XbE u16 16)⟩,(R u27 XgY 27),XrX,XsS⟩,⟨⟨XcX,(zp false [30,39] [40] 0 0 (by decide)),XcX,XcX⟩,Xie,(R u126 XvZ 126),(R (R Xvr u60 60) u124 124)⟩,⟨⟨(R (R Xat u20 20) u23 23),(R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64),(R (R Xat u20 20) u23 23),(R (R Xat u20 20) u23 23)⟩,Xjj,bk45.2.2.2.2.2.2,Xot⟩⟩⟩,⟨⟨⟨⟨XdQ,XnY,XdQ,XdQ⟩,⟨(R (R Xnl u22 22) u23 23),(R (R XwO u64 64) u88 88),(R (R Xnl u22 22) u23 23),(R (R Xnl u22 22) u23 23)⟩,(R u45 XhS 45),(R u126 (R Xtz u94 94) 126)⟩,⟨⟨Xnm,(R (R XrL u60 60) u124 124),Xnm,Xnm⟩,(R XfD u94 94),Xin,(zb 23 4 (by decide))⟩,⟨⟨Xcg,XpL,Xcg,Xcg⟩,Xhv,bk113.1.2.2.1.2.1,XlC⟩,⟨⟨(R Xdr u16 16),(R (zp false [5,30,63] [] 0 0 (by decide)) u64 64),(R Xdr u16 16),(R Xdr u16 16)⟩,Xgu,(zu 54 1 [50,62,38] (by decide)),(R (R XrD u60 60) u124 124)⟩⟩,⟨⟨⟨XaM,(R Xty u78 78),XaM,XaM⟩,⟨(R u87 Xdt 87),(R (zp false [27,30,63] [] 0 0 (by decide)) u64 64),(R u87 Xdt 87),(R u87 Xdt 87)⟩,bk43.1.2.2.2.2.1,Xrn⟩,⟨⟨Xnn,(R (zp true [21,28,41] [] 0 0 (by decide)) u22 22),Xnn,Xnn⟩,(R u84 Xhh 84),XjR,XrY⟩,⟨⟨(R Xbf u78 78),(R (R (zp true [35,37,59] [] 0 0 (by decide)) u60 60) u124 124),(R Xbf u78 78),(R Xbf u78 78)⟩,Xks,bk113.2.1.1.1.2.1,(zp true [11,28] [16] 1 0 (by decide))⟩,⟨⟨Xdw,(R (R XwD u16 16) u64 64),Xdw,Xdw⟩,XgA,Xtb,XvJ⟩⟩,⟨⟨⟨Xan,(R (R (R Xqk u60 60) u78 78) u124 124),Xan,Xan⟩,(R (R (zl 23 0 [21,19,31,7,55] (by decide)) u20 20) u22 22),XgH,Xpa⟩,⟨⟨Xeb,(R (R (R (zp true [21,41,59] [] 0 0 (by decide)) u22 22) u60 60) u124 124),Xeb,Xeb⟩,(R u30 XfN 30),Xws,XrC⟩,⟨⟨(R Xbj u16 16),Xos,(R Xbj u16 16),(R Xbj u16 16)⟩,Xgj,bk113.2.2.1.2.2.2,(R (zp true [21,25] [16] 1 0 (by decide)) u22 22)⟩,⟨⟨(R u113 XdA 113),(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u88 88),(R u113 XdA 113),(R u113 XdA 113)⟩,XgF,(R u126 Xvu 126),(R (R Xug u60 60) u124 124)⟩⟩,⟨⟨⟨(R u84 Xbm 84),Xqr,(R u84 Xbm 84),(R u84 Xbm 84)⟩,(R u30 Xfd 30),XjG,XpK⟩,⟨⟨XcW,(R (R XsK u60 60) u124 124),XcW,XcW⟩,Xhs,bk49.1.1.2.1.2.1,Xtw⟩,⟨⟨Xdn,(R Xxc u16 16),Xdn,Xdn⟩,Xiw,(R u126 (zu 53 1 [49,61,21] (by decide)) 126),(zp true [31,41] [16] 1 0 (by decide))⟩,⟨⟨(R u84 XbO 84),(R XpW u64 64),(R u84 XbO 84),(R u84 XbO 84)⟩,XjE,(R u126 bk109.2.2.2.1.2.1 126),(R (zp true [11,21,38] [] 0 0 (by decide)) u22 22)⟩⟩⟩,⟨⟨⟨⟨Xee,(R (R XvC u60 60) u124 124),Xee,Xee⟩,⟨(R u87 XdU 87),(R Xvo u88 88),(R u87 XdU 87),(R u87 XdU 87)⟩,(R u109 Xil 109),(R XtY u64 64)⟩,⟨⟨XbS,(R (zp true [21,25,28] [] 0 0 (by decide)) u22 22),XbS,XbS⟩,(R u27 XiN 27),XiF,XpS⟩,⟨⟨Xal,XqC,Xal,Xal⟩,(R (R Xgs u88 88) u94 94),bk113.1.2.2.1.2.2,(zb 62 1 (by decide))⟩,⟨⟨Xno,(R (R XuH u16 16) u64 64),Xno,Xno⟩,(zs 38 (by decide)),Xsk,(R (R Xwe u60 60) u124 124)⟩⟩,⟨⟨⟨Xbb,(R (R (zp true [13,21,25] [] 0 0 (by decide)) u22 22) u78 78),Xbb,Xbb⟩,⟨(R u87 XcC 87),(R Xqs u64 64),(R u87 XcC 87),(R u87 XcC 87)⟩,Xiq,(R u126 XrW 126)⟩,⟨⟨Xdc,(R (R (R (zp true [21,31,59] [] 0 0 (by decide)) u22 22) u60 60) u124 124),Xdc,Xdc⟩,(R u30 (zu 28 0 [29,24,60] (by decide)) 30),(R u126 Xkj 126),XsC⟩,⟨⟨Xaq,(R (R (zp true [35,59,62] [] 0 0 (by decide)) u60 60) u124 124),Xaq,Xaq⟩,Xgz,(R u84 Xop 84),(R (R (zp true [13,21] [32] 0 1 (by decide)) u22 22) u78 78)⟩,⟨⟨(R XcF u78 78),(R Xqh u64 64),(R XcF u78 78),(R XcF u78 78)⟩,XgV,(R Xpp u88 88),(R (zp true [7,21,62] [] 0 0 (by decide)) u22 22)⟩⟩,⟨⟨⟨(R XbJ u20 20),(R Xvv u78 78),(R XbJ u20 20),(R XbJ u20 20)⟩,XiU,XjT,XwJ⟩,⟨⟨Xep,(R (zp true [21,55,62] [] 0 0 (by decide)) u22 22),Xep,Xep⟩,Xjb,(R (R XuG u16 16) u64 64),Xsi⟩,⟨⟨(R Xad u16 16),(R (R XoT u60 60) u124 124),(R Xad u16 16),(R Xad u16 16)⟩,Xha,XsH,(R (zp true [21,47] [32] 0 1 (by decide)) u22 22)⟩,⟨⟨(R Xnp u22 22),(R (R Xwm u16 16) u88 88),(R Xnp u22 22),(R Xnp u22 22)⟩,Xhb,(R XpC u124 124),(R (R XuJ u60 60) u124 124)⟩⟩,⟨⟨⟨XbD,(R (R XvE u60 60) u124 124),XbD,XbD⟩,(R u30 XgW 30),XjY,Xog⟩,⟨⟨Xev,(R (R Xsg u60 60) u124 124),Xev,Xev⟩,Xgn,bk113.1.1.1.1.2.1,(zb 48 5 (by decide))⟩,⟨⟨Xcx,(R XqQ u16 16),Xcx,Xcx⟩,Xhw,(zu 54 0 [55,50,62] (by decide)),XwF⟩,⟨⟨(R u84 Xnq 84),(R (R XqO u64 64) u88 88),(R u84 Xnq 84),(R u84 Xnq 84)⟩,XjW,bk109.2.2.2.2.2.1,Xtl⟩⟩⟩,⟨⟨⟨⟨Xes,XpH,Xes,Xes⟩,⟨Xnr,(R (R Xuh u64 64) u88 88),Xnr,Xnr⟩,Xkc,XuE⟩,⟨⟨Xns,(R (zp true [21,25,41] [] 0 0 (by decide)) u22 22),Xns,Xns⟩,XeU,Xjc,XeX⟩,⟨⟨XaC,XtC,XaC,XaC⟩,(R u49 XgN 49),bk49.2.1.1.1.2.1,Xoq⟩,⟨⟨XcP,(zp false [6,30,39] [] 0 0 (by decide)),XcP,XcP⟩,Xhl,Xqx,(zp true [7,11,25] [] 0 0 (by decide))⟩⟩,⟨⟨⟨Xaj,(R (R (zp true [13,21,47] [] 0 0 (by decide)) u22 22) u78 78),Xaj,Xaj⟩,(R u87 XgK 87),Xhr,(R u126 XpZ 126)⟩,⟨⟨(R u87 XeD 87),(R (zp true [21,35,62] [] 0 0 (by decide)) u22 22),(R u87 XeD 87),(R u87 XeD 87)⟩,XhC,(R u45 bk43.2.2.1.2.1.2 45),Xqn⟩,⟨⟨XaF,(R (R (zp true [37,55,59] [] 0 0 (by decide)) u60 60) u124 124),XaF,XaF⟩,XgU,(R u84 Xrr 84),(R XsF u78 78)⟩,⟨⟨(R Xed u78 78),(R XvY u64 64),(R Xed u78 78),(R Xed u78 78)⟩,Xhp,bk113.2.2.2.1.2.2,Xok⟩⟩,⟨⟨⟨XbX,(R (R (R XpD u60 60) u78 78) u124 124),XbX,XbX⟩,(R Xfs u91 91),Xkm,XqY⟩,⟨⟨XeH,Xro,XeH,XeH⟩,(R u27 XgC 27),Xrp,(zb 44 2 (by decide))⟩,⟨⟨XcK,(R (R (zp false [15,63] [40] 0 0 (by decide)) u16 16) u64 64),XcK,XcK⟩,XhL,(R u126 Xtk 126),(R (R Xor u60 60) u124 124)⟩,⟨⟨(R u84 Xbl 84),(R (R (zp false [15,27,63] [] 0 0 (by decide)) u16 16) u64 64),(R u84 Xbl 84),(R u84 Xbl 84)⟩,Xkk,bk107.2.2.2.1.1,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨XbP,(R (R Xuw u60 60) u124 124),XbP,XbP⟩,XiI,XeL,(zb 17 2 (by decide))⟩,⟨⟨(R XdH u88 88),Xqu,(R XdH u88 88),(R XdH u88 88)⟩,(R u87 XgI 87),bk113.1.2.1.1.1,XwR⟩,⟨⟨XcM,(zp false [5,6,54] [] 0 0 (by decide)),XcM,XcM⟩,XhQ,(zu 54 1 [55,50,62] (by decide)),(R (R XsM u60 60) u124 124)⟩,⟨⟨(R u84 Xaf 84),(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),(R u84 Xaf 84),(R u84 Xaf 84)⟩,Xkp,(R u126 XpI 126),XtM⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xas,Xsc,Xas,Xas⟩,⟨(R (R u84 XbF 84) u88 88),(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),(R (R u84 XbF 84) u88 88),(R (R u84 XbF 84) u88 88)⟩,XiV,(R u126 Xvj 126)⟩,⟨⟨Xeu,XtA,Xeu,Xeu⟩,(R XgG u94 94),Xgy,(zb 20 1 (by decide))⟩,⟨⟨XbT,(R (R XvG u60 60) u124 124),XbT,XbT⟩,(R u30 Xiv 30),bk49.1.2.2.2.2.1,(zc 2 (by decide))⟩,⟨⟨(R Xel u16 16),(R Xpb u64 64),(R Xel u16 16),(R Xel u16 16)⟩,Xga,(R u87 XvB 87),XvA⟩⟩,⟨⟨⟨Xaw,(R (R Xqy u60 60) u124 124),Xaw,Xaw⟩,⟨(R (R Xnt u88 88) u94 94),(R (zp false [24,27,63] [] 0 0 (by decide)) u64 64),(R (R Xnt u88 88) u94 94),(R (R Xnt u88 88) u94 94)⟩,Xja,Xtd⟩,⟨⟨(R Xey u78 78),(R (zp true [21,28,35] [] 0 0 (by decide)) u22 22),(R Xey u78 78),(R Xey u78 78)⟩,(R u84 Xih 84),XfA,XoO⟩,⟨⟨XbV,(R (R Xst u60 60) u124 124),XbV,XbV⟩,XiB,bk113.2.1.1.2.1,Xvq⟩,⟨⟨Xeo,(R (R XvX u16 16) u88 88),Xeo,Xeo⟩,XhE,(R Xwn u64 64),(R Xrc u78 78)⟩⟩,⟨⟨⟨XcN,(R Xpq u78 78),XcN,XcN⟩,(R (R u87 Xix 87) u88 88),XhJ,(zb 0 3 (by decide))⟩,⟨⟨XaE,(R (zp true [21,38,62] [] 0 0 (by decide)) u22 22),XaE,XaE⟩,(R XgS u94 94),(R u109 bk107.2.2.1.1.2.2 109),Xto⟩,⟨⟨(R XbZ u91 91),(R (R Xqg u60 60) u124 124),(R XbZ u91 91),(R XbZ u91 91)⟩,XiG,bk113.2.2.1.2.1,(R (R Xqf u60 60) u124 124)⟩,⟨⟨(R u113 Xer 113),(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),(R u113 Xer 113),(R u113 Xer 113)⟩,XhH,XsJ,(R (R XtE u60 60) u124 124)⟩⟩,⟨⟨⟨Xnu,(R (zp true [14,21,47] [] 0 0 (by decide)) u22 22),Xnu,Xnu⟩,(R u30 XeM 30),Xfo,(zb 13 0 (by decide))⟩,⟨⟨(R XcJ u16 16),Xxf,(R XcJ u16 16),(R XcJ u16 16)⟩,Xir,Xuj,Xvh⟩,⟨⟨Xeh,(R XrV u16 16),Xeh,Xeh⟩,XjC,(R u126 (zu 53 1 [55,61,21] (by decide)) 126),(R (R (zp true [28,59] [16] 1 0 (by decide)) u60 60) u124 124)⟩,⟨⟨(R u87 (R u84 XbC 84) 87),(R XqG u16 16),(R u87 (R u84 XbC 84) 87),(R u87 (R u84 XbC 84) 87)⟩,Xfm,bk45.2.2.2.2.2.1,(R (R XqN u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨XaH,(R (R Xqp u60 60) u124 124),XaH,XaH⟩,⟨(R u87 Xnv 87),(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),(R u87 Xnv 87),(R u87 Xnv 87)⟩,(R u109 Xjq 109),(R u126 (R XvM u94 94) 126)⟩,⟨⟨Xay,XtZ,Xay,Xay⟩,(R Xhc u94 94),XjL,Xub⟩,⟨⟨Xnw,Xso,Xnw,Xnw⟩,XiP,bk113.1.2.1.2.2.2,Xuf⟩,⟨⟨(R XeA u16 16),(R (R XrQ u16 16) u88 88),(R XeA u16 16),(R XeA u16 16)⟩,XhR,(R u87 XtS 87),(R (R (zp true [47,59] [16] 1 0 (by decide)) u60 60) u124 124)⟩⟩,⟨⟨⟨XbR,(R XvL u78 78),XbR,XbR⟩,⟨(R u87 XeC 87),Xsf,(R u87 XeC 87),(R u87 XeC 87)⟩,Xjv,XtH⟩,⟨⟨Xcz,(R (zp true [21,28,47] [] 0 0 (by decide)) u22 22),Xcz,Xcz⟩,(R (R Xiz u91 91) u124 124),XfT,XwB⟩,⟨⟨(R Xck u78 78),(R (R XtJ u60 60) u124 124),(R Xck u78 78),(R Xck u78 78)⟩,Xgf,Xue,(R (R XoR u60 60) u124 124)⟩,⟨⟨XeF,XuR,XeF,XeF⟩,XhW,(R Xrl u88 88),(R (R Xpj u60 60) u124 124)⟩⟩,⟨⟨⟨Xbw,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Xbw,Xbw⟩,XeJ,Xic,(zb 3 1 (by decide))⟩,⟨⟨XaU,(R (R (R (zp true [21,47,59] [] 0 0 (by decide)) u22 22) u60 60) u124 124),XaU,XaU⟩,(R u30 XiE 30),(zu 47 0 [45,43,39] (by decide)),XtQ⟩,⟨⟨(R Xco u16 16),(R (R XqM u60 60) u124 124),(R Xco u16 16),(R Xco u16 16)⟩,Xjd,bk113.2.2.1.2.2.1,(R (zp true [21,28] [16] 1 0 (by decide)) u22 22)⟩,⟨⟨(R (R Xnx u20 20) u22 22),(R (R Xtx u16 16) u88 88),(R (R Xnx u20 20) u22 22),(R (R Xnx u20 20) u22 22)⟩,Xia,(R u126 XoY 126),(R (R Xww u60 60) u124 124)⟩⟩,⟨⟨⟨Xcs,(R (R Xvd u60 60) u124 124),Xcs,Xcs⟩,(R u30 XgB 30),XfJ,Xsn⟩,⟨⟨Xeg,(R (R Xov u60 60) u124 124),Xeg,Xeg⟩,XiK,(R u49 (zl 48 0 [49,50,52,56,32,16] (by decide)) 49),XvI⟩,⟨⟨Xew,(zp false [3,6,54] [] 0 0 (by decide)),Xew,Xew⟩,bk109.1.1.2.2.2.2,(R u126 (zu 53 1 [61,37,21] (by decide)) 126),XtL⟩,⟨⟨(R u84 XcU 84),(R Xsx u88 88),(R u84 XcU 84),(R u84 XcU 84)⟩,XfH,(R u126 bk109.2.2.2.1.1 126),(R (zp true [11,21,41] [] 0 0 (by decide)) u22 22)⟩⟩⟩,⟨⟨⟨⟨XaX,(R (R (zp true [11,35,59] [] 0 0 (by decide)) u60 60) u124 124),XaX,XaX⟩,⟨(R u87 XaN 87),(R Xrm u88 88),(R u87 XaN 87),(R u87 XaN 87)⟩,XjK,(R Xwp u64 64)⟩,⟨⟨Xny,(R (zp true [21,25,35] [] 0 0 (by decide)) u22 22),Xny,Xny⟩,(R u27 (zl 26 0 [27,24,18,10,58] (by decide)) 27),Xkd,Xss⟩,⟨⟨Xnz,(R (R XsY u60 60) u124 124),Xnz,Xnz⟩,(R (R XhP u88 88) u94 94),bk113.2.1.1.1.1,Xsv⟩,⟨⟨XdK,(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),XdK,XdK⟩,XgQ,Xut,(R (R (zp true [59,62] [16] 1 0 (by decide)) u60 60) u124 124)⟩⟩,⟨⟨⟨Xcf,(R (R (zp true [13,21,28] [] 0 0 (by decide)) u22 22) u78 78),Xcf,Xcf⟩,⟨(R u87 XdM 87),(R XoA u64 64),(R u87 XdM 87),(R u87 XdM 87)⟩,XjP,(zu 63 1 [62,55,47] (by decide))⟩,⟨⟨(R u87 Xem 87),(R (zp true [21,35,37] [] 0 0 (by decide)) u22 22),(R u87 Xem 87),(R u87 Xem 87)⟩,XiS,bk109.2.1.2.2.1,XuP⟩,⟨⟨Xbz,(R (R (zp true [37,38,59] [] 0 0 (by decide)) u60 60) u124 124),Xbz,Xbz⟩,XhV,(R u84 XqK 84),(R Xpw u78 78)⟩,⟨⟨(R XdP u78 78),(R Xtj u88 88),(R XdP u78 78),(R XdP u78 78)⟩,Xip,(R XrT u88 88),(R (R XpM u60 60) u124 124)⟩⟩,⟨⟨⟨(R XcQ u20 20),(R (R (R XoZ u60 60) u78 78) u124 124),(R XcQ u20 20),(R XcQ u20 20)⟩,XeZ,XfV,Xqt⟩,⟨⟨Xbi,(R (R (R (zp true [21,59,62] [] 0 0 (by decide)) u22 22) u60 60) u124 124),Xbi,Xbi⟩,(R u27 Xff 27),(R (R XwW u16 16) u64 64),Xur⟩,⟨⟨(R Xbn u16 16),(R (R (zp true [47,59,62] [] 0 0 (by decide)) u60 60) u124 124),(R Xbn u16 16),(R Xbn u16 16)⟩,XfU,XuU,(R (R (R (zp true [21,59] [16] 0 0 (by decide)) u22 22) u60 60) u124 124)⟩,⟨⟨(R u84 XnA 84),(R (R (R XpN u16 16) u64 64) u88 88),(R u84 XnA 84),(R u84 XnA 84)⟩,Xit,(zs 58 (by decide)),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨XcI,XrF,XcI,XcI⟩,XjO,Xhy,XqB⟩,⟨⟨(R Xah u88 88),(R (R (zp true [28,37,59] [] 0 0 (by decide)) u60 60) u124 124),(R Xah u88 88),(R Xah u88 88)⟩,(R u87 XhK 87),bk113.1.1.2.2.1,Xwl⟩,⟨⟨XdI,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),XdI,XdI⟩,(zu 37 0 [36,33,53] (by decide)),XwG,XnX⟩,⟨⟨(R u84 Xcc 84),(R XoX u64 64),(R u84 Xcc 84),(R u84 Xcc 84)⟩,XfY,bk109.2.2.2.2.1,Xvt⟩⟩⟩,⟨⟨⟨⟨(R u65 Xae 65),Xsl,(R u65 Xae 65),(R u65 Xae 65)⟩,⟨XnB,(R XsA u88 88),XnB,XnB⟩,(zl 41 0 [40,45,33,57,9] (by decide)),XwU⟩,⟨⟨XnC,(R (zp true [21,25,47] [] 0 0 (by decide)) u22 22),XnC,XnC⟩,(R u27 Xgq 27),Xfg,XqJ⟩,⟨⟨XbH,(R (R XvP u60 60) u124 124),XbH,XbH⟩,(R u49 Xij 49),bk49.2.1.1.1.1,(R (zp true [7,21] [16] 1 0 (by decide)) u22 22)⟩,⟨⟨XdZ,(R (zp false [6,30,63] [] 0 0 (by decide)) u64 64),XdZ,XdZ⟩,XiC,Xvi,(zp true [7,11,28] [] 0 0 (by decide))⟩⟩,⟨⟨⟨Xbt,(R (R (zp true [13,21,55] [] 0 0 (by decide)) u22 22) u78 78),Xbt,Xbt⟩,(R (R u87 Xif 87) u88 88),XiJ,(R u126 XsB 126)⟩,⟨⟨(R u87 Xap 87),(R (R (R (zp true [21,37,59] [] 0 0 (by decide)) u22 22) u60 60) u124 124),(R u87 Xap 87),(R u87 Xap 87)⟩,(R Xgx u94 94),(R u45 bk43.2.2.1.1.2.2 45),(zb 38 1 (by decide))⟩,⟨⟨XbL,(R (R XsD u60 60) u124 124),XbL,XbL⟩,Xio,(R XtK u124 124),(R (zp true [14,21] [32] 0 1 (by decide)) u22 22)⟩,⟨⟨(R u49 XaW 49),Xpy,(R u49 XaW 49),(R u49 XaW 49)⟩,XiH,bk113.2.2.2.1.2.1,XqF⟩⟩,⟨⟨⟨(R u84 Xdf 84),(R (R (R Xse u60 60) u78 78) u124 124),(R u84 Xdf 84),(R u84 Xdf 84)⟩,(R Xik u91 91),XeV,Xtt⟩,⟨⟨Xac,(R (R Xps u60 60) u124 124),Xac,Xac⟩,(R u27 XhY 27),XtI,(zb 44 4 (by decide))⟩,⟨⟨XdS,(R (R (zp false [15,63] [46] 0 0 (by decide)) u16 16) u64 64),XdS,XdS⟩,Xji,(R u126 XoV 126),(R (R XqL u60 60) u124 124)⟩,⟨⟨XnD,(R XuB u16 16),XnD,XnD⟩,XeT,bk107.2.2.2.2.2.2,(R (R (R XsI u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨XcV,(R (R Xoe u60 60) u124 124),XcV,XcV⟩,Xkg,bk45.1.2.2.1.1,(zb 17 5 (by decide))⟩,⟨⟨(R Xaz u88 88),(R (R XsP u60 60) u124 124),(R Xaz u88 88),(R Xaz u88 88)⟩,(R Xid u91 91),bk113.1.1.2.2.2.2,Xoj⟩,⟨⟨XdW,(R Xsm u64 64),XdW,XdW⟩,Xjn,Xoy,XuZ⟩,⟨⟨(R (R u84 Xbp 84) u88 88),(R XpB u64 64),(R (R u84 Xbp 84) u88 88),(R (R u84 Xbp 84) u88 88)⟩,XeK,(R u126 Xuv 126),(zp true [11,25,55] [] 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨XbB,Xun,XbB,XbB⟩,⟨(R (R u84 XcL 84) u88 88),(R (zp false [18,54,63] [] 0 0 (by decide)) u64 64),(R (R u84 XcL 84) u88 88),(R (R u84 XcL 84) u88 88)⟩,Xfa,(R u126 (R XoE u94 94) 126)⟩,⟨⟨Xag,(R (R XvN u60 60) u124 124),Xag,Xag⟩,(R Xib u94 94),(R u45 XhU 45),XrO⟩,⟨⟨Xek,(R (R Xph u60 60) u124 124),Xek,Xek⟩,(R (R XjU u16 16) u64 64),bk49.1.2.1.1.2.2,XvR⟩,⟨⟨Xbe,(R Xsh u88 88),Xbe,Xbe⟩,Xhz,(zu 54 1 [52,62,38] (by decide)),Xpd⟩⟩,⟨⟨⟨XnE,(R (R XsT u60 60) u124 124),XnE,XnE⟩,⟨(R (R XnF u88 88) u94 94),(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),(R (R XnF u88 88) u94 94),(R (R XnF u88 88) u94 94)⟩,Xfe,Xvp⟩,⟨⟨(R Xak u78 78),(R (zp true [21,28,37] [] 0 0 (by decide)) u22 22),(R Xak u78 78),(R Xak u78 78)⟩,XjF,XgZ,XgO⟩,⟨⟨Xdd,(R (R XwX u60 60) u124 124),Xdd,Xdd⟩,XjZ,bk113.2.1.1.1.2.2,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78)⟩,⟨⟨Xbg,(R (zp false [9,15,27] [] 0 0 (by decide)) u16 16),Xbg,Xbg⟩,XiY,XpO,(zp true [7,14,25] [] 0 0 (by decide))⟩⟩,⟨⟨⟨Xds,(R (R (R XrU u60 60) u78 78) u124 124),Xds,Xds⟩,XiQ,Xjg,XeX⟩,⟨⟨(R u87 XbK 87),(R (zp true [21,41,47] [] 0 0 (by decide)) u22 22),(R u87 XbK 87),(R u87 XbK 87)⟩,Xim,(R u109 bk107.2.2.1.2.1.1 109),Xvz⟩,⟨⟨Xdh,XsG,Xdh,Xdh⟩,Xke,bk113.2.2.1.1.1,(zp true [14,62] [16] 1 0 (by decide))⟩,⟨⟨(R u113 Xbk 113),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),(R u113 Xbk 113),(R u113 Xbk 113)⟩,Xje,(R (R XuV u60 60) u62 62),(R (R XvS u60 60) u124 124)⟩⟩,⟨⟨⟨(R u84 XeG 84),(R (R (R (zp true [14,21,59] [] 0 0 (by decide)) u22 22) u60 60) u124 124),(R u84 XeG 84),(R u84 XeG 84)⟩,(R u30 Xgh 30),XgM,XtV⟩,⟨⟨XdR,(R (R XnU u60 60) u124 124),XdR,XdR⟩,(R u27 XjQ 27),bk49.1.1.1.1.2.2,XoB⟩,⟨⟨Xba,XpY,Xba,Xba⟩,XfF,(zu 53 1 [55,37,21] (by decide)),(R (R XoS u60 60) u124 124)⟩,⟨⟨(R u87 (R u84 XcH 84) 87),(R (R Xvm u16 16) u64 64),(R u87 (R u84 XcH 84) 87),(R u87 (R u84 XcH 84) 87)⟩,XgL,bk45.2.2.2.2.1.2,(R (zp true [11,21,25] [] 0 0 (by decide)) u22 22)⟩⟩⟩,⟨⟨⟨⟨XbN,(zp true [11,28,62] [] 0 0 (by decide)),XbN,XbN⟩,⟨(R u87 XnG 87),(R XuD u88 88),(R u87 XnG 87),(R u87 XnG 87)⟩,(R u109 Xft 109),(R u126 (R Xpl u94 94) 126)⟩,⟨⟨(R XnH u22 22),(R (R Xwq u60 60) u124 124),(R XnH u22 22),(R XnH u22 22)⟩,(R u27 (zl 26 0 [27,24,30,18,10] (by decide)) 27),XfO,(zb 24 1 (by decide))⟩,⟨⟨Xdq,(R (R Xuy u60 60) u124 124),Xdq,Xdq⟩,Xkn,bk113.1.2.2.2.2.1,Xwv⟩,⟨⟨(R Xam u16 16),(R Xud u16 16),(R Xam u16 16),(R Xam u16 16)⟩,Xjo,(R u87 Xwf 87),(R (R XtR u60 60) u124 124)⟩⟩,⟨⟨⟨XcY,(R Xpk u78 78),XcY,XcY⟩,⟨(R u87 Xao 87),Xuq,(R u87 Xao 87),(R u87 Xao 87)⟩,Xfy,(R u126 XvV 126)⟩,⟨⟨XdX,(R (R (R (zp true [21,28,59] [] 0 0 (by decide)) u22 22) u60 60) u124 124),XdX,XdX⟩,XjX,Xht,(zb 35 2 (by decide))⟩,⟨⟨(R Xdv u78 78),(R (R (zp true [35,47,59] [] 0 0 (by decide)) u60 60) u124 124),(R Xdv u78 78),(R Xdv u78 78)⟩,XhD,Xwu,(R (R Xrs u60 60) u124 124)⟩,⟨⟨Xar,(zp false [9,17,30] [] 0 0 (by decide)),Xar,Xar⟩,Xjt,(R XtF u88 88),(zp true [7,14,62] [] 0 0 (by decide))⟩⟩,⟨⟨⟨XcB,(R (R (R XuW u60 60) u78 78) u124 124),XcB,XcB⟩,(R u27 Xgb 27),XjA,XrA⟩,⟨⟨XbY,(R (zp true [21,47,62] [] 0 0 (by decide)) u22 22),XbY,XbY⟩,(R u30 (zu 29 0 [31,25,13] (by decide)) 30),(R XpR u64 64),Xwd⟩,⟨⟨(R Xdz u16 16),Xti,(R Xdz u16 16),(R Xdz u16 16)⟩,XgE,bk113.2.1.2.2.2.2,(R (zp true [21,37] [16] 1 0 (by decide)) u22 22)⟩,⟨⟨(R (R XnI u20 20) u22 22),(R (R XvK u16 16) u88 88),(R (R XnI u20 20) u22 22),(R (R XnI u20 20) u22 22)⟩,Xjy,(R u126 Xrx 126),XpV⟩⟩,⟨⟨⟨(R u84 XdD 84),XqX,(R u84 XdD 84),(R u84 XdD 84)⟩,(R u30 Xju 30),Xhi,Xux⟩,⟨⟨XaZ,(R (R XqR u60 60) u124 124),XaZ,XaZ⟩,(R u87 Xki 87),bk113.1.1.1.2.2.2,(zb 48 0 (by decide))⟩,⟨⟨Xai,(R (R Xou u16 16) u88 88),Xai,Xai⟩,XjV,Xsb,(R (R Xpx u60 60) u124 124)⟩,⟨⟨(R u84 Xef 84),(R XuK u88 88),(R u84 Xef 84),(R u84 Xef 84)⟩,Xhg,(R u126 bk109.2.2.1.2.2.2 126),(R (zp true [11,21,47] [] 0 0 (by decide)) u22 22)⟩⟩⟩,⟨⟨⟨⟨Xcb,(R (R (zp true [11,37,59] [] 0 0 (by decide)) u60 60) u124 124),Xcb,Xcb⟩,⟨XcZ,(R XtG u88 88),XcZ,XcZ⟩,Xhm,(R XpP u64 64)⟩,⟨⟨XnJ,(R (zp true [21,25,37] [] 0 0 (by decide)) u22 22),XnJ,XnJ⟩,(R u27 (zl 26 0 [27,30,18,10,58] (by decide)) 27),XeN,(zb 26 5 (by decide))⟩,⟨⟨Xbv,XoI,Xbv,Xbv⟩,(R Xjm u88 88),bk113.1.2.2.2.2.2,XuI⟩,⟨⟨XaD,(R (R XoP u64 64) u88 88),XaD,XaD⟩,XjI,XwM,(R (R XpF u60 60) u124 124)⟩⟩,⟨⟨⟨Xdo,(R (R (zp true [13,21,35] [] 0 0 (by decide)) u22 22) u78 78),Xdo,Xdo⟩,(R u87 Xfl 87),bk43.1.2.2.1.2.2,Xui⟩,⟨⟨(R u87 Xcj 87),(R (zp true [21,35,55] [] 0 0 (by decide)) u22 22),(R u87 Xcj 87),(R u87 Xcj 87)⟩,Xkq,(R u126 bk109.2.1.2.2.2.1 126),Xxh⟩,⟨⟨(R u43 (R u27 XcE 27) 43),(R (R XwC u60 60) u124 124),(R u43 (R u27 XcE 27) 43),(R u43 (R u27 XcE 27) 43)⟩,Xjs,Xtf,(R (R (R XwE u60 60) u78 78) u124 124)⟩,⟨⟨(R XaG u78 78),(R (R XoU u64 64) u88 88),(R XaG u78 78),(R XaG u78 78)⟩,XjN,bk49.2.2.2.1.2.2,(R (R XuA u60 60) u124 124)⟩⟩,⟨⟨⟨Xea,(R Xry u78 78),Xea,Xea⟩,Xgv,Xhu,XsO⟩,⟨⟨Xcn,XuF,Xcn,Xcn⟩,(zu 30 0 [31,28,14] (by decide)),(R (R Xon u16 16) u64 64),(zb 44 0 (by decide))⟩,⟨⟨XnK,(R (R Xru u60 60) u124 124),XnK,XnK⟩,XeS,(zu 53 0 [52,55,37] (by decide)),(R (R (R (zp true [21,59] [16] 1 0 (by decide)) u22 22) u60 60) u124 124)⟩,⟨⟨(R u84 XnL 84),(R (R (zp false [15,24,63] [] 0 0 (by decide)) u16 16) u64 64),(R u84 XnL 84),(R u84 XnL 84)⟩,XjS,bk43.2.2.2.1.1,(R (R (zp true [11,13,21] [] 0 0 (by decide)) u22 22) u78 78)⟩⟩,⟨⟨⟨XnM,XtU,XnM,XnM⟩,XfQ,XiT,XsX⟩,⟨⟨(R Xbr u88 88),(R (R (zp true [28,38,59] [] 0 0 (by decide)) u60 60) u124 124),(R Xbr u88 88),(R Xbr u88 88)⟩,(R u87 Xjh 87),bk113.1.1.2.1.2.1,Xuz⟩,⟨⟨XaA,(R XrG u16 16),XaA,XaA⟩,Xko,(zu 54 1 [55,52,62] (by decide)),Xqo⟩,⟨⟨(R u84 Xdk 84),(zp false [17,27,30] [] 0 0 (by decide)),(R u84 Xdk 84),(R u84 Xdk 84)⟩,Xhx,bk109.2.2.1.2.2.1,XoW⟩⟩⟩,⟨⟨⟨⟨Xbo,(R (R Xuu u60 60) u124 124),Xbo,Xbo⟩,⟨XnN,(R XuM u88 88),XnN,XnN⟩,(zu 41 1 [43,57,9] (by decide)),(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨(R Xej u78 78),(R (zp true [21,25,55] [] 0 0 (by decide)) u22 22),(R Xej u78 78),(R Xej u78 78)⟩,(R u27 XhN 27),(R u109 XgD 109),(zb 31 1 (by decide))⟩,⟨⟨XcO,XrP,XcO,XcO⟩,(R u113 XjH 113),bk113.2.1.2.1.2.2,(R (zp true [7,21] [32] 0 1 (by decide)) u22 22)⟩,⟨⟨XaS,(zp false [6,33,54] [] 0 0 (by decide)),XaS,XaS⟩,Xka,XoD,(R (R Xsj u60 60) u124 124)⟩⟩,⟨⟨⟨Xcy,(R (R (R (R (zp true [13,21,59] [] 0 0 (by decide)) u22 22) u60 60) u78 78) u124 124),Xcy,Xcy⟩,(R (R u87 XjD 87) u88 88),(R u43 Xkh 43),(R u126 XuN 126)⟩,⟨⟨Xby,(R (zp true [21,37,62] [] 0 0 (by decide)) u22 22),Xby,Xby⟩,(R XhT u94 94),(R u45 bk43.2.2.1.2.1.1 45),(zb 38 2 (by decide))⟩,⟨⟨XcS,(R (R XuQ u60 60) u124 124),XcS,XcS⟩,XjM,bk49.2.1.2.2.2.2,(zp true [14,41] [16] 1 0 (by decide))⟩,⟨⟨(R u49 Xca 49),(R (zp false [9,27,63] [] 0 0 (by decide)) u64 64),(R u49 Xca 49),(R u49 Xca 49)⟩,Xkf,bk113.2.2.2.2.1.2,Xta⟩⟩,⟨⟨⟨(R u84 Xbh 84),(R (zp true [14,21,25] [] 0 0 (by decide)) u22 22),(R u84 Xbh 84),(R u84 Xbh 84)⟩,XjJ,Xgr,XvF⟩,⟨⟨Xct,(R (R Xwz u60 60) u124 124),Xct,Xct⟩,Xjw,XvW,XkA⟩,⟨⟨XaL,(R Xwa u64 64),XaL,XaL⟩,Xfk,(R u126 (zu 53 1 [52,61,21] (by decide)) 126),(R (R (zp true [25,59] [32] 0 0 (by decide)) u60 60) u124 124)⟩,⟨⟨Xcr,(R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64),Xcr,Xcr⟩,Xgp,(R (R XnZ u91 91) u124 124),(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Xcd,(R (R XsV u60 60) u124 124),Xcd,Xcd⟩,Xgl,Xge,XoH⟩,⟨⟨XnO,Xvf,XnO,XnO⟩,XjB,bk113.1.2.1.1.2.2,XqE⟩,⟨⟨XaP,(R (R XrM u16 16) u88 88),XaP,XaP⟩,Xfq,(R u87 XqU 87),(R (R (zp true [37,59] [16] 1 0 (by decide)) u60 60) u124 124)⟩,⟨⟨(R (R u84 Xcv 84) u88 88),(R Xvb u64 64),(R (R u84 Xcv 84) u88 88),(R (R u84 Xcv 84) u88 88)⟩,Xgc,(R u126 XwP 126),(R (R XpA u60 60) u124 124)⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (init4 good) p21769 ok21769)
